{-# LANGUAGE OverloadedStrings #-}
{-# OPTIONS_GHC -Wno-ambiguous-fields #-}

module Language.Inductive.Term where

import Flex.Math hiding (M (..))
import Flex.Math.Category (State)
import Flex.Math.Category qualified as Flex
import Flex.Math.Transformer

import Data.Bool
import Data.Enum
import Data.Function (flip)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe
import Data.Text (Text)
import Data.Text qualified as Text
import Data.Tuple
import Text.Show (Show)

newtype I = I Text deriving newtype (Eq, Ord, Show)

data P
  = TermProp
  | TermType Natural
  | TermVar !I
  | TermApp !P !P
  | TermLambda !I !P !P
  | TermForall !I !P !P
  | TermLet !I !P !P !P
  deriving (Eq, Ord, Show)

data Variables = Variables
  { assumptions :: Map I P
  , definitions :: Map I (P, P)
  }
  deriving (Show)

data Constants = Constants
  { variables :: Variables
  , counter :: Natural
  , assumptions :: Map I P
  , definitions :: Map I (P, P)
  , inductives :: Map I P
  }
  deriving (Show)

type M = State Constants

vTypeof :: I -> M (Maybe P)
vTypeof i = Flex.do
  gamma <- gets variables
  pure do
    Map.lookup i gamma.assumptions
      <|> morphism snd (Map.lookup i gamma.definitions)

vAssume :: I -> P -> M x -> M x
vAssume i p act =
  vTypeof i >>= \case
    Nothing -> Flex.do
      e <- get
      modify \co ->
        co
          { variables =
              co.variables{assumptions = Map.insert i p co.variables.assumptions}
          }
      x <- act
      put e
      pure x
    Just _ -> act

vDefine :: I -> P -> P -> M x -> M x
vDefine i t tT act =
  vTypeof i >>= \case
    Nothing -> Flex.do
      e <- get
      modify \co ->
        co
          { variables =
              co.variables{definitions = Map.insert i (t, tT) co.variables.definitions}
          }
      x <- act
      put e
      pure x
    Just _ -> act

vDefinition :: I -> M (Maybe P)
vDefinition i = Flex.do
  gamma <- gets variables
  pure do morphism fst (Map.lookup i gamma.definitions)

cTypeof :: I -> M (Maybe P)
cTypeof i =
  vTypeof i >>= \case
    Just p -> pure (Just p)
    Nothing -> do
      as <- gets (.assumptions)
      ds <- gets (.definitions)
      pure do
        Map.lookup i as
          <|> morphism snd (Map.lookup i ds)

cDefinition :: I -> M (Maybe P)
cDefinition i =
  vDefinition i >>= \case
    Just p -> pure (Just p)
    Nothing -> do
      ds <- gets (.definitions)
      pure do
        morphism fst (Map.lookup i ds)

cAssume :: I -> P -> M x -> M x
cAssume i p act =
  cTypeof i >>= \case
    Nothing -> Flex.do
      e <- get
      modify @Constants \co -> co{assumptions = Map.insert i p co.assumptions}
      x <- act
      put e
      pure x
    Just _ -> act

cDefine :: I -> P -> P -> M x -> M x
cDefine i t tT act =
  cTypeof i >>= \case
    Nothing -> Flex.do
      e <- get
      modify @Constants \co -> co{definitions = Map.insert i (t, tT) co.definitions}
      x <- act
      put e
      pure x
    Just _ -> act

cInductive :: I -> [(I, P)] -> P -> [(I, P)] -> M ()
cInductive i ps p cs = Flex.do
  let tT = foldr (\(ix, x) acc -> TermForall ix x acc) p ps
  modify @Constants \co ->
    co
      { inductives =
          foldr
            ( \(ic, c) acc ->
                Map.insert
                  ic
                  (foldr (\(ix, x) ac -> TermForall ix x ac) c ps)
                  acc
            )
            (Map.insert i tT co.inductives)
            cs
      }

gamma0 :: Variables
gamma0 =
  Variables
    { assumptions = Map.empty
    , definitions = Map.empty
    }

e0 :: Constants
e0 =
  Constants
    { variables = gamma0
    , counter = 0
    , assumptions = Map.empty
    , definitions = Map.empty
    , inductives = Map.empty
    }

fresh :: (I -> M x) -> M x
fresh with = do
  n <- gets counter
  modify \c -> c{counter = succ n}
  with (I ("_" <> Text.show n))

isSort :: P -> Bool
isSort = \case
  TermProp -> True
  TermType _ -> True
  _ -> False

isPropOrSet :: P -> Bool
isPropOrSet = \case
  TermProp -> True
  TermType 0 -> True
  _ -> False

rename :: P -> I -> P -> M P
rename with this = \case
  TermProp -> pure TermProp
  TermType i -> pure (TermType i)
  TermVar p -> pure if this == p then with else TermVar p
  TermApp a b -> liftM2 TermApp (rec a) (rec b)
  TermLambda x a b
    | this == x -> fresh \x' ->
        rec =<< liftM2
          do TermLambda x'
          do rename (TermVar x') x a
          do rename (TermVar x') x b
    | otherwise -> liftM2 (TermLambda x) (rec a) (rec b)
  TermForall x a b
    | this == x -> fresh \x' ->
        rec =<< liftM2
          do TermLambda x'
          do rename (TermVar x') x a
          do rename (TermVar x') x b
    | otherwise -> liftM2 (TermLambda x) (rec a) (rec b)
  TermLet x t tT u
    | this == x -> fresh \x' -> do
        u' <- rename (TermVar x') x u
        t' <- rec t
        tT' <- rec tT
        rec (TermLet x' t' tT' u')
    | otherwise -> liftM3 (TermLet x) (rec t) (rec tT) (rec u)
 where
  rec = rename with this

infer :: P -> M (Maybe P)
infer = \case
  TermProp -> pure (Just (TermType 0))
  TermType i -> pure (Just (TermType (succ i)))
  TermVar x -> cTypeof x
  TermForall x tT uU -> Flex.do
    tTT <- infer tT
    if maybe False isSort tTT
      then vAssume x tT Flex.do
        flip morphism (infer uU) \case
          Just TermProp -> Just TermProp
          Just (TermType i)
            | Just (TermType j) <- tTT, i == j -> Just (TermType i)
          _ -> Nothing
      else pure Nothing
  TermLambda x tT u -> vAssume x tT Flex.do
    uU <- infer u
    s <- maybe (pure Nothing) (infer . TermForall x tT) uU
    case s of
      Nothing -> pure Nothing
      Just _ -> Flex.do
        pure (morphism (TermForall x tT) uU)
  TermApp a b ->
    infer a >>= \case
      Just (TermForall x tT uU) -> Flex.do
        bB <- infer b
        isTT <- maybe (pure False) (=== tT) bB
        if isTT
          then infer =<< rename b x uU
          else pure Nothing
      _ -> pure Nothing
  TermLet x t tT u -> vDefine x t tT Flex.do
    sanity <- maybe (pure False) (tT ===) =<< infer t
    if sanity
      then Flex.do
        infer u >>= \case
          Just uU -> morphism Just (rename t x uU)
          Nothing -> pure Nothing
      else pure Nothing

betaReduce :: P -> M P
betaReduce = \case
  TermApp (TermLambda x _ b) n -> rename n x b
  p -> pure p

deltaReduce :: P -> M P
deltaReduce = \case
  TermVar x -> morphism (fromMaybe (TermVar x)) (cDefinition x)
  p -> pure p

zetaReduce :: I -> P -> P -> M P
zetaReduce x u t =
  infer u >>= \case
    Just uU -> vDefine x u uU (rename u x t)
    Nothing -> pure t

etaExpand :: P -> M P
etaExpand p =
  infer p >>= \case
    Just (TermForall x tT _) -> pure (TermLambda x tT (TermApp p (TermVar x)))
    _ -> pure p

(===) :: P -> P -> M Bool
(===) = \cases
  TermProp TermProp -> pure True
  (TermType i) (TermType j) -> pure (i == j)
  (TermVar x) (TermVar y) -> pure (x == y)
  (TermApp (TermLambda x a b) n) (TermApp (TermLambda x' a' b') n') ->
    liftM2 (&&) (a === a') Flex.do
      y <- rename n x b
      y' <- rename n' x' b'
      (y === y')
  (TermApp a b) (TermApp m n) -> liftM2 (&&) (a === m) (b === n)
  (TermLambda x a b) (TermLambda y m n) -> fresh \z -> Flex.do
    b' <- rename (TermVar z) x b
    n' <- rename (TermVar z) y n
    liftM2 (&&) (a === m) (b' === n')
  (TermForall x a b) (TermForall y m n) -> fresh \z -> Flex.do
    b' <- rename (TermVar z) x b
    n' <- rename (TermVar z) y n
    liftM2 (&&) (a === m) (b' === n')
  (TermLet x t tT u) (TermLet y m mT n) -> fresh \z -> Flex.do
    u' <- rename (TermVar z) x u
    n' <- rename (TermVar z) y n
    liftM3 (((&&) .) . (&&)) (t === m) (tT === mT) (u' === n')
  _ _ -> pure False

nf :: P -> M P
nf = \case
  TermProp -> pure TermProp
  TermType i -> pure (TermType i)
  TermVar x -> deltaReduce (TermVar x)
  TermApp a b -> Flex.do
    a' <- nf a
    b' <- nf b
    betaReduce (TermApp a' b')
  TermLambda x tT u -> Flex.do
    tT' <- nf tT
    u' <- nf u
    pure (TermLambda x tT' u')
  TermForall x tT u -> Flex.do
    tT' <- nf tT
    u' <- nf u
    pure (TermForall x tT' u')
  TermLet x t tT u -> Flex.do
    t' <- nf t
    tT' <- nf tT
    u' <- nf u
    zetaReduce x t' (TermLet x t' tT' u')

(√) :: P -> P -> M Bool
x √ t = do
  t' <- nf t
  x' <- nf x
  maybe (pure False) (t' ===) =<< infer x'
