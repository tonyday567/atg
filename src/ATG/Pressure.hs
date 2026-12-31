{-# LANGUAGE RebindableSyntax #-}

-- | Pressure over cuts (Birch and Swinnerton-Dyer Conjecture, Definition 8.40).
--
-- The BSD proof adapts arithmetic tensor geometry: "In arithmetic tensor
-- geometry one obtains pressure by optimizing over sectors of tensor powers.
-- Here we optimize over cuts." This module illustrates the optimisation on a
-- finite Boolean cut lattice: cuts are subsets of basis atoms with rank equal
-- to cardinality, the degree is any supermodular function, and target cuts
-- carry nonnegative penalty weights.
--
-- @W(Y,t) = max over cuts X <= Y of (d(X) + t|X| - sum_i b_i |X : C_i|)@
--
-- In the finite lattice @|X : C| = |X| - |X intersect C|@ is the number of
-- atoms of @X@ outside the target @C@. The pressure is convex and piecewise
-- linear in @t@, its slope on an open interval is the rank of an optimal cut,
-- and tensoring with a rank-one factor of degree @mu@ shifts @t@ by @mu@.
module ATG.Pressure
  ( Cut (..),
    cut,
    cutAtoms,
    cutRank,
    cutExcess,
    subcuts,
    atomicDegree,
    pressureOverCuts,
    maximisingCuts,
    isSupermodularOn,
    isNeutralOn,
  )
where

import ATG.Cut (Cut (..), cut, cutAtoms, cutExcess, cutRank, meetCut, subcuts, sumCut)
import NumHask.Prelude
import Prelude qualified as P

-- $setup
-- >>> :m -Prelude
-- >>> :set -XRebindableSyntax
-- >>> import NumHask.Prelude
-- >>> import ATG.Pressure

-- | Additive (modular) degree from atom degrees. Unlisted atoms have degree zero.
--
-- >>> atomicDegree [(0,-4),(1,-1),(2,2)] (cut [1,2]) == 1
-- True
atomicDegree :: [(Int, Rational)] -> Cut -> Rational
atomicDegree weights c = sum [w | atom <- cutAtoms c, Just w <- [P.lookup atom weights]]

cutScore :: (Cut -> Rational) -> [(Cut, Rational)] -> Rational -> Cut -> Rational
cutScore degree targets t x =
  degree x
    + t
    * fromIntegral (cutRank x)
    - sum [b * fromIntegral (cutExcess x target) | (target, b) <- targets]

-- | Pressure over cuts with prescribed targets (Definition 8.40):
-- @W(Y,t) = max over cuts X <= Y of (d(X) + t|X| - sum_i b_i |X : C_i|)@.
--
-- The toy lattice has atoms 0, 1, 2 with degrees -4, -1, 2 and target
-- @C = {0,1}@ of weight @3/2@. At @t = -1@ the target penalty suppresses the
-- cut that would otherwise be selected: pressure 1 becomes 0.
--
-- >>> let d = atomicDegree [(0,-4),(1,-1),(2,2)]
-- >>> pressureOverCuts d (cut [0,1,2]) [(cut [0,1], 3/2)] (-1) == 0
-- True
-- >>> pressureOverCuts d (cut [0,1,2]) [] (-1) == 1
-- True
-- >>> pressureOverCuts d (cut [0,1,2]) [(cut [0,1], 3/2)] 2 == 7/2
-- True
-- >>> pressureOverCuts d (cut [0,1,2]) [] 2 == 5
-- True
pressureOverCuts :: (Cut -> Rational) -> Cut -> [(Cut, Rational)] -> Rational -> Rational
pressureOverCuts degree y targets t = P.maximum (fmap (cutScore degree targets t) (subcuts y))

-- | All cuts of @Y@ attaining the pressure at @t@.
--
-- On the toy lattice the optimiser rank moves through 0, 1, 2, 3 as @t@ rises
-- across the thresholds -1/2, 1 and 4.
--
-- >>> let d = atomicDegree [(0,-4),(1,-1),(2,2)]
-- >>> maximisingCuts d (cut [0,1,2]) [(cut [0,1], 3/2)] (-1)
-- [Cut []]
-- >>> maximisingCuts d (cut [0,1,2]) [(cut [0,1], 3/2)] 0
-- [Cut [2]]
-- >>> maximisingCuts d (cut [0,1,2]) [(cut [0,1], 3/2)] 2
-- [Cut [1,2]]
-- >>> maximisingCuts d (cut [0,1,2]) [(cut [0,1], 3/2)] 5
-- [Cut [0,1,2]]
maximisingCuts :: (Cut -> Rational) -> Cut -> [(Cut, Rational)] -> Rational -> [Cut]
maximisingCuts degree y targets t =
  [x | x <- subcuts y, cutScore degree targets t x == w]
  where
    w = pressureOverCuts degree y targets t

-- | A degree is supermodular on a finite family of cuts when
-- @d(A join B) + d(A meet B) >= d(A) + d(B)@.
--
-- >>> let d = atomicDegree [(0,-4),(1,-1),(2,2)]
-- >>> isSupermodularOn (subcuts (cut [0,1,2])) d
-- True
-- >>> let neutral x = if cutRank x == 0 then 0 else -1
-- >>> isSupermodularOn (subcuts (cut [0,1,2])) neutral
-- True
isSupermodularOn :: [Cut] -> (Cut -> Rational) -> Bool
isSupermodularOn family degree = P.all (\a -> P.all (pair a) family) family
  where
    pair a b = degree (sumCut a b) + degree (meetCut a b) >= degree a + degree b

-- | A degree is neutral on a finite family of cuts when @d(0) = 0@ and every
-- cut has nonpositive degree.
--
-- >>> let neutral x = if cutRank x == 0 then 0 else -1
-- >>> isNeutralOn (subcuts (cut [0,1,2])) neutral
-- True
-- >>> isNeutralOn (subcuts (cut [0,1,2])) (const 0)
-- True
-- >>> isNeutralOn (subcuts (cut [0,1,2])) (atomicDegree [(0,1)])
-- False
isNeutralOn :: [Cut] -> (Cut -> Rational) -> Bool
isNeutralOn family degree = degree (cut []) == 0 && P.all (\x -> degree x <= 0) family
