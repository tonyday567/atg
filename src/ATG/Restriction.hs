{-# LANGUAGE RebindableSyntax #-}

-- | Finite functional screening for asymptotic-restriction obstructions.
--
-- Screening a finite sample of weights cannot prove a universal inequality
-- @demand <= supply@. A found counterexample 'Refuted's it; an unrefuted sample
-- is 'Inconclusive'. There is no separate obstruction enum or pair enum to
-- re-learn the same three-way distinction.
module ATG.Restriction
  ( FunctionalPair (..),
    Obstruction (..),
    ScreenEvidence (..),
    PairScreen (..),
    functionalDifference,
    screenDirection,
    screenPair,
    simplexWeights,
    refineCrossing,
  )
where

import ATG.Functional (Triple (..))
import ATG.Verdict (Verdict (..))
import NumHask.Prelude

-- $setup
-- >>> :m -Prelude
-- >>> :set -XRebindableSyntax
-- >>> import NumHask.Prelude
-- >>> import ATG.Functional (Triple (..))
-- >>> import ATG.Restriction
-- >>> import ATG.Verdict

-- | Demand and supply evaluations at one named spectral point.
data FunctionalPair = FunctionalPair
  { spectralPointName :: String,
    demandValue :: Triple Double -> Double,
    supplyValue :: Triple Double -> Double
  }

data Obstruction = Obstruction
  { obstructionName :: String,
    obstructionWeights :: Triple Double,
    obstructionDemand :: Double,
    obstructionSupply :: Double
  }
  deriving (Eq, Show)

-- | What a finite screen inspected, with one witness obstruction per
-- refuted functional pair.
data ScreenEvidence = ScreenEvidence
  { screenPairs :: Int,
    screenWeights :: Int,
    screenObstructions :: [Obstruction]
  }
  deriving (Eq, Show)

-- | Forward and backward finite screens of a functional pair. Forward tests
-- @demand <= supply@ and backward tests @supply <= demand@.
data PairScreen = PairScreen
  { forwardScreen :: Verdict ScreenEvidence,
    backwardScreen :: Verdict ScreenEvidence
  }
  deriving (Eq, Show)

functionalDifference :: FunctionalPair -> Triple Double -> Double
functionalDifference pair weights = demandValue pair weights - supplyValue pair weights

obstructionAt :: Double -> FunctionalPair -> Triple Double -> Maybe Obstruction
obstructionAt tolerance pair weights =
  let demand = demandValue pair weights
      supply = supplyValue pair weights
   in if demand > supply + tolerance
        then Just $ Obstruction (spectralPointName pair) weights demand supply
        else Nothing

-- | Test @demand <= supply@ on a finite functional sample at finite simplex
-- weights. An exhibited counterexample refutes the claim; no counterexample
-- in the sample is 'Inconclusive', never a proof.
--
-- >>> let pair = FunctionalPair "first weight" (\(Triple a _ _) -> a) (const 0.5)
-- >>> fmap (const ()) (screenDirection 1e-9 [pair] [Triple 1 0 0, Triple 0 1 0])
-- Refuted ()
-- >>> fmap screenObstructions (screenDirection 1e-9 [pair] [Triple 0 1 0])
-- Inconclusive []
screenDirection :: Double -> [FunctionalPair] -> [Triple Double] -> Verdict ScreenEvidence
screenDirection tolerance pairs weights = verdict
  where
    obstructions = concatMap obstruct pairs
    obstruct pair = case mapMaybe (obstructionAt tolerance pair) weights of
      [] -> []
      first : _ -> [first]
    evidence = ScreenEvidence (length pairs) (length weights) obstructions
    verdict = if null obstructions then Inconclusive evidence else Refuted evidence

-- | Screen both directions. Two-way refutation is incomparability; two-way
-- 'Inconclusive' is a finite sample that found no obstruction either way.
screenPair :: Double -> [FunctionalPair] -> [Triple Double] -> PairScreen
screenPair tolerance pairs weights = PairScreen forward backward
  where
    forward = screenDirection tolerance pairs weights
    backward = screenDirection tolerance (fmap reversePair pairs) weights
    reversePair (FunctionalPair name demand supply) = FunctionalPair name supply demand

-- | Rational barycentric weights with denominator n. Empty when n is nonpositive.
simplexWeights :: Int -> [Triple Rational]
simplexWeights n
  | n <= 0 = []
  | otherwise = [Triple (fromIntegral i / n') (fromIntegral j / n') (fromIntegral (n - i - j) / n') | i <- [0 .. n], j <- [0 .. n - i]]
  where
    n' = fromIntegral n

-- | Bisect a bracketed functional sign change without claiming to construct a restriction map.
refineCrossing :: Int -> FunctionalPair -> Triple Double -> Triple Double -> (Triple Double, Triple Double)
refineCrossing iterations pair left right = go iterations left (functionalDifference pair left) right (functionalDifference pair right)
  where
    go 0 left' _ right' _ = (left', right')
    go n left' leftDifference right' rightDifference
      | leftDifference * rightDifference > 0 = (left', right')
      | otherwise =
          let middle = liftA2 (\a b -> (a + b) / 2) left' right'
              middleDifference = functionalDifference pair middle
           in if leftDifference * middleDifference <= 0
                then go (n - 1) left' leftDifference middle middleDifference
                else go (n - 1) middle middleDifference right' rightDifference
