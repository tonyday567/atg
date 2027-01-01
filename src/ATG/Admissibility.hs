{-# LANGUAGE RebindableSyntax #-}

-- | Exact finite-instance checking for dyadic admissibility.
--
-- Paper I, Definition 2.1
-- (paper.tex:1150-1165), defines the centered residue array @R_aD@, the
-- strict Euclidean-norm hypothesis and the implication
-- @phi(R_aD) <= 4*a*phi(D)@. The guide summarizes the same construction at
-- guide.tex:215-227. This module implements oracle P1 for one supplied finite
-- array and two supplied exact rational values. It does not prove universal
-- admissibility, construct a Euclidean tensor price, or verify the supplied
-- values against a price computation.
module ATG.Admissibility
  ( AdmissibilityReport (..),
    checkAdmissibility,
  )
where

import ATG.Verdict (Verdict (..))
import NumHask.Prelude
import Numeric.Natural (Natural)
import Prelude qualified as P

-- $setup
-- >>> :m -Prelude
-- >>> :set -XRebindableSyntax
-- >>> import NumHask.Prelude
-- >>> import ATG.Admissibility
-- >>> import ATG.Verdict

-- | Exact inputs and calculations for one dyadic admissibility instance.
--
-- The residue, norm and bound fields are 'Nothing' only when @a < 2@ makes the
-- definition inapplicable. 'admissibilityPremise' records why a malformed input
-- or unmet hypothesis is 'Inconclusive'; it is 'Nothing' for 'Holds' and
-- 'Refuted'. The two phi values are the caller-supplied values of @phi(D)@ and
-- @phi(R_aD)@, not values recomputed from the array.
data AdmissibilityReport = AdmissibilityReport
  { admissibilityA :: Integer,
    admissibilitySource :: [Integer],
    admissibilityPhiD :: Rational,
    admissibilityPhiRaD :: Rational,
    admissibilityResidues :: Maybe [Integer],
    admissibilityNormSquared :: Maybe Integer,
    admissibilityPhiBound :: Maybe Rational,
    admissibilityPremise :: Maybe String
  }
  deriving (Eq, Show)

-- | Check the finite dyadic admissibility implication of Paper I,
-- Definition 2.1 (paper.tex:1150-1165; oracle P1).
--
-- Centered residues are computed modulo @2^a@ in exact 'Integer' arithmetic,
-- using the interval @[-2^(a-1), 2^(a-1))@: an exact half-modulus tie is sent
-- to the negative representative. The paper notes that either tie convention
-- gives the same strict norm test. The norm is the exact sum of squared
-- residues; no square root or floating-point approximation is used.
--
-- The definition requires @a >= 2@ and
-- @0 < normSquared < (2^(a-1))^2@. It also has positive phi values because phi
-- is an exponential. Invalid @a@ or nonpositive supplied phi values, and unmet
-- norm hypotheses, return 'Inconclusive' with the reason and available exact
-- values in the report. Once those premises hold, a value above @4*a*phi(D)@
-- is 'Refuted'; otherwise the finite instance is 'Holds'.
--
-- This is not a proof that admissibility holds for every array.
--
-- An exact-rational pass: @normSquared = 1^2 + 2^2 = 5 < 16@ and
-- @3 <= 4*3*(1/2) = 6@.
--
-- >>> fmap admissibilityNormSquared (checkAdmissibility 3 [1,2] (1 / 2) 3)
-- Holds (Just 5)
--
-- A violation after the premises have passed:
--
-- >>> fmap admissibilityNormSquared (checkAdmissibility 3 [1,2] (1 / 2) 7)
-- Refuted (Just 5)
--
-- A zero residue array and an oversized norm leave the implication
-- inconclusive rather than refuted:
--
-- >>> fmap admissibilityPremise (checkAdmissibility 3 [0,8] 1 1)
-- Inconclusive (Just "0 < norm squared required")
-- >>> fmap admissibilityNormSquared (checkAdmissibility 3 [3,3] 1 1)
-- Inconclusive (Just 18)
--
-- The half-modulus tie chooses @-2@; its norm equals the strict upper
-- boundary, so either tie convention is inconclusive here:
--
-- >>> fmap admissibilityResidues (checkAdmissibility 2 [2] 1 1)
-- Inconclusive (Just [-2])
--
-- Malformed parameters retain a report and never become a counterexample:
--
-- >>> fmap admissibilityNormSquared (checkAdmissibility 1 [1] 1 1)
-- Inconclusive Nothing
-- >>> fmap admissibilityPremise (checkAdmissibility 3 [1] 0 1)
-- Inconclusive (Just "supplied phi values must be positive")
checkAdmissibility :: Integer -> [Integer] -> Rational -> Rational -> Verdict AdmissibilityReport
checkAdmissibility a source phiD phiRaD
  | a < 2 = Inconclusive (invalidReport "a >= 2 required")
  | phiD <= 0 || phiRaD <= 0 = Inconclusive (invalidReport "supplied phi values must be positive")
  | normSquaredValue <= 0 = Inconclusive (validReport {admissibilityPremise = Just "0 < norm squared required"})
  | normSquaredValue >= normBound * normBound = Inconclusive (validReport {admissibilityPremise = Just "norm squared must be below (2^(a-1))^2"})
  | phiRaD > phiBound = Refuted validReport
  | otherwise = Holds validReport
  where
    invalidReport reason = AdmissibilityReport a source phiD phiRaD Nothing Nothing Nothing (Just reason)
    validReport =
      AdmissibilityReport
        { admissibilityA = a,
          admissibilitySource = source,
          admissibilityPhiD = phiD,
          admissibilityPhiRaD = phiRaD,
          admissibilityResidues = Just residues,
          admissibilityNormSquared = Just normSquaredValue,
          admissibilityPhiBound = Just phiBound,
          admissibilityPremise = Nothing
        }
    modulus = (2 :: Integer) ^+ (P.fromInteger a :: Natural)
    normBound = (2 :: Integer) ^+ (P.fromInteger (a - 1) :: Natural)
    centered entry =
      let residue = entry `P.mod` modulus
       in if residue >= normBound then residue - modulus else residue
    residues = fmap centered source
    normSquaredValue = P.foldl' (\total residue -> total + residue * residue) (0 :: Integer) residues
    phiBound = 4 * fromInteger a * phiD
