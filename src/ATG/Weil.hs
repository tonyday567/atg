{-# LANGUAGE RebindableSyntax #-}

-- | Point counts, Frobenius characteristic polynomials and exact purity
-- certificates for curves over finite fields.
--
-- Enumeration is exact and elementary: count points over F_p, read off the
-- trace of Frobenius @a_p = p + 1 - #E(F_p)@, build the characteristic
-- polynomial @1 - a_p T + p T^2@, and check its functional equation and the
-- Hasse inequality @a_p^2 <= 4p@ in exact integers. The boundary of exactness
-- is genus one: in higher genus purity is a modulus condition on all roots of
-- the zeta numerator, which needs certified root isolation that is not here.
module ATG.Weil
  ( Curve (..),
    countPoints,
    traceOfFrobenius,
    characteristicPolynomial,
    functionalEquation,
    hasseCriterion,
    PurityCertificate (..),
    certifyGenusOne,
    certifyPurity,
    zetaNumerator,
  )
where

import ATG.Adelic (primeExponents)
import ATG.Verdict (Verdict (..))
import Data.List (sortOn)
import NumHask.Prelude
import Prelude qualified as P

-- $setup
-- >>> :m -Prelude
-- >>> :set -XRebindableSyntax
-- >>> import NumHask.Prelude
-- >>> import ATG.Weil
-- >>> import ATG.Verdict

-- | A short Weierstrass equation @y^2 = x^3 + a x + b@ over the field with
-- @curvePrime@ elements. Primality of the modulus is checked by certifiers.
data Curve = Curve
  { curvePrime :: Integer,
    curveA :: Integer,
    curveB :: Integer
  }
  deriving (Eq, Show)

-- | Number of points on the curve over F_p, the point at infinity included.
-- Exact enumeration, intended for small primes.
--
-- >>> countPoints (Curve 5 1 0)
-- 4
countPoints :: Curve -> Integer
countPoints (Curve p a b) = one + P.foldl (\acc x -> acc + (fromIntegral (roots x) :: Integer)) zero [0 .. p - 1]
  where
    roots x = P.length [y | y <- [0 .. p - 1], y * y `P.mod` p == rhs x]
    rhs x = (x * x * x + a * x + b) `P.mod` p

-- | The trace of Frobenius @a_p = p + 1 - #E(F_p)@.
--
-- >>> traceOfFrobenius (Curve 5 1 0)
-- 2
traceOfFrobenius :: Curve -> Integer
traceOfFrobenius c@(Curve p _ _) = p + one - countPoints c

-- | Characteristic polynomial of Frobenius, ascending coefficients
-- @[1, -a_p, p]@, that is @1 - a_p T + p T^2@.
--
-- >>> characteristicPolynomial (Curve 5 1 0)
-- [1,-2,5]
characteristicPolynomial :: Curve -> [Integer]
characteristicPolynomial c@(Curve p _ _) = [one, negate (traceOfFrobenius c), p]

ipow :: Integer -> Int -> Integer
ipow x n = P.foldl (*) one (P.replicate n x)

-- | The functional equation for a zeta numerator: for a degree-@d@ polynomial
-- @P(T) = sum a_j T^j@ the symmetry is @a_j p^{d/2} = a_{d-j} p^j@ for every
-- @j@, checked in exact rationals. Odd degree or missing terms fail.
--
-- >>> functionalEquation 5 [1, -2, 5]
-- True
-- >>> functionalEquation 5 [1, -2, 7]
-- False
-- >>> functionalEquation 5 [1, 0, 0, 5]
-- False
functionalEquation :: Integer -> [Integer] -> Bool
functionalEquation p poly
  | d < 0 = False
  | odd d = False
  | otherwise = P.all holds [0 .. d]
  where
    d = P.length poly - 1
    half = d `P.div` 2
    holds j =
      (fromIntegral (poly P.!! j) :: Rational) * fromIntegral (ipow p half)
        == fromIntegral (poly P.!! (d - j)) * fromIntegral (ipow p j)

-- | Hasse's criterion @a^2 <= 4p@, squared to stay in Z. This is the genus-one
-- form of root purity.
--
-- >>> hasseCriterion 5 (-2)
-- True
-- >>> hasseCriterion 5 5
-- False
hasseCriterion :: Integer -> Integer -> Bool
hasseCriterion p a = a * a <= 4 * p

-- | What was checked for a curve and its numbers.
data PurityCertificate = PurityCertificate
  { certificateCurve :: Curve,
    certificatePoints :: Integer,
    certificateTrace :: Integer,
    certificatePolynomial :: [Integer],
    certificateDiscriminant :: Integer,
    certificateFunctional :: Bool,
    certificatePurity :: Bool
  }
  deriving (Eq, Show)

-- | Certify a candidate genus-one zeta numerator @[1, -a, p]@ at modulus @p@.
-- A non-prime modulus yields 'Inconclusive' (the finite-field premise was not
-- established). For a prime modulus, wrong constant or leading coefficients,
-- a failed functional equation or a failed Hasse inequality all yield
-- 'Refuted' with the rejected polynomial, and a valid numerator yields
-- 'Holds' with it. The @Refuted@ case is genuinely reachable, for example for
-- @1 - 5T + 5T^2@ at @p = 5@ where the trace exceeds the Hasse bound.
--
-- >>> fmap (const ()) (certifyGenusOne 5 [1, -2, 5])
-- Holds ()
-- >>> fmap (const ()) (certifyGenusOne 5 [1, -5, 5])
-- Refuted ()
-- >>> fmap (const ()) (certifyGenusOne 4 [1, -2, 4])
-- Inconclusive ()
certifyGenusOne :: Integer -> [Integer] -> Verdict [Integer]
certifyGenusOne p poly
  | not prime = Inconclusive poly
  | validShape poly && functionalEquation p poly && hasse = Holds poly
  | otherwise = Refuted poly
  where
    prime = case primeExponents p of
      [(factor, 1)] -> factor == p
      _ -> False
    validShape candidate = case candidate of
      [c0, _, c2] -> c0 == one && c2 == p
      _ -> False
    hasse = case poly of
      [_, coefficient, _] -> hasseCriterion p (negate coefficient)
      _ -> False

-- | Assemble the purity certificate for a curve and return its verdict.
-- Non-prime moduli are 'Inconclusive' (finite-field premise unchecked), valid
-- curves are 'Holds', and a curve failing the numerator checks is 'Refuted'
-- carrying the full certificate with its discriminant and failed flags.
--
-- >>> fmap certificateDiscriminant (certifyPurity (Curve 5 1 0))
-- Holds (-16)
-- >>> isInconclusive (certifyPurity (Curve 4 1 0))
-- True
certifyPurity :: Curve -> Verdict PurityCertificate
certifyPurity c@(Curve p _ _) =
  let cert =
        PurityCertificate
          { certificateCurve = c,
            certificatePoints = countPoints c,
            certificateTrace = a,
            certificatePolynomial = poly,
            certificateDiscriminant = a * a - 4 * p,
            certificateFunctional = functionalEquation p poly,
            certificatePurity = hasseCriterion p a
          }
      verdict = case certifyGenusOne p poly of
        Holds _ -> Holds cert
        Refuted _ -> Refuted cert
        Inconclusive _ -> Inconclusive cert
   in verdict
  where
    poly = characteristicPolynomial c
    a = traceOfFrobenius c

-- | The zeta numerator of a curve as degree-coefficient pairs.
--
-- >>> zetaNumerator (Curve 5 1 0)
-- [(0,1),(1,-2),(2,5)]
zetaNumerator :: Curve -> [(Int, Integer)]
zetaNumerator c = sortOn fst (P.zip [0 ..] (characteristicPolynomial c))
