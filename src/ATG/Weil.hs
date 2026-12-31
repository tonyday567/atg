{-# LANGUAGE RebindableSyntax #-}

-- | Point counts, Frobenius characteristic polynomials and exact purity
-- certificates for curves over finite fields.
--
-- Enumeration is exact and elementary: count points over F_p, read off the
-- trace of Frobenius @a_p = p + 1 - #E(F_p)@, build the characteristic
-- polynomial @1 - a_p T + p T^2@, and check its functional equation and the
-- Hasse inequality @a_p^2 <= 4p@ in exact integers.
--
-- Source ⟜ Snowden's finite-field notes, Theorems 2–6 (following Silverman V)
-- and Oort's historical note: @#E(F_q) = q + 1 - a@,
-- @P(T) = 1 - a T + q T^2@, @Z(E,T) = P(T) / ((1 - T)(1 - q T))@,
-- @N_m = q^m + 1 - (alpha^m + beta^m)@, Hasse's @|a| <= 2 sqrt(q)@ hence
-- @a^2 <= 4q@ and @|alpha| = |beta| = sqrt(q)@. The gate's integer recurrence,
-- not floating roots, is the executable extension-count oracle; this module
-- enumerates over @F_p@ only and does not implement the @N_m@ recurrence
-- (oracle ledger W4 gap). PARI/GP @ellap@ or LMFDB traces can supplement it,
-- but no external oracle dependency lives in the tree (W8).
--
-- Validity boundary ⟜ exact purity is genus one. In higher genus purity is a
-- modulus condition on all roots of the zeta numerator, which needs certified
-- root isolation that is not here; 'certifyGenusOne' and 'certifyPurity' check
-- the genus-one numerator shape, functional equation and Hasse bound. A
-- non-prime modulus is 'Inconclusive' because the finite-field premise is not
-- established, and a degree other than two is not a genus-one certificate.
-- W7 notice ⟜ 'certifyGenusOne' returns 'Refuted' (not 'Inconclusive') for a
-- degree-1 or degree-3+ numerator because the @[1, _, p]@ shape check fails;
-- that out-of-scope input currently reads as a counterexample, named here
-- without changing code.
--
-- Oracle ledger ⟜ W1–W8 and N5 in /home/tony/coffee/loom/atg-oracle-ledger.md.
-- W1, W2 and W5 are witnessed by exact integer enumeration, numerator and
-- Hasse doctests plus the Frobenius example; W6 exact arithmetic is
-- deliberate; W7 is the genus-one boundary and notice above; W3 (the full
-- rational zeta function) and W4 (@N_m@ recurrence) are gate statements
-- without declarations or witnesses here; N5 (supersingular iff @a_p = 0@
-- over @F_p@, @p >= 5@) likewise has no predicate or witness in this tree;
-- W8 is deliberate.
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
-- Exact enumeration, intended for small primes (oracle ledger W1).
--
-- >>> countPoints (Curve 5 1 0)
-- 4
-- >>> countPoints (Curve 5 0 1)
-- 6
countPoints :: Curve -> Integer
countPoints (Curve p a b) = one + P.foldl (\acc x -> acc + (fromIntegral (roots x) :: Integer)) zero [0 .. p - 1]
  where
    roots x = P.length [y | y <- [0 .. p - 1], y * y `P.mod` p == rhs x]
    rhs x = (x * x * x + a * x + b) `P.mod` p

-- | The trace of Frobenius @a_p = p + 1 - #E(F_p)@ (oracle ledger W1).
--
-- >>> traceOfFrobenius (Curve 5 1 0)
-- 2
-- >>> traceOfFrobenius (Curve 5 0 1)
-- 0
traceOfFrobenius :: Curve -> Integer
traceOfFrobenius c@(Curve p _ _) = p + one - countPoints c

-- | Characteristic polynomial of Frobenius, ascending coefficients
-- @[1, -a_p, p]@, that is @1 - a_p T + p T^2@ (oracle ledger W2). The
-- supersingular witness at @p = 5@ has @a_5 = 0@, hence numerator
-- @1 + 5 T^2@.
--
-- >>> characteristicPolynomial (Curve 5 1 0)
-- [1,-2,5]
-- >>> characteristicPolynomial (Curve 5 0 1)
-- [1,0,5]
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
-- form of root purity; the source bound is @|a| <= 2 sqrt(q)@ (oracle ledger
-- W5).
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
-- @1 - 5T + 5T^2@ at @p = 5@ where the trace exceeds the Hasse bound. Only
-- degree-two numerators are genus-one certificates; higher-degree input is
-- outside this exactness boundary. W7 notice (oracle ledger W7): a degree-1 or
-- degree-3+ numerator returns 'Refuted', not 'Inconclusive', because the
-- @[1, _, p]@ shape check fails, so out-of-scope input reads as a
-- counterexample; the branch is named here without changing code.
--
-- >>> fmap (const ()) (certifyGenusOne 5 [1, -2, 5])
-- Holds ()
-- >>> fmap (const ()) (certifyGenusOne 5 [1, -5, 5])
-- Refuted ()
-- >>> fmap (const ()) (certifyGenusOne 4 [1, -2, 4])
-- Inconclusive ()
-- >>> fmap (const ()) (certifyGenusOne 5 [1, 0, 0, 1])
-- Refuted ()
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
-- carrying the full certificate with its discriminant and failed flags. The
-- certificate is exact genus-one purity, not a higher-genus or general-surface
-- claim. For a smooth curve over a prime field the enumerated trace satisfies
-- the Hasse bound by Hasse's theorem, so the genus-one branch normally reports
-- 'Holds' or 'Inconclusive' rather than 'Refuted' (oracle ledger W6, W7).
--
-- >>> fmap certificateDiscriminant (certifyPurity (Curve 5 1 0))
-- Holds (-16)
-- >>> fmap certificateDiscriminant (certifyPurity (Curve 5 0 1))
-- Holds (-20)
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

-- | The zeta numerator of a curve as degree-coefficient pairs (oracle ledger
-- W2). The full rational function @Z(E,T) = P(T) / ((1 - T)(1 - q T))@
-- (oracle ledger W3) is a gate statement, not a declaration or witness here.
--
-- >>> zetaNumerator (Curve 5 1 0)
-- [(0,1),(1,-2),(2,5)]
zetaNumerator :: Curve -> [(Int, Integer)]
zetaNumerator c = sortOn fst (P.zip [0 ..] (characteristicPolynomial c))
