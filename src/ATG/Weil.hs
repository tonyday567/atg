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
-- @a^2 <= 4q@ and @|alpha| = |beta| = sqrt(q)@. The integer recurrence, not
-- floating roots, is the executable extension-count oracle: 'extensionCount'
-- and 'extensionCounts' compute @N_m@ in exact integers and the @atg-axioma@
-- oracle-gaps section cross-checks @N_1@ and @N_2@ against exact enumeration
-- over @F_q@ and a brute-force point count over @F_{q^2}@. PARI/GP @ellap@ or
-- LMFDB traces can supplement it, but no external oracle dependency lives in
-- the tree (W8).
--
-- Validity boundary ⟜ exact purity is genus one. In higher genus purity is a
-- modulus condition on all roots of the zeta numerator, which needs certified
-- root isolation that is not here; 'certifyGenusOne' and 'certifyPurity' check
-- the genus-one numerator shape, functional equation and Hasse bound. A
-- non-prime modulus is 'Inconclusive' because the finite-field premise is not
-- established, and a numerator whose degree is not two is 'Inconclusive'
-- because it is outside the genus-one shape (W7); a degree-two numerator with
-- wrong leading/constant coefficients or a wrong trace is 'Refuted'.
-- 'isSupersingularTrace' / 'isSupersingularCurve' answer the @p >= 5@
-- equivalence @a_p = 0@ iff supersingular, and return 'Nothing' outside prime
-- @p >= 5@ where other criteria apply (N5).
--
-- Oracle ledger ⟜ W1–W8 and N5 in /home/tony/coffee/loom/atg-oracle-ledger.md.
-- W1, W2 and W5 are witnessed by exact integer enumeration, numerator and
-- Hasse doctests plus the Frobenius example; W3 is 'zetaDenominator' /
-- 'zetaSeries' / 'zetaFunctional' with exact rational witnesses; W4 is
-- 'extensionCount' / 'extensionCounts' with the independent @F_{q^2}@ count
-- in @atg-axioma@; W6 exact arithmetic is deliberate; W7 is the genus-one
-- boundary (out-of-shape numerators are 'Inconclusive'); W8 is deliberate;
-- N5 is 'isSupersingularTrace' / 'isSupersingularCurve' plus the cross-module
-- slope witness in @atg-axioma@.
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
    zetaDenominator,
    zetaSeries,
    zetaFunctional,
    extensionCount,
    extensionCounts,
    isSupersingularTrace,
    isSupersingularCurve,
  )
where

import ATG.Adelic (primeExponents)
import ATG.Laurent (inverseSeries)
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
-- established). A numerator whose degree is not two is 'Inconclusive' because
-- it is outside the genus-one shape (oracle ledger W7): degree one, degree
-- three and higher, and the empty polynomial are out-of-scope shapes, not
-- counterexamples. For a prime modulus and a degree-two numerator, wrong
-- constant or leading coefficients, a failed functional equation or a failed
-- Hasse inequality yield 'Refuted' with the rejected polynomial, and a valid
-- numerator yields 'Holds' with it. The @Refuted@ case is genuinely reachable,
-- for example for @1 - 5T + 5T^2@ at @p = 5@ where the trace exceeds the Hasse
-- bound.
--
-- >>> fmap (const ()) (certifyGenusOne 5 [1, -2, 5])
-- Holds ()
-- >>> fmap (const ()) (certifyGenusOne 5 [1, -5, 5])
-- Refuted ()
-- >>> fmap (const ()) (certifyGenusOne 4 [1, -2, 4])
-- Inconclusive ()
-- >>> fmap (const ()) (certifyGenusOne 5 [1, 0, 0, 1])
-- Inconclusive ()
-- >>> fmap (const ()) (certifyGenusOne 5 [1, -2])
-- Inconclusive ()
certifyGenusOne :: Integer -> [Integer] -> Verdict [Integer]
certifyGenusOne p poly
  | not prime = Inconclusive poly
  | not degreeTwo = Inconclusive poly
  | validShape poly && functionalEquation p poly && hasse = Holds poly
  | otherwise = Refuted poly
  where
    prime = case primeExponents p of
      [(factor, 1)] -> factor == p
      _ -> False
    degreeTwo = case poly of
      [_, _, _] -> True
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
-- W2).
--
-- >>> zetaNumerator (Curve 5 1 0)
-- [(0,1),(1,-2),(2,5)]
zetaNumerator :: Curve -> [(Int, Integer)]
zetaNumerator c = sortOn fst (P.zip [0 ..] (characteristicPolynomial c))

-- | Denominator @(1 - T)(1 - q T)@ of the zeta function as ascending integer
-- coefficients @[1, -(q + 1), q]@ (oracle ledger W3).
--
-- >>> zetaDenominator (Curve 5 1 0)
-- [1,-6,5]
-- >>> zetaDenominator (Curve 7 0 1)
-- [1,-8,7]
zetaDenominator :: Curve -> [Integer]
zetaDenominator (Curve q _ _) = [one, negate (q + one), q]

-- | The zeta series @Z(E,T) = P(T) / ((1 - T)(1 - q T))@ truncated to @n@
-- coefficients, in exact rational arithmetic (oracle ledger W3). The
-- reciprocal series of the denominator comes from
-- 'ATG.Laurent.inverseSeries' and the numerator multiplies by convolution.
-- @n <= 0@ gives @[]@.
--
-- >>> zetaSeries (Curve 5 1 0) 4
-- [1 :% 1,4 :% 1,24 :% 1,124 :% 1]
-- >>> zetaSeries (Curve 5 1 0) 0
-- []
zetaSeries :: Curve -> Int -> [Rational]
zetaSeries c n
  | n <= 0 = []
  | otherwise = [sum [numeratorCoefficients P.!! i * denominatorInverse P.!! (k - i) | i <- [0 .. P.min k (P.length numeratorCoefficients P.- 1)]] | k <- [0 .. n P.- 1]]
  where
    numeratorCoefficients = fmap fromIntegral (characteristicPolynomial c)
    denominatorInverse = inverseSeries (fmap fromIntegral (zetaDenominator c)) n

-- | The exact functional equation for a genus-one zeta numerator:
-- @q T^2 P(1/(q T)) = P(T)@ in rational coefficients, where
-- @P(T) = @ 'characteristicPolynomial' (oracle ledger W3). The left-hand side
-- has coefficient @a_{d-k} q^{k-1}@ at @T^k@ for degree @d@ numerator
-- coefficients @a_j@; the check is exact 'Rational' equality, no roots.
--
-- >>> zetaFunctional (Curve 5 1 0)
-- True
-- >>> zetaFunctional (Curve 5 0 1)
-- True
zetaFunctional :: Curve -> Bool
zetaFunctional c@(Curve q _ _) = transformed == map fromIntegral poly
  where
    poly = characteristicPolynomial c
    d = P.length poly P.- 1
    transformed = [coefficientAt k | k <- [0 .. d]]
    coefficientAt k
      | k == 0 = (fromIntegral (poly P.!! d) :: Rational) / fromIntegral q
      | otherwise = fromIntegral (poly P.!! (d - k)) * (fromIntegral q :: Rational) ^ (k - 1)

-- | Trace powers @s_m = alpha^m + beta^m@ in exact integers: @s_0 = 2@,
-- @s_1 = a_p@, and @s_{m+2} = a_p s_{m+1} - q s_m@ (oracle ledger W4). Lazy
-- integer list; no floating roots.
tracePowers :: Curve -> [Integer]
tracePowers c@(Curve q _ _) = 2 : a : P.zipWith (\next prev -> a * next - q * prev) (P.drop 1 powers) powers
  where
    a = traceOfFrobenius c
    powers = tracePowers c

-- | Extension point count @N_m = q^m + 1 - (alpha^m + beta^m)@ for @m >= 1@,
-- by the exact integer recurrence on @s_m@ (oracle ledger W4). @N_1@ equals
-- 'countPoints'; @m < 1@ is 'Nothing'.
--
-- >>> extensionCount (Curve 5 1 0) 1
-- Just 4
-- >>> extensionCount (Curve 5 1 0) 2
-- Just 32
-- >>> extensionCount (Curve 5 1 0) 0
-- Nothing
extensionCount :: Curve -> Integer -> Maybe Integer
extensionCount c m
  | m < 1 = Nothing
  | otherwise = Just (q P.^ m + one - powerSum m)
  where
    q = curvePrime c
    powerSum index = tracePowers c P.!! fromIntegral index

-- | The first @n@ extension point counts @N_1 .. N_n@ in exact integers
-- (oracle ledger W4). @n <= 0@ gives @[]@.
--
-- >>> extensionCounts (Curve 5 1 0) 4
-- [4,32,148,640]
-- >>> extensionCounts (Curve 5 1 0) 0
-- []
extensionCounts :: Curve -> Int -> [Integer]
extensionCounts c n
  | n <= 0 = []
  | otherwise = [q P.^ m + one - tracePowers c P.!! m | m <- [1 .. fromIntegral n]]
  where
    q = curvePrime c

-- | For prime @p >= 5@, whether the trace @a_p@ gives a supersingular curve:
-- equivalent to @a_p = 0@ over @F_p@ (oracle ledger N5). 'Nothing' when @p < 5@
-- or @p@ is not prime, because the equivalence is stated for @p >= 5@ and other
-- criteria apply at small primes. This predicate is about the trace only; it
-- is not a certificate for other curve shapes.
--
-- >>> isSupersingularTrace 5 0
-- Just True
-- >>> isSupersingularTrace 5 2
-- Just False
-- >>> isSupersingularTrace 3 0
-- Nothing
-- >>> isSupersingularTrace 4 0
-- Nothing
isSupersingularTrace :: Integer -> Integer -> Maybe Bool
isSupersingularTrace p a
  | p < 5 || not prime = Nothing
  | otherwise = Just (a == zero)
  where
    prime = case primeExponents p of
      [(factor, 1)] -> factor == p
      _ -> False

-- | The @p >= 5@ supersingular predicate for a curve, via 'traceOfFrobenius'
-- and 'isSupersingularTrace' (oracle ledger N5).
--
-- >>> isSupersingularCurve (Curve 5 0 1)
-- Just True
-- >>> isSupersingularCurve (Curve 5 1 0)
-- Just False
-- >>> isSupersingularCurve (Curve 3 1 0)
-- Nothing
isSupersingularCurve :: Curve -> Maybe Bool
isSupersingularCurve c@(Curve p _ _) = isSupersingularTrace p (traceOfFrobenius c)
