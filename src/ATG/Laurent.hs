{-# LANGUAGE RebindableSyntax #-}

-- | Laurent polynomials with exact integer exponents, local Euler factors and
-- certified Euler-product truncations.
--
-- A Laurent polynomial is stored as ascending terms with absolute exponents, so
-- the valuation is available without special cases. Multiplication adds
-- exponents and convolves coefficients, evaluation is exact at rational
-- arguments, and the reciprocal of a local factor is an exact power series. An
-- Euler product over rational places then carries an exact rational coefficient
-- at every @n@, compared against an independent oracle by 'certifyEuler' with a
-- 'Verdict' rather than an absence of error.
module ATG.Laurent
  ( Laurent,
    laurent,
    shift,
    termsL,
    degreeL,
    multiplyL,
    evaluateAt,
    inverseSeries,
    LocalFactor (..),
    localFactor,
    localInverse,
    eulerCoefficients,
    newtonPowerSums,
    expSeries,
    certifyEuler,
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
-- >>> import ATG.Laurent

-- | A Laurent polynomial as absolute exponents with nonzero coefficients.
newtype Laurent a = Laurent [(Int, a)]
  deriving (Eq, Show)

normalize :: (Eq a, Additive a) => [(Int, a)] -> [(Int, a)]
normalize = filter ((/= zero) . snd) . combine . sortOn fst
  where
    combine [] = []
    combine (term : rest) = step term rest
    step (e, c) [] = [(e, c)]
    step (e, c) ((e', c') : rest)
      | e == e' = step (e, c + c') rest
      | otherwise = (e, c) : step (e', c') rest

-- | Construct a Laurent polynomial from absolute exponents, combining equal
-- exponents and dropping zeros.
--
-- >>> termsL (laurent [(2, 3 :: Int), (0, 1), (2, -1)])
-- [(0,1),(2,2)]
laurent :: (Eq a, Additive a) => [(Int, a)] -> Laurent a
laurent = Laurent . normalize

-- | The valuation: the smallest exponent with a nonzero coefficient. The zero
-- Laurent polynomial has valuation zero by convention.
--
-- >>> shift (laurent [(3, 1 :: Int), (5, 2)])
-- 3
shift :: Laurent a -> Int
shift (Laurent []) = 0
shift (Laurent ((e, _) : _)) = e

-- | Nonzero terms in ascending exponent order.
termsL :: Laurent a -> [(Int, a)]
termsL (Laurent ts) = ts

-- | Largest exponent with a nonzero coefficient.
degreeL :: Laurent a -> Maybe Int
degreeL (Laurent []) = Nothing
degreeL (Laurent ts) = Just (fst (P.last ts))

-- | Multiply: exponents add, coefficients convolve.
--
-- >>> termsL (multiplyL (laurent [(1, 2 :: Int)]) (laurent [(-1, 3)]))
-- [(0,6)]
multiplyL :: (Eq a, Additive a, Multiplicative a) => Laurent a -> Laurent a -> Laurent a
multiplyL (Laurent as) (Laurent bs) = laurent [(e + e', a * b) | (e, a) <- as, (e', b) <- bs]

-- | Evaluate exactly at a rational argument.
--
-- >>> evaluateAt (2 :: Rational) (laurent [(1, 3 :: Rational), (-2, 1)])
-- 25 :% 4
evaluateAt :: (Additive a, Divisive a) => a -> Laurent a -> a
evaluateAt x l = P.foldl (\acc (e, c) -> acc + c * power e) zero (termsL l)
  where
    power e
      | e >= 0 = P.foldl (*) one (P.replicate e x)
      | otherwise = one / P.foldl (*) one (P.replicate (negate e) x)

-- | Coefficients of the reciprocal of @1 + a_1 X + a_2 X^2 + ...@ as a power
-- series, truncated after @n@ terms, in exact rational arithmetic.
--
-- >>> inverseSeries [1, -5, 6] 4
-- [1 :% 1,5 :% 1,19 :% 1,65 :% 1]
inverseSeries :: [Rational] -> Int -> [Rational]
inverseSeries qs n = P.take n (P.map b [0 ..])
  where
    a k = if k < P.length qs then qs P.!! k else zero
    b k
      | k == 0 = one / a 0
      | otherwise = negate (sum [a j * b (k - j) | j <- [1 .. k]]) / a 0

-- | A rational place: its norm (a prime) and the ascending coefficients of the
-- local factor @Q_v(X)@ in @X = q_v^{-s}@, with constant term one.
data LocalFactor = LocalFactor
  { localNorm :: Integer,
    localPoly :: [Rational]
  }
  deriving (Eq, Show)

-- | Construct a local factor, rejecting a non-unit constant term or a
-- non-positive norm.
--
-- >>> fmap localPoly (localFactor 7 [1, -2, 7])
-- Just [1 :% 1,(-2) :% 1,7 :% 1]
-- >>> localFactor 7 [2, -2]
-- Nothing
localFactor :: Integer -> [Rational] -> Maybe LocalFactor
localFactor norm poly = case poly of
  [] -> Nothing
  (c : _)
    | norm <= 0 -> Nothing
    | c /= one -> Nothing
    | otherwise -> Just (LocalFactor norm poly)

-- | Reciprocal series coefficients of a local factor, truncated to @n@ terms.
--
-- >>> localInverse 3 (LocalFactor 2 [1, -1])
-- [1 :% 1,1 :% 1,1 :% 1]
localInverse :: Int -> LocalFactor -> [Rational]
localInverse n (LocalFactor _ poly) = inverseSeries poly n

log2Floor :: Integer -> Int
log2Floor n = if n < 2 then 0 else 1 + log2Floor (n `P.div` 2)

-- | Exact Euler-product coefficients for @n <= limit@ over the rational prime
-- places supplied. A place of norm @p@ contributes its reciprocal series
-- coefficient @b_k@ at the index @p^k@, and the coefficient of @n@ is the
-- product over the primes dividing @n@. Places not supplied are absent from
-- the product, so the result is an honest truncation, not a completed Euler
-- product; 'certifyEuler' must be given an oracle over the same prime set (or a
-- larger limit) to interpret a disagreement correctly.
--
-- >>> eulerCoefficients [LocalFactor 2 [1, -1], LocalFactor 3 [1, -1]] 6
-- [(1,1 :% 1),(2,1 :% 1),(3,1 :% 1),(4,1 :% 1),(5,0 :% 1),(6,1 :% 1)]
eulerCoefficients :: [LocalFactor] -> Integer -> [(Integer, Rational)]
eulerCoefficients factors limit = [(n, productOf n) | n <- [1 .. limit]]
  where
    depth = log2Floor limit + 2
    table = [(localNorm f, localInverse depth f) | f <- factors]
    localCoefficient p e = case P.lookup p table of
      Nothing -> zero
      Just series -> series P.!! e
    productOf n = P.foldl (\acc (p, e) -> acc * localCoefficient p e) one (primeExponents n)

-- | Power sums @p_1 .. p_n@ of the roots of a local factor, from Newton's
-- identities. The input is the ascending coefficient list @[1, q_1 .. q_d]@ of
-- @Q(X) = prod_i (1 - alpha_i X)@, so @p_k = sum_i alpha_i^k@. These are the
-- coefficients of the log-form Euler product @exp (sum_k p_k X^k / k)@.
--
-- >>> newtonPowerSums [1, -5, 6] 4
-- [5 :% 1,13 :% 1,35 :% 1,97 :% 1]
newtonPowerSums :: [Rational] -> Int -> [Rational]
newtonPowerSums qs n = P.take n (map p [1 ..])
  where
    d = P.length qs - 1
    q k = if k >= 0 && k <= d then qs P.!! k else zero
    p k
      | k <= d = negate (sum [q i * p (k - i) | i <- [1 .. k - 1]] + fromIntegral k * q k)
      | otherwise = negate (sum [q i * p (k - i) | i <- [1 .. d]])

-- | The exponential of a power series @exp (sum_{k>=1} c_k X^k)@, truncated
-- after @n@ terms, by the recurrence @m e_m = sum_{k=1..m} k c_k e_{m-k}@.
--
-- >>> expSeries [1, 1] 4
-- [1 :% 1,1 :% 1,3 :% 2,7 :% 6]
expSeries :: [Rational] -> Int -> [Rational]
expSeries cs n = P.take n (map e [0 ..])
  where
    c k = if k >= 1 && k <= P.length cs then cs P.!! (k - 1) else zero
    e 0 = one
    e m = sum [fromIntegral k * c k * e (m - k) | k <- [1 .. m]] / fromIntegral m

-- | Compare computed Euler coefficients against an oracle in ascending index
-- order. The first value disagreement 'Refuted's with its index; running out of
-- computed terms before the oracle is settled returns 'Inconclusive' with the
-- first missing index; full agreement returns 'Holds' with the count of oracle
-- entries certified.
--
-- >>> certifyEuler [(1, 1), (2, 1)] [(1, 1), (2, 1)]
-- Holds 2
-- >>> certifyEuler [(1, 1), (2, 2)] [(1, 1), (2, 1)]
-- Refuted 2
-- >>> certifyEuler [(1, 1)] [(1, 1), (2, 1)]
-- Inconclusive 2
certifyEuler :: [(Integer, Rational)] -> [(Integer, Rational)] -> Verdict Integer
certifyEuler computed oracle = go (sortOn fst oracle)
  where
    go [] = Holds (fromIntegral (length oracle))
    go ((n, oracleValue) : rest) = case P.lookup n computed of
      Nothing -> Inconclusive n
      Just computedValue
        | computedValue /= oracleValue -> Refuted n
        | otherwise -> go rest
