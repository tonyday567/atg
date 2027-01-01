{-# LANGUAGE RebindableSyntax #-}

-- | Rational heights, product-formula arithmetic and adelic comparison witnesses.
--
-- Source ⟜ Sutherland, /Number Theory I/, Definitions 1.2 and 1.7 and
-- Theorem 1.9: @|x y|_v = |x|_v |y|_v@, @|x + y|_v <= |x|_v + |y|_v@, its
-- ultrametric strengthening for nonarchimedean places,
-- @|x|_p = p^(-v_p(x))@, and the product formula
-- @prod_{p <= infinity} |x|_p = 1@ on @Q^×@.
--
-- Validity boundary ⟜ scalar absolute values with explicitly supplied restriction
-- witnesses, not tensor spectral points; see "ATG" for the canonical finite-check
-- boundary.
--
-- Oracle ledger ⟜ A1–A6, B1 and the dump-derived P entries.
module ATG.Adelic
  ( Place (..),
    ScalarLocal (..),
    DiagonalAdelic (..),
    primeExponents,
    scalarLocals,
    scalarRatioLocals,
    scalarProductSum,
    scalarProductSumBits,
    scaleScalarLocals,
    diagonalAdelic,
    pAdicValuation,
    pAdicAbsolute,
    pAdicLogNormBits,
    primitiveEntries,
    primitiveFrobeniusSquared,
    tensorHeightBits,
    TensorLocal (..),
    tensorLocals,
    tensorLocalHeight,
    placewiseMinimumSum,
    placewiseMinimumNorms,
    localAdvantageSum,
    MatrixComparison (..),
    smithComparison,
    WeightedGap (..),
    weightedGapSum,
    GapBudgetOutcome (..),
    gapBudgetHolds,
    simultaneousGapWeight,
    placewiseChoicePenalty,
    PlacewiseChoice (..),
    PlacewiseBound (..),
    PlacewiseChoiceOutcome (..),
    placewiseChoiceBound,
  )
where

import ATG.Verdict (Verdict (..))
import Data.List (nub, sort)
import Data.List.NonEmpty (NonEmpty (..))
import Data.Maybe (fromMaybe)
import NumHask.Prelude
import NumHask.Space.Ball (Ball, exactBall, fromEndpoints, lowerBall, recipBall, upperBall)
import Prelude qualified as P

data Place = Infinity | Finite Integer
  deriving (Eq, Show)

data ScalarLocal = ScalarLocal
  { scalarPlace :: Place,
    scalarLogNorm :: Double
  }
  deriving (Eq, Show)

data DiagonalAdelic = DiagonalAdelic
  { diagonalGeometricLog :: Double,
    diagonalFiniteCoefficientLog :: Double,
    diagonalLocalLog :: Double,
    diagonalGap :: Double,
    diagonalHeight :: Double,
    diagonalHeightBound :: Double,
    diagonalInfiniteLog :: Double,
    diagonalInfiniteGap :: Double
  }
  deriving (Eq, Show)

-- | Prime factors and positive exponents of a nonzero integer's absolute value.
--
-- >>> primeExponents 360
-- [(2,3),(3,2),(5,1)]
-- >>> primeExponents (-12)
-- [(2,2),(3,1)]
primeExponents :: Integer -> [(Integer, Int)]
primeExponents value
  | value == 0 = []
  | otherwise = factors (abs value) 2
  where
    factors 1 _ = []
    factors n p
      | p * p > n = [(n, 1)]
      | otherwise =
          let (count, rest) = strip n p 0
              next = if p == 2 then 3 else p + 2
           in if count > 0 then (p, count) : factors rest next else factors n next
    strip n p count
      | n `rem` p == 0 = strip (n `quot` p) p (count + 1)
      | otherwise = (count, n)

-- | Local logarithmic absolute values over Q, with unit weights at every place.
-- The logarithmic norms are natural logarithms and satisfy
-- @sum_v log |x|_v = 0@ for every nonzero rational by the product formula
-- (oracle ledger A5).
--
-- >>> fmap (\locals -> abs (scalarProductSum locals) < 1e-12) (scalarLocals 30)
-- Just True
scalarLocals :: Integer -> Maybe (NonEmpty ScalarLocal)
scalarLocals value = scalarRatioLocals value 1

-- | Rational scalar local values, including negative exponents from the
-- denominator. This is the product-formula witness on @Q^×@ (oracle ledger
-- A5): the natural-log norms at all places sum to zero, up to floating-point
-- representation.
--
-- >>> fmap (\locals -> abs (scalarProductSum locals) < 1e-12) (scalarRatioLocals (-45) 28)
-- Just True
-- >>> scalarRatioLocals 0 3
-- Nothing
-- >>> scalarRatioLocals 3 0
-- Nothing
scalarRatioLocals :: Integer -> Integer -> Maybe (NonEmpty ScalarLocal)
scalarRatioLocals 0 _ = Nothing
scalarRatioLocals _ 0 = Nothing
scalarRatioLocals num den = Just $ ScalarLocal Infinity infinityLog :| finiteEntries
  where
    infinityLog = log (fromIntegral (abs num)) - log (fromIntegral (abs den))
    finiteEntries = fmap (\(p, depth) -> ScalarLocal (Finite p) (-(fromIntegral depth * log (fromIntegral p)))) signedFactors
    signedFactors = mergeFactors (primeExponents num) (fmap (\(p, depth) -> (p, -depth)) (primeExponents den))
    mergeFactors xs [] = xs
    mergeFactors [] ys = ys
    mergeFactors xs@((p, a) : rest) ys@((q, b) : rest')
      | p < q = (p, a) : mergeFactors rest ys
      | p > q = (q, b) : mergeFactors xs rest'
      | a + b == 0 = mergeFactors rest rest'
      | otherwise = (p, a + b) : mergeFactors rest rest'

-- | Sum the local logarithmic norms. The product formula (oracle ledger A5)
-- says this is zero on @Q^×@ up to floating-point representation.
--
-- >>> fmap (\total -> abs total < 1e-12) (scalarProductSum <$> scalarLocals 5)
-- Just True
scalarProductSum :: NonEmpty ScalarLocal -> Double
scalarProductSum = sum . fmap scalarLogNorm

-- | Multiply every local log norm by a common scalar weight. When the supplied
-- locals satisfy the product formula (oracle ledger A5), so does any common
-- rescaling.
--
-- >>> fmap (\locals -> abs (scalarProductSum (scaleScalarLocals 2.5 locals)) < 1e-12) (scalarLocals 12)
-- Just True
scaleScalarLocals :: Double -> NonEmpty ScalarLocal -> NonEmpty ScalarLocal
scaleScalarLocals lambda = fmap (\local -> local {scalarLogNorm = lambda * scalarLogNorm local})

-- $setup
-- >>> :m -Prelude
-- >>> :set -XRebindableSyntax
-- >>> import NumHask.Prelude
-- >>> import ATG.Adelic
-- >>> import ATG.Verdict
-- >>> import Data.List.NonEmpty (NonEmpty (..))
-- >>> import NumHask.Space.Ball

finite :: Double -> Bool
finite value = not (P.isNaN value || P.isInfinite value)

-- | The unit-separation diag(1,p^m) witness at the p-adic and infinite places. All logarithms are natural.
--
-- >>> fmap (\d -> abs (diagonalLocalLog d - log 1.5) < 1e-12) (diagonalAdelic 2 1 1)
-- Just True
-- >>> diagonalAdelic 4 1 1
-- Nothing
diagonalAdelic :: Integer -> Int -> Double -> Maybe DiagonalAdelic
diagonalAdelic p m lambda
  | not prime || m < 0 || not (finite lambda) || lambda <= 0 = Nothing
  | otherwise = Just $ DiagonalAdelic geometric 0 local gap height (lambda * height) infinite infiniteGap
  where
    prime = case primeExponents p of
      [(factor, 1)] -> factor == p
      _ -> False
    p' = fromIntegral p
    m' = fromIntegral m
    geometric = log 2
    local = log (1 + exp (-(m' * lambda * log p')))
    gap = geometric - local
    height = 0.5 * log (1 + exp (2 * m' * log p'))
    infiniteScale = 1 + lambda / 2
    infinite = infiniteScale * log (1 + exp (lambda * m' * log p' / infiniteScale))
    infiniteGap = geometric + lambda * height - infinite

-- | Convert the natural-log scalar product sum to bits.
scalarProductSumBits :: NonEmpty ScalarLocal -> Double
scalarProductSumBits locals = scalarProductSum locals / log 2

-- | The exact exponent of a prime in a nonzero rational (oracle ledger A4).
--
-- >>> pAdicValuation 2 (1 / 8)
-- Just (-3)
-- >>> pAdicValuation 2 8
-- Just 3
-- >>> pAdicValuation 4 8
-- Nothing
pAdicValuation :: Integer -> Rational -> Maybe Int
pAdicValuation p value
  | not prime || value == 0 || denominator value == 0 = Nothing
  | otherwise = Just (factorExponent (numerator value) - factorExponent (denominator value))
  where
    prime = case primeExponents p of
      [(factor, 1)] -> factor == p
      _ -> False
    factorExponent = fromMaybe 0 . lookup p . primeExponents

-- | Exact rational p-adic absolute value @|x|_p = p^(-v_p(x))@, with @|0|_p = 0@.
-- Returns 'Nothing' when the modulus is not prime. Oracle ledger A1, A2, A3
-- and A4: exact arithmetic witnesses multiplicativity
-- @|x y|_p = |x|_p |y|_p@ and the ultrametric inequality
-- @|x + y|_p <= max |x|_p |y|_p@ on the scalar domain. The ledger's A3 gap
-- (ultrametricity appeared only as a check title with no @|x+y|_p <= max@
-- test) is witnessed by the final concrete doctest here.
--
-- >>> pAdicAbsolute 2 (1 / 8)
-- Just (8 :% 1)
-- >>> pAdicAbsolute 3 (2 / 9)
-- Just (9 :% 1)
-- >>> pAdicAbsolute 2 0
-- Just (0 :% 1)
-- >>> pAdicAbsolute 4 8
-- Nothing
-- >>> ((*) <$> pAdicAbsolute 2 (3 / 4) <*> pAdicAbsolute 2 (1 / 2)) == pAdicAbsolute 2 (3 / 8)
-- True
-- >>> (\x y xy -> xy <= max x y) <$> pAdicAbsolute 2 2 <*> pAdicAbsolute 2 3 <*> pAdicAbsolute 2 (2 + 3)
-- Just True
pAdicAbsolute :: Integer -> Rational -> Maybe Rational
pAdicAbsolute p value
  | not prime = Nothing
  | value == zero = Just zero
  | otherwise = fmap valueOf (pAdicValuation p value)
  where
    prime = case primeExponents p of
      [(factor, 1)] -> factor == p
      _ -> False
    valueOf e
      | e >= 0 = 1 / fromInteger (p P.^ e)
      | otherwise = fromInteger (p P.^ negate e)

-- | Base-two logarithm of a rational's p-adic absolute value
-- (oracle ledger A4).
--
-- >>> pAdicLogNormBits 2 (1 / 8)
-- Just 3.0
-- >>> pAdicLogNormBits 2 (3 / 8)
-- Just 3.0
pAdicLogNormBits :: Integer -> Rational -> Maybe Double
pAdicLogNormBits p value = fmap (\valuation -> negate (fromIntegral valuation) * logBase 2 (fromIntegral p)) (pAdicValuation p value)

-- | Clear denominators and remove the greatest common entry divisor.
-- The result is a primitive integer representative of the same projective tensor.
--
-- >>> primitiveEntries [6 / 7, 9 / 7, 12 / 7]
-- Just [2,3,4]
-- >>> primitiveEntries [5 / 6]
-- Just [1]
-- >>> primitiveEntries [0,0]
-- Nothing
primitiveEntries :: [Rational] -> Maybe [Integer]
primitiveEntries values
  | null values || all (== 0) values || any ((== 0) . denominator) values = Nothing
  | otherwise = Just (fmap (`quot` commonDivisor) scaled)
  where
    commonDenominator = foldr (P.lcm . denominator) 1 values
    scaled = fmap (\value -> numerator value * (commonDenominator `quot` denominator value)) values
    commonDivisor = foldr (P.gcd . abs) 0 scaled

-- | Exact squared Frobenius norm of the primitive integer representative.
--
-- >>> primitiveFrobeniusSquared [6 / 7, 9 / 7, 12 / 7]
-- Just 29
primitiveFrobeniusSquared :: [Rational] -> Maybe Integer
primitiveFrobeniusSquared = fmap (sum . fmap (\value -> value * value)) . primitiveEntries

-- | Projective tensor height in bits, computed from a primitive integer representative.
--
-- >>> fmap (\height -> abs (height - logBase 2 (sqrt 29)) < 1e-12) (tensorHeightBits [6 / 7, 9 / 7, 12 / 7])
-- Just True
-- >>> tensorHeightBits [5 / 6]
-- Just 0.0
tensorHeightBits :: [Rational] -> Maybe Double
tensorHeightBits values = case primitiveFrobeniusSquared values of
  Nothing -> Nothing
  Just squares
    | not (finite result) -> Nothing
    | otherwise -> Just result
    where
      result = logBase 2 (sqrt (fromIntegral squares))

-- | A tensor's Frobenius norm at infinity or maximum entry norm at a finite
-- place. This is a tensor-height construction over the rational scalar domain,
-- not a Strassen spectral point on an abstract tensor: no tensor product norm
-- or restriction preorder is supplied here (oracle ledger A6/B1).
data TensorLocal = TensorLocal
  { tensorPlace :: Place,
    tensorLogNorm :: Double
  }
  deriving (Eq, Show)

-- | All nonzero local logarithmic tensor norms over Q, in bits. Finite places
-- with unit norm are omitted.
--
-- >>> fmap (fmap tensorPlace . toList) (tensorLocals [6 / 7, 9 / 7, 12 / 7])
-- Just [Infinity,Finite 3,Finite 7]
tensorLocals :: [Rational] -> Maybe (NonEmpty TensorLocal)
tensorLocals values
  | null values || all (== 0) values || any ((== 0) . denominator) values = Nothing
  | not (all finite (infinityLog : fmap tensorLogNorm finiteLocals)) = Nothing
  | otherwise = Just (TensorLocal Infinity infinityLog :| finiteLocals)
  where
    nonzero = filter (/= 0) values
    infinityLog = logBase 2 (sqrt (sum (fmap (\value -> fromRatio (value * value)) values)))
    primes = nub (sort (concatMap (\value -> fmap fst (primeExponents (numerator value) <> primeExponents (denominator value))) nonzero))
    finiteLocals = filter ((/= 0) . tensorLogNorm) (fmap finiteLocal primes)
    finiteLocal p = TensorLocal (Finite p) (maximum (fmap (fromMaybe 0 . pAdicLogNormBits p) nonzero))

-- | Sum the local tensor norms. This agrees with 'tensorHeightBits' on the same
-- rational list; the doctest is a concrete witness, not a theorem about an
-- arbitrary tensor.
--
-- >>> fmap (\locals -> abs (tensorLocalHeight locals - logBase 2 (sqrt 29)) < 1e-12) (tensorLocals [6 / 7, 9 / 7, 12 / 7])
-- Just True
tensorLocalHeight :: NonEmpty TensorLocal -> Double
tensorLocalHeight = sum . fmap tensorLogNorm

-- | Sum the placewise minima of two nonzero integer scalars, in bits.
-- Missing finite places carry their implicit unit norm.
--
-- >>> fmap (\b -> lowerBall b < (-49 / 10) && upperBall b > (-491 / 100)) (placewiseMinimumSum 1 30)
-- Just True
placewiseMinimumSum :: Integer -> Integer -> Maybe (Ball Rational)
placewiseMinimumSum left right = placewiseMinimumNorms (left :| [right])

-- | Sum placewise minima of a nonempty finite list of nonzero integer scalars,
-- as a rigorous base-two logarithmic 'Ball Rational' enclosure.
--
-- >>> fmap (\b -> lowerBall b < (-61 / 10) && upperBall b > (-62 / 10)) (placewiseMinimumNorms (1 :| [8, 9]))
-- Just True
placewiseMinimumNorms :: NonEmpty Integer -> Maybe (Ball Rational)
placewiseMinimumNorms values
  | 0 `elem` valueList = Nothing
  | otherwise = productMaybe >>= log2RationalBall
  where
    valueList = toList values
    absValues = fmap abs valueList
    infinityMinimum = minimum (fmap fromInteger absValues)
    primes = nub (sort (concatMap (fmap fst . primeExponents) absValues))
    finiteMinimum p = fmap minimum (P.mapM (\value -> pAdicAbsolute p (fromInteger value)) absValues)
    productMaybe = do
      minima <- P.traverse finiteMinimum primes
      pure (infinityMinimum * product minima)

-- | The local advantage of the scalars 1 and the product of distinct primes,
-- in base-two logarithmic bits.
--
-- >>> fmap (\b -> lowerBall b < (-49 / 10) && upperBall b > (-491 / 100)) (localAdvantageSum (2 :| [3, 5]))
-- Just True
-- >>> localAdvantageSum (2 :| [2, 3])
-- Nothing
localAdvantageSum :: NonEmpty Integer -> Maybe (Ball Rational)
localAdvantageSum primes
  | nub primeList /= primeList || not (all prime primeList) = Nothing
  | otherwise = placewiseMinimumSum 1 (product primeList)
  where
    primeList = toList primes
    prime p = case primeExponents p of
      [(factor, 1)] -> factor == p
      _ -> False

-- | The two sides of the integer-matrix Smith-factor comparison, as rigorous
-- base-two logarithmic enclosures (bits). The paper states the inequality in
-- natural logarithms (Dec 14 Simultaneous comparison, main.tex:90); changing
-- logarithm base rescales both sides by the same positive constant, so the
-- inequality is unchanged.
data MatrixComparison = MatrixComparison
  { matrixLocalSum :: Ball Rational,
    matrixHeightBound :: Ball Rational
  }
  deriving (Eq, Show)

-- | Evaluate the Dec 14 Simultaneous-comparison Smith-factor inequality
-- @sum_p log(q / sum_j |d_j|_p^lambda) <= lambda * log ||T||_F@
-- (main.tex:94-103), in base-two bits, for independently supplied positive
-- Smith factors in divisibility-chain order, the squared Frobenius norm
-- @||T||_F^2@ as a rational, and @lambda > 0@. The supplied factors must
-- satisfy the Smith divisibility chain; this function neither computes nor
-- certifies a Smith decomposition.
--
-- >>> fmap (\result -> memberBall 0 (matrixLocalSum result - matrixHeightBound result)) (smithComparison (6 :| []) 36 1)
-- Just True
-- >>> fmap (\result -> lowerBall (matrixLocalSum result) <= upperBall (matrixHeightBound result)) (smithComparison (1 :| [4]) 17 1)
-- Just True
-- >>> smithComparison (2 :| [3]) 9 1
-- Nothing
smithComparison :: NonEmpty Integer -> Rational -> Rational -> Maybe MatrixComparison
smithComparison factors frobeniusSquared lambda
  | any (<= 0) factorList || not divisibilityChain = Nothing
  | lambda <= 0 || frobeniusSquared <= 0 = Nothing
  | otherwise = do
      localPart <- P.traverse primeLog primes
      heightLog <- log2RationalBall frobeniusSquared
      pure (MatrixComparison (sumBalls localPart) (ballScale (lambda / 2) heightLog))
  where
    factorList = toList factors
    divisibilityChain = and (zipWith (\left right -> right `rem` left == 0) factorList (drop 1 factorList))
    rank = length factorList
    primes = nub (sort (concatMap (fmap fst . primeExponents) factorList))
    primeLog p = do
      terms <- P.traverse (factorTerm p) factorList
      let average = ballScale (1 / fromIntegral rank) (sumBalls terms)
      inverseAverage <- recipBall average
      log2Ball inverseAverage
    factorTerm p factor =
      let ord = fromMaybe 0 (P.lookup p (primeExponents factor))
          powerExponent = negate (lambda * fromIntegral ord)
       in powRationalBall (fromInteger p) powerExponent

-- | A normalized place weight and an expected local gap, exact rationals.
data WeightedGap = WeightedGap
  { gapPlaceWeight :: Rational,
    gapExpected :: Rational
  }
  deriving (Eq, Show)

-- | Sum expected gaps against normalized local weights, with input validation
-- only ('Maybe' for malformed weights/gaps, never a claim). The comparison
-- theorem is in Dec 11 /Adelic comparison for tensors and Hodge filtrations/,
-- Theorem A.1 (main.tex:386-437), and Dec 14 /Simultaneous adelic comparison
-- and arithmetic tensor geometry/, Theorem 1.3 (main.tex:215-240): the weighted
-- sum of expected comparison gaps is bounded by @lambda * h(T)@. Those papers
-- state natural logarithms; using the same log base on both sides preserves
-- the inequality.
--
-- >>> weightedGapSum [WeightedGap (1 / 2) 2, WeightedGap (1 / 2) 4]
-- Just (3 :% 1)
-- >>> weightedGapSum [WeightedGap (-1) 2]
-- Nothing
weightedGapSum :: [WeightedGap] -> Maybe Rational
weightedGapSum gaps
  | any invalid gaps = Nothing
  | otherwise = Just (sum (fmap (\(WeightedGap weight gap) -> weight * gap) gaps))
  where
    invalid (WeightedGap weight gap) = weight < 0 || gap < 0

-- | Outcome of the global comparison budget: the weighted gap sum when the
-- premises hold, or an explicit premise failure.
data GapBudgetOutcome
  = GapBudgetSettled Rational
  | GapBudgetPremiseFailed
  deriving (Eq, Show)

-- | Check the global comparison budget @sum_v n_v gap_v <= lambda * h(T)@
-- (Dec 11 Adelic comparison, Theorem A.1, main.tex:386-437; Dec 14
-- Simultaneous comparison, Theorem 1.3, main.tex:215-240). The payload carries
-- the exact weighted gap sum for @Holds@ and @Refuted@; invalid parameters
-- (nonpositive @lambda@, negative @height@, negative weights/gaps) are
-- @Inconclusive GapBudgetPremiseFailed@, never collapsed with @Refuted@.
--
-- >>> gapBudgetHolds 1 5 [WeightedGap 1 2]
-- Holds (GapBudgetSettled (2 :% 1))
-- >>> gapBudgetHolds 1 1 [WeightedGap 1 2]
-- Refuted (GapBudgetSettled (2 :% 1))
-- >>> gapBudgetHolds 1 5 [WeightedGap (-1) 2]
-- Inconclusive GapBudgetPremiseFailed
gapBudgetHolds :: Rational -> Rational -> [WeightedGap] -> Verdict GapBudgetOutcome
gapBudgetHolds lambda height gaps
  | lambda <= 0 || height < 0 = Inconclusive GapBudgetPremiseFailed
  | otherwise = case weightedGapSum gaps of
      Nothing -> Inconclusive GapBudgetPremiseFailed
      Just total
        | total <= lambda * height -> Holds (GapBudgetSettled total)
        | otherwise -> Refuted (GapBudgetSettled total)

-- | Markov bound on the total weight where at least one of several expected
-- gaps exceeds the threshold, as an exact rational formula with validation.
--
-- Provenance unclear ⟜ this helper's formula was not located in the Dec 11
-- /Adelic comparison/ or Dec 14 /Simultaneous adelic comparison/ papers; no
-- paper citation is claimed. It is retained only as a finite arithmetic test
-- helper.
--
-- >>> simultaneousGapWeight (1 / 2) (1 / 4) [1, 2]
-- Just (6 :% 1)
simultaneousGapWeight :: Rational -> Rational -> [Rational] -> Maybe Rational
simultaneousGapWeight lambda threshold heights
  | null heights || lambda <= 0 || threshold <= 0 || any (< 0) heights = Nothing
  | otherwise = Just (lambda * sum heights / threshold)

-- | The additive penalty in the placewise-choice aggregate, as a rigorous
-- base-two logarithmic 'Ball Rational' enclosure. With
-- @gamma = sigma/(2(sigma+20))@, it is
-- @w * log2(3/(2^gamma-1))@; the exponent is significant. The gamma and
-- penalty formulas have unclear paper provenance (not located in Dec 11 or
-- Dec 14); no paper citation is claimed. All logarithms here are base two.
--
-- >>> placewiseChoicePenalty 0 1
-- Nothing
-- >>> fmap (\b -> lowerBall b < 4 && upperBall b > 3) (placewiseChoicePenalty 20 1)
-- Just True
placewiseChoicePenalty :: Rational -> Rational -> Maybe (Ball Rational)
placewiseChoicePenalty sigma width
  | sigma <= 0 || width <= 0 = Nothing
  | otherwise = do
      twoGamma <- powRationalBall 2 gamma
      inverseDenominator <- recipBall (twoGamma - exactBall 1)
      let ratio = exactBall 3 * inverseDenominator
      logRatio <- log2Ball ratio
      pure (ballScale width logRatio)
  where
    gamma = sigma / (2 * (sigma + 20))

-- | Aggregate numerical hypotheses for placewise choice, exact rationals. The
-- two positive-sum fields are the weighted @log+@ budgets for errors and
-- approximants. The gamma/penalty provenance is unclear as noted at
-- 'placewiseChoicePenalty'; the tensor-level decompositions and local
-- measurements remain external inputs to this numerical witness.
data PlacewiseChoice = PlacewiseChoice
  { choiceSigma :: Rational,
    choiceWidth :: Rational,
    choiceHeight0 :: Rational,
    choiceErrorLogSum :: Rational,
    choiceErrorPositiveSum :: Rational,
    choiceApproximantPositiveSum :: Rational,
    choiceApproximantHeights :: NonEmpty Rational
  }
  deriving (Eq, Show)

-- | The certified aggregate bound and its penalty enclosure, in base-two bits.
data PlacewiseBound = PlacewiseBound
  { placewisePenaltyBall :: Ball Rational,
    placewiseBoundBall :: Ball Rational
  }
  deriving (Eq, Show)

-- | Outcome of validating the aggregate placewise hypotheses: a certified
-- bound enclosure, or an explicit premise failure.
data PlacewiseChoiceOutcome
  = PlacewiseChoiceSettled PlacewiseBound
  | PlacewiseChoicePremiseFailed
  deriving (Eq, Show)

-- | Validate the aggregate placewise hypotheses and return
-- @max_v H(Yv) + penalty@ as a rigorous base-two logarithmic 'Ball Rational'
-- enclosure. Valid hypotheses yield @Holds (PlacewiseChoiceSettled ...)@;
-- failed aggregate hypotheses yield @Inconclusive PlacewiseChoicePremiseFailed@
-- rather than a bare 'Maybe'. Tensor-level decompositions and local
-- measurements remain external inputs to this numerical witness.
--
-- >>> case placewiseChoiceBound (PlacewiseChoice 2 1 2 (-4) 0 0 (0 :| [])) of Holds (PlacewiseChoiceSettled result) -> lowerBall (placewiseBoundBall result) > 0; _ -> False
-- True
-- >>> isInconclusive (placewiseChoiceBound (PlacewiseChoice 2 1 1 (-4) 0 0 (0 :| [])))
-- True
placewiseChoiceBound :: PlacewiseChoice -> Verdict PlacewiseChoiceOutcome
placewiseChoiceBound choice
  | sigma <= 0 || width <= 0 || height0 <= 2 / sigma = Inconclusive PlacewiseChoicePremiseFailed
  | choiceErrorLogSum choice > negate (sigma * height0) = Inconclusive PlacewiseChoicePremiseFailed
  | errorPositive < 0 || errorPositive > 10 * height0 || approximantPositive < 0 || approximantPositive > 10 * height0 = Inconclusive PlacewiseChoicePremiseFailed
  | any (< 0) heights = Inconclusive PlacewiseChoicePremiseFailed
  | otherwise = case placewiseChoicePenalty sigma width of
      Nothing -> Inconclusive PlacewiseChoicePremiseFailed
      Just penalty ->
        let bound = exactBall (maximum heights) + penalty
         in Holds (PlacewiseChoiceSettled (PlacewiseBound penalty bound))
  where
    sigma = choiceSigma choice
    width = choiceWidth choice
    height0 = choiceHeight0 choice
    errorPositive = choiceErrorPositiveSum choice
    approximantPositive = choiceApproximantPositiveSum choice
    heights = toList (choiceApproximantHeights choice)

-- Private helpers: rigorous rational interval arithmetic for logarithms and
-- exponentials. They return 'Ball Rational' enclosures only, never floating
-- point, and round outward to a bounded denominator after each nonlinear step.

ballScale :: Rational -> Ball Rational -> Ball Rational
ballScale factor interval = exactBall factor * interval

ballDivide :: Ball Rational -> Ball Rational -> Maybe (Ball Rational)
ballDivide intervalNumerator intervalDenominator = do
  inverse <- recipBall intervalDenominator
  pure (intervalNumerator * inverse)

sumBalls :: [Ball Rational] -> Ball Rational
sumBalls = foldr (+) (exactBall 0)

floorRational :: Rational -> Integer
floorRational value
  | denominatorValue < 0 = P.div (negate numeratorValue) (negate denominatorValue)
  | otherwise = P.div numeratorValue denominatorValue
  where
    numeratorValue = numerator value
    denominatorValue = denominator value

ceilRational :: Rational -> Integer
ceilRational value = negate (floorRational (negate value))

roundOutBall :: Integer -> Ball Rational -> Ball Rational
roundOutBall bits interval = fromEndpoints (scaledToRational lowScaled) (scaledToRational highScaled)
  where
    grid = 2 P.^ bits
    lowScaled = floorRational (lowerBall interval * fromInteger grid)
    highScaled = ceilRational (upperBall interval * fromInteger grid)
    scaledToRational scaled = fromInteger scaled / fromInteger grid

pow2Rational :: Integer -> Rational
pow2Rational powerExponent
  | powerExponent >= 0 = fromInteger (2 P.^ powerExponent)
  | otherwise = 1 / fromInteger (2 P.^ negate powerExponent)

floorLog2Rational :: Rational -> Integer
floorLog2Rational value = go 0
  where
    go n
      | value < pow2Rational n = go (n - 1)
      | value >= pow2Rational (n + 1) = go (n + 1)
      | otherwise = n

-- | Rational endpoints enclosing @log y@ for @y >= 1@ using the atanh series
-- @log y = 2 * sum_{i>=0} z^(2i+1)/(2i+1)@ with @z=(y-1)/(y+1) in [0,1/3)@.
logSeriesBounds :: Rational -> (Rational, Rational)
logSeriesBounds z = go 0 1 z 0
  where
    zSquared = z * z
    go :: Integer -> Integer -> Rational -> Rational -> (Rational, Rational)
    go i oddPower power acc
      | i >= 24 =
          let tailBound = 2 * power / fromInteger oddPower / (1 - zSquared)
           in (acc, acc + tailBound)
      | otherwise =
          go (i + 1) (oddPower + 2) (power * zSquared) (acc + 2 * power / fromInteger oddPower)

ln2Ball :: Ball Rational
ln2Ball = fromEndpoints lower upper
  where
    (lower, upper) = logSeriesBounds (1 / 3)

lnBallRational :: Rational -> Maybe (Ball Rational)
lnBallRational value
  | value <= 0 = Nothing
  | otherwise = Just (roundOutBall 24 (ballScale (fromInteger n) ln2Ball + logY))
  where
    n = floorLog2Rational value
    y = value / pow2Rational n
    z = (y - 1) / (y + 1)
    (logLower, logUpper) = logSeriesBounds z
    logY = fromEndpoints logLower logUpper

log2RationalBall :: Rational -> Maybe (Ball Rational)
log2RationalBall value = do
  logValue <- lnBallRational value
  intermediate <- ballDivide logValue ln2Ball
  pure (roundOutBall 24 intermediate)

log2Ball :: Ball Rational -> Maybe (Ball Rational)
log2Ball interval
  | lowerBall interval <= 0 = Nothing
  | otherwise = do
      lowLog <- lnBallRational (lowerBall interval)
      highLog <- lnBallRational (upperBall interval)
      let logInterval = fromEndpoints (lowerBall lowLog) (upperBall highLog)
      intermediate <- ballDivide logInterval ln2Ball
      pure (roundOutBall 24 intermediate)

-- | Rational endpoints enclosing @exp x@: Taylor lower and geometric tail
-- upper for @x >= 0@; reciprocal for @x < 0@.
expRationalBounds :: Rational -> (Rational, Rational)
expRationalBounds x
  | x == 0 = (1, 1)
  | x < 0 =
      let (lower, upper) = expRationalBounds (negate x)
       in (1 / upper, 1 / lower)
  | otherwise = (lowerSum, lowerSum + 2 * nextTerm)
  where
    ceilingValue = (numerator x + denominator x - 1) `quot` denominator x
    terms = 24 + 2 * ceilingValue
    (lowerSum, nextTerm) = go 0 1 0
    go :: Integer -> Rational -> Rational -> (Rational, Rational)
    go k term acc
      | k > terms = (acc, term)
      | otherwise = go (k + 1) (term * x / fromInteger (k + 1)) (acc + term)

powRationalBall :: Rational -> Rational -> Maybe (Ball Rational)
powRationalBall base powerExponent
  | base <= 0 = Nothing
  | powerExponent == 0 || base == 1 = Just (exactBall 1)
  | otherwise = do
      logBaseValue <- lnBallRational base
      let scaledLog = ballScale powerExponent logBaseValue
          (lowerExp, _) = expRationalBounds (lowerBall scaledLog)
          (_, upperExp) = expRationalBounds (upperBall scaledLog)
      pure (roundOutBall 24 (fromEndpoints lowerExp upperExp))
