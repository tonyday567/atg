{-# LANGUAGE RebindableSyntax #-}

-- | Elementary modular-comparison constructions.
-- Source ⟜ Paper I, §§5–8 and Theorem 8.1. Geometric extension and modular
-- spectral planes are cited inputs, not constructions in this module.
module ATG.Modular
  ( normTailRate,
    divisibilityExponent,
    survivingTerms,
    signedPermutationGram,
    modularGrid,
    refinedPlanarBound,
  )
where

import ATG.Functional (shannonEntropy)
import ATG.TwoError (ErrorRates (..), validErrorRates)
import Control.Monad (replicateM)
import Data.List (permutations)
import NumHask.Array qualified as A
import NumHask.Array.Shape qualified as S
import NumHask.Prelude
import Prelude qualified as P

-- $setup
-- >>> :m -Prelude
-- >>> :set -XRebindableSyntax
-- >>> import NumHask.Array qualified as A
-- >>> import NumHask.Prelude
-- >>> import ATG.Modular
-- >>> import ATG.TwoError

finite :: Double -> Bool
finite value = not (P.isNaN value || P.isInfinite value)

-- | Base-two logarithm of the generalized norm-tail bound per tensor factor.
-- The tail decays when this rate is negative.
--
-- >>> let alpha = logBase 2 (1 + 3 * 0.001)
-- >>> fmap (\rate -> abs rate < 1e-12) (normTailRate 2 alpha 0.001)
-- Just True
-- >>> fmap (< 0) (normTailRate 2 (alpha + 0.01) 0.001)
-- Just True
normTailRate :: Double -> Double -> Double -> Maybe Double
normTailRate scale cutoff eps
  | not (all finite [scale, cutoff, eps]) || scale <= 1 || cutoff < 0 || eps < 0 = Nothing
  | not (finite result) = Nothing
  | otherwise = Just result
  where
    result = logBase 2 (1 + (1 + scale) * eps) - cutoff * logBase 2 scale

-- | Guaranteed dyadic divisibility exponent @q*j-b*(n-j)@, computed without
-- machine-integer overflow.
--
-- >>> divisibilityExponent 2 6 8 2
-- Just 0
-- >>> divisibilityExponent 2 6 8 3
-- Just 8
divisibilityExponent :: Int -> Int -> Int -> Int -> Maybe Integer
divisibilityExponent denominatorBits divisibleBits copies divisibleCopies
  | denominatorBits < 0 || divisibleBits < 1 || copies < 0 || divisibleCopies < 0 || divisibleCopies > copies = Nothing
  | otherwise = Just (q * j - b * (n - j))
  where
    b = P.toInteger denominatorBits
    q = P.toInteger divisibleBits
    n = P.toInteger copies
    j = P.toInteger divisibleCopies

-- | The surviving fraction after strict norm and divisibility cutoffs.
--
-- >>> let Just rates = errorRates 1 99 0.001
-- >>> fmap (\fraction -> fraction > 0.98 && fraction < 0.99) (survivingTerms rates 0.005 0.011)
-- Just True
survivingTerms :: ErrorRates -> Double -> Double -> Maybe Double
survivingTerms rates normCutoff divisibleCutoff
  | not (validErrorRates rates) || not (all finite [normCutoff, divisibleCutoff]) = Nothing
  | normCutoff <= normPenalty rates || divisibleCutoff <= denominatorPenalty rates || normCutoff + divisibleCutoff >= 1 = Nothing
  | otherwise = Just (1 - normCutoff - divisibleCutoff)

-- | Average @(VQ)^T(VQ)@ over every column sign and permutation of a finite
-- rational matrix. This enumerates the exact finite distribution. The computed
-- Gram matrix uses the same dynamic array carrier as the rank and spectral APIs.
--
-- >>> signedPermutationGram (A.array [2,2] [2,0,1,1]) == Just (A.array [2,2] [3,0,0,3])
-- True
-- >>> signedPermutationGram (A.array [2,2] [1,2,3])
-- Nothing
signedPermutationGram :: A.Array Rational -> Maybe (A.Array Rational)
signedPermutationGram matrix = do
  (rows, columnCount) <- matrixDimensions
  if rows == 0 || columnCount == 0
    then Nothing
    else Just (A.tabulate [columns, columns] averageEntry)
  where
    matrixDimensions
      | A.rank matrix == 2 && A.validate matrix = Just (S.getDim 0 (A.shape matrix), S.getDim 1 (A.shape matrix))
      | otherwise = Nothing
    columns = S.getDim 1 (A.shape matrix)
    indices = [0 .. columns - 1]
    transforms = [(order, signs) | order <- permutations indices, signs <- replicateM columns [1, -1]]
    transformed order signs source row = (matrix `A.index` [source, order !! row]) * (signs !! row)
    averageEntry [row, column] =
      sum
        [ sum [transformed order signs source row * transformed order signs source column | source <- [0 .. S.getDim 0 (A.shape matrix) - 1]]
        | (order, signs) <- transforms
        ]
        / fromIntegral (length transforms)
    averageEntry _ = error "signedPermutationGram: non-matrix index"

-- | Complete a square grid with @z = -u-v (mod d)@ from its west and south
-- boundaries. Rows run northward and columns run eastward. Row lists remain the
-- carrier here: this is a recursively defined boundary/grid datum, not an
-- elimination or matrix-multiplication input.
--
-- >>> modularGrid 2 [1,0,1] [0,1,1]
-- Just [[1,0,1],[1,1,0],[0,1,1]]
-- >>> modularGrid 0 [1] [0]
-- Nothing
modularGrid :: Int -> [Int] -> [Int] -> Maybe [[Int]]
modularGrid modulus west south
  | modulus <= 0 || size == 0 || length west /= size || length south /= size = Nothing
  | otherwise = Just grid
  where
    size = length west
    indices = [0 .. size - 1]
    grid = [[cell row column | column <- indices] | row <- indices]
    cell row column = negate (incomingWest + incomingSouth) `P.mod` modulus
      where
        incomingWest = if column == 0 then west !! row else grid !! row !! (column - 1)
        incomingSouth = if row == 0 then south !! column else grid !! (row - 1) !! column

-- | Evaluate Paper I Theorem 8.1's refined estimate as a lower bound on @P(Z)@.
-- The two excess arguments are the nonnegative @K_L@ and @K_G@ inputs.
--
-- >>> refinedPlanarBound (ErrorRates 0 0 1) 1.5 0 0 1.5
-- Just 1.5
refinedPlanarBound :: ErrorRates -> Double -> Double -> Double -> Double -> Maybe Double
refinedPlanarBound rates width normExcess divisibleExcess sumScale
  | not (validErrorRates rates) = Nothing
  | not (all finite [width, normExcess, divisibleExcess, sumScale]) = Nothing
  | any (< 0) [width, normExcess, divisibleExcess, sumScale] = Nothing
  | not (finite result) = Nothing
  | otherwise = Just result
  where
    result = width - (normPenalty rates * normExcess + denominatorPenalty rates * divisibleExcess + sumScale * entropy) / survivingFraction rates
    entropy = shannonEntropy [survivingFraction rates, normPenalty rates, denominatorPenalty rates]
