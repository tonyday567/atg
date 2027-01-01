{-# LANGUAGE RebindableSyntax #-}

-- | Chapter 13 product-formula, height and adelic-comparison witnesses.
module Main (main) where

import ATG.Adelic
import ATG.Verdict (Verdict (..))
import Data.List.NonEmpty (NonEmpty (..))
import Example.Oracle
import NumHask.Prelude
import NumHask.Space.Ball (Ball, lowerBall, upperBall)
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hPutStrLn, stderr)
import Text.Printf (printf)

data Mutant = Exact | ModRank | LinearGamma
  deriving (Eq, Show)

data Check = Check String Bool

localAt :: Place -> NonEmpty ScalarLocal -> Maybe Double
localAt place = fmap scalarLogNorm . find ((== place) . scalarPlace) . toList

diagonalView :: Mutant -> Integer -> Int -> Double -> Maybe DiagonalAdelic
diagonalView mutant p m lambda = fmap mutate (diagonalAdelic p m lambda)
  where
    mutate diagonal = case mutant of
      ModRank -> diagonal {diagonalLocalLog = 0, diagonalGap = diagonalGeometricLog diagonal}
      _ -> diagonal

scalarCheck :: Oracles -> Check
scalarCheck oracles = Check "rational scalar local values and product formula match Decimal" $ case scalarRatioLocals 224 9 of
  Nothing -> False
  Just locals ->
    scalarProductSum locals `near` 0
      && scalarProductSum (scaleScalarLocals 2.5 locals) `near` 0
      && checkLocal "scalar_224_9_infinity" Infinity locals
      && checkLocal "scalar_224_9_2" (Finite 2) locals
      && checkLocal "scalar_224_9_3" (Finite 3) locals
      && checkLocal "scalar_224_9_7" (Finite 7) locals
  where
    checkLocal key place locals = case (lookup key oracles, localAt place locals) of
      (Just expected, Just actual) -> near actual expected
      _ -> False

diagonalCheck :: Mutant -> Oracles -> Integer -> Int -> Double -> String -> Check
diagonalCheck mutant oracles p m lambda scaleKey = Check ("diag(1,p^m) local gap and height at " <> key) $ case diagonalView mutant p m lambda of
  Nothing -> False
  Just diagonal ->
    all
      checkField
      [ ("local", diagonalLocalLog diagonal),
        ("gap", diagonalGap diagonal),
        ("height", diagonalHeight diagonal),
        ("bound", diagonalHeightBound diagonal),
        ("infinite", diagonalInfiniteLog diagonal),
        ("infinite_gap", diagonalInfiniteGap diagonal)
      ]
      && diagonalGap diagonal >= 0
      && diagonalGap diagonal <= diagonalHeightBound diagonal + 1e-12
  where
    key = "diag_" <> show p <> "_" <> show m <> "_" <> scaleKey
    checkField (suffix, actual) = maybe False (near actual) (lookup (key <> "_" <> suffix) oracles)

heightCheck :: Oracles -> Check
heightCheck oracles = Check "primitive and direct local heights match Decimal" $ case tensorLocals heightValues of
  Nothing -> False
  Just locals ->
    primitiveEntries heightValues == Just [2, 3, 4]
      && primitiveFrobeniusSquared heightValues == Just 29
      && tensorHeightBits heightValues == tensorHeightBits [2, 3, 4]
      && tensorHeightBits [5 / 6] == Just 0
      && maybe False (near (log 2 * tensorLocalHeight locals)) (lookup "height_6_9_12" oracles)
      && checkLocal "height_6_9_12_infinity" Infinity locals
      && checkLocal "height_6_9_12_3" (Finite 3) locals
      && checkLocal "height_6_9_12_7" (Finite 7) locals
  where
    heightValues = [6 / 7, 9 / 7, 12 / 7]
    checkLocal key place locals = case (lookup key oracles, find ((== place) . tensorPlace) (toList locals)) of
      (Just expected, Just actual) -> near (log 2 * tensorLogNorm actual) expected
      _ -> False

pAdicCheck :: Check
pAdicCheck =
  Check "p-adic cancellation strict ultrametricity and local advantages" $
    pAdicValuation 2 (1 / 8) == Just (-3)
      && pAdicValuation 2 8 == Just 3
      && fmap (near 0 . scalarProductSumBits) (scalarRatioLocals (-45) 28) == Just True
      && pAdicLogNormBits 3 1 == Just 0
      && pAdicLogNormBits 3 80 == Just 0
      && maybe False (< 0) (pAdicLogNormBits 3 81)
      && isNothing (pAdicValuation 4 8)
      && localAdvantageSum (2 :| [3, 5]) == placewiseMinimumSum 1 30
      && isNothing (localAdvantageSum (2 :| [2, 3]))

ballMid b = ((fromRatio (lowerBall b) :: Double) + (fromRatio (upperBall b) :: Double)) / 2

bracketContains :: Double -> Ball Rational -> Bool
bracketContains expected b =
  let lo = (fromRatio (lowerBall b) :: Double) * log 2
      hi = (fromRatio (upperBall b) :: Double) * log 2
   in expected >= lo - 1e-6 && expected <= hi + 1e-6

advantageCheck :: Oracles -> Check
advantageCheck oracles = Check "placewise minimum of one and thirty matches Decimal" $ case localAdvantageSum (2 :| [3, 5]) of
  Just total -> maybe False (`bracketContains` total) (lookup "advantage_2_3_5" oracles)
  Nothing -> False

smithCheck :: Oracles -> Check
smithCheck oracles = Check "Smith-factor local sums and Hadamard bounds match Decimal" $ case (smithComparison (6 :| []) 36 1, smithComparison (1 :| [4]) 17 1) of
  (Just scalar, Just diagonal) ->
    checkResult "smith_6" scalar
      && checkResult "smith_1_4" diagonal
      && lowerBall (matrixLocalSum scalar) <= upperBall (matrixHeightBound scalar)
      && lowerBall (matrixHeightBound scalar) <= upperBall (matrixLocalSum scalar)
      && lowerBall (matrixLocalSum diagonal) <= upperBall (matrixHeightBound diagonal)
  _ -> False
  where
    checkResult key result = case (lookup (key <> "_local") oracles, lookup (key <> "_bound") oracles) of
      (Just local, Just bound) -> bracketContains local (matrixLocalSum result) && bracketContains bound (matrixHeightBound result)
      _ -> False

choiceWitness :: PlacewiseChoice
choiceWitness = PlacewiseChoice 1 (3 / 2) 3 (-3) 30 30 (1 :| [2])

choiceFor :: Mutant -> Maybe (Ball Rational)
choiceFor LinearGamma = Nothing
choiceFor _ = case placewiseChoiceBound choiceWitness of
  Holds (PlacewiseChoiceSettled bound) -> Just (placewisePenaltyBall bound)
  _ -> Nothing

choiceCheck :: Mutant -> Oracles -> Check
choiceCheck mutant oracles = Check "placewise choice uses exponential gamma and validates its hypotheses" $ case (choiceFor mutant, lookup "choice_1_1.5_penalty" oracles) of
  (Just penaltyBall, Just expected) ->
    bracketContains expected penaltyBall
      && isPremiseFailure (placewiseChoiceBound (choiceWitness {choiceErrorLogSum = 0}))
      && isPremiseFailure (placewiseChoiceBound (choiceWitness {choiceHeight0 = 2}))
  _ -> False
  where
    isPremiseFailure (Inconclusive PlacewiseChoicePremiseFailed) = True
    isPremiseFailure _ = False

gapCheck :: Check
gapCheck = Check "diagonal gaps satisfy the global and simultaneous budgets" $ case diagonalAdelic 2 2 1 of
  Nothing -> False
  Just diagonal ->
    diagonalInfiniteGap diagonal >= 0
      && diagonalGap diagonal + diagonalInfiniteGap diagonal <= diagonalHeightBound diagonal + 1e-12
      && diagonalInfiniteLog diagonal - diagonalGeometricLog diagonal + diagonalLocalLog diagonal - diagonalGeometricLog diagonal >= 0
      && gapBudgetHolds 1 5 [WeightedGap 1 2] == Holds (GapBudgetSettled 2)
      && simultaneousGapWeight (1 / 2) (1 / 4) [1, 2] == Just 6

checks :: Mutant -> Oracles -> [Check]
checks mutant oracles =
  [ scalarCheck oracles,
    diagonalCheck mutant oracles 2 1 1 "1",
    diagonalCheck mutant oracles 2 5 1 "1",
    diagonalCheck mutant oracles 3 2 0.5 "0.5",
    diagonalCheck mutant oracles 3 4 2 "2",
    diagonalCheck mutant oracles 5 3 0.25 "0.25",
    Check "the diagonal p-adic gap increases with m" (case (diagonalView mutant 2 1 1, diagonalView mutant 2 5 1) of (Just small, Just large) -> diagonalGap large > diagonalGap small; _ -> False),
    Check "invalid scalar and diagonal inputs are rejected" (isNothing (scalarRatioLocals 0 1) && isNothing (scalarRatioLocals 1 0) && isNothing (diagonalAdelic 4 1 1) && isNothing (diagonalAdelic 2 (-1) 1) && isNothing (diagonalAdelic 2 1 0) && isNothing (diagonalAdelic 2 1 (0 / 0))),
    heightCheck oracles,
    pAdicCheck,
    advantageCheck oracles,
    smithCheck oracles,
    choiceCheck mutant oracles,
    gapCheck
  ]

main :: IO ()
main = do
  args <- getArgs
  mutant <- case args of
    [] -> pure Exact
    ["--mutant", "mod-rank"] -> pure ModRank
    ["--mutant", "linear-gamma"] -> pure LinearGamma
    _ -> hPutStrLn stderr "usage: example-adelic [--mutant mod-rank|linear-gamma]" >> exitFailure
  input <- readFile "input/adelic-oracles.txt"
  case parseOracles input of
    Left message -> hPutStrLn stderr message >> exitFailure
    Right oracles -> do
      let results = checks mutant oracles
      mapM_ (\(Check name ok) -> putStrLn ((if ok then "PASS " else "FAIL ") <> name)) results
      case diagonalView mutant 2 5 1 of
        Just diagonal -> printf "diag(1,2^5): local %.12f gap %.12f height %.12f\n" (diagonalLocalLog diagonal) (diagonalGap diagonal) (diagonalHeight diagonal)
        Nothing -> hPutStrLn stderr "missing diagonal witness" >> exitFailure
      if all (\(Check _ ok) -> ok) results
        then putStrLn "adelic witnesses passed"
        else hPutStrLn stderr "adelic witnesses failed" >> exitFailure
