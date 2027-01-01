{-# LANGUAGE DataKinds #-}
{-# LANGUAGE RebindableSyntax #-}
{-# LANGUAGE TypeApplications #-}

-- | Exact deterministic witnesses for spectral tensor operations.
module Main (main) where

import ATG
import ATG.Reduction qualified as R
import Circuit.Channel (Step (..))
import Circuit.Shared (Pick (..), Schedule (..), sharedBy)
import Circuit.Syntax qualified as CS
import Circuit.Tensor (Bias (..))
import Data.List (sort)
import Data.List.NonEmpty (NonEmpty (..))
import Data.Maybe (fromMaybe, isNothing)
import Data.These (These (..))
import NumHask.Array qualified as A
import NumHask.Array.Fixed qualified as F
import NumHask.Array.Shape qualified as S
import NumHask.Data.Positive (maybePositive)
import NumHask.Free.Carriers (MinPlus (..))
import NumHask.Prelude
import NumHask.Space.Ball (Ball, exactBall, fromEndpoints, lowerBall, memberBall, upperBall, widenBall)
import NumHask.Space.Convex (ConvexHull, convexHull, support)
import NumHask.Space.Point (Point (..))
import Numeric.Natural (Natural)
import System.Exit (exitFailure)
import Prelude qualified as P

data Check = Check String Bool

tensor :: F.Array '[2, 2] Int
tensor = F.array [1, 2, 3, 4]

scaleArray :: F.Array '[2, 2] Int
scaleArray = F.array [2, 0, 0, 2]

swapArray :: F.Array '[2, 2] Int
swapArray = F.array [0, 1, 1, 0]

maps :: LocalMaps '[2, 2] '[2, 2] Int
maps = scaleArray :& swapArray :& NoMaps

expectedRestriction :: F.Array '[2, 2] Int
expectedRestriction = F.array [4, 2, 8, 6]

fusedRestriction :: F.Array '[2, 2] Int
fusedRestriction = F.transpose $ F.prod (F.Dims @'[1]) (F.Dims @'[1]) sum (*) swapArray scaled
  where
    scaled = F.prod (F.Dims @'[1]) (F.Dims @'[0]) sum (*) scaleArray tensor

placedExample :: Placed '[2, 2] Int
placedExample = Placed (F.array [Point 0 0, Point 1 1]) tensor

pairCompression :: Compression '[2, 2] Int
pairCompression = Compression (F.array [3, 0, 0, 5]) (term0 :| [term1])
  where
    embed0 = F.array @'[2, 1] [1, 0]
    embed1 = F.array @'[2, 1] [0, 1]
    term0 = CompressionTerm (Restricted (embed0 :& embed0 :& NoMaps) (F.array @'[1, 1] [3])) 0
    term1 = CompressionTerm (Restricted (embed1 :& embed1 :& NoMaps) (F.array @'[1, 1] [5])) 0

triangle :: Wire
triangle = fromMaybe (error "invalid triangle witness") (wire (Point 0 0 :| [Point 0.5 (sqrt 3 / 2), Point 1 0]) 2)

measurementProfile :: Profile
measurementProfile = fromMaybe (error "invalid measurement profile") (profile (Window 1 3 one :| []))

uniformWeights :: Triple Double
uniformWeights = Triple (1 / 3) (1 / 3) (1 / 3)

wTensor :: F.Array '[2, 2, 2] Int
wTensor = F.array [0, 0, 0, 1, 0, 1, 1, 0]

intervalPolytope :: MomentPolytope Double
intervalPolytope = MomentPolytope (Marginals (Triple [1, 0] [1] [1]) :| [Marginals (Triple [0, 1] [1] [1])]) facets
  where
    facets =
      [ Halfspace (Marginals (Triple [-1, 0] [0] [0])) 0,
        Halfspace (Marginals (Triple [1, 0] [0] [0])) 1
      ]

poly2 :: [(Natural, Int)] -> PolyA 2 Int
poly2 = fromMaybe (error "invalid two-term polynomial witness") . fromTermsA

polyP, polyQ, polyLinear :: PolyA 2 Int
polyP = poly2 [(0, 1), (2, 3)]
polyQ = poly2 [(1, 4), (2, -3)]
polyLinear = poly2 [(0, 1), (1, 1)]

interpolationPoints :: F.Array '[3] Rational
interpolationPoints = F.array [0, 1, -1]

interpolationBasis :: F.Array '[3] (PolyA 3 Rational)
interpolationBasis = fromMaybe (error "invalid interpolation points") (lagrangeBasisA interpolationPoints)

evaluationMap :: F.Array '[2, 3] Rational
evaluationMap = F.array [evaluateA (monomialA degree one) point | degree <- [0, 1], point <- toList interpolationPoints]

interpolationMap :: F.Array '[3, 3] Rational
interpolationMap = F.array [coefficientA basisPolynomial degree | degree <- [0, 1, 2], basisPolynomial <- toList interpolationBasis]

interpolationAddition :: F.Array '[2, 2, 3] Rational
interpolationAddition = restrict (evaluationMap :& evaluationMap :& interpolationMap :& NoMaps) sharedLabel

additionTensor :: F.Array '[2, 2, 3] Rational
additionTensor = F.array [1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1]

impostor :: TwoError '[4, 4]
impostor = fromMaybe (error "invalid two-error impostor") (rankOneImpostor @4 3)

expectedImpostor :: F.Array '[4, 4] Rational
expectedImpostor = F.expand (*) (F.array @'[4] [1, 8, 64, 512]) (F.array @'[4] [1, 1 / 8, 1 / 64, 1 / 512])

modTwoTarget, modTwoApproximation :: F.Array '[3, 3] Rational
modTwoTarget = F.ident
modTwoApproximation = F.array [1, 2, 0, 0, 1, 2, 0, 0, 1]

near :: Double -> Double -> Bool
near x y = abs (x - y) < 1e-10

largeDimension :: Integer
largeDimension = 1099511627776

sliceWitness :: Maybe SliceRankBound
sliceWitness = sliceRankBound largeDimension (1 / 18)

conjugateWitness :: Maybe (TwoError '[1])
conjugateWitness = conjugateTransfer 1 3 0.5 (F.array [1]) (F.array [4]) (F.array [15 / 2]) (F.array [1 / 4]) (F.array [1 / 4])

encodedWitness :: Maybe (EncodedDiagonal 2)
encodedWitness = encodedDiagonal

heightExample :: [Rational]
heightExample = [6 / 7, 9 / 7, 12 / 7]

choiceWitness :: PlacewiseChoice
choiceWitness = PlacewiseChoice 1 (3 / 2) 3 (-3) 30 30 (1 :| [2])

stationB, stationC :: F.Array '[2, 2] Int
stationB = F.array [1, 1, 0, 1]
stationC = F.array [1, 0, 1, 1]

applicationChoice :: PositionChoice
applicationChoice = fromMaybe (error "invalid position choice") (positionChoice 100)

applicationAbc :: AbcTriple
applicationAbc = fromMaybe (error "invalid application abc triple") (abcTriple 3 125 128)

maskedValueTerms :: [((Integer, Integer, Integer), [Integer])]
maskedValueTerms = appendOutput (\(u, v, _) -> u + 2 * v) (valueTensor inputs [\(u, _, _) -> u, \(_, v, b) -> if v == b then 0 else 1])
  where
    inputs = [(u, v, b) | u <- [0, 1], v <- [0, 1], b <- [0, 1]]

lineOrbitMultiple :: Bivariate
lineOrbitMultiple = fromMaybe (error "invalid line-orbit multiple") (bivariate [((1, 1), 1), ((2, 0), -2), ((0, 1), 1), ((1, 0), -2)])

lineOrbitNonMultiple :: Bivariate
lineOrbitNonMultiple = fromMaybe (error "invalid line-orbit witness") (bivariate [((1, 0), 1), ((0, 0), 1)])

cutLatticeFamily :: [Cut]
cutLatticeFamily = [cut [0, 1], cut [1, 2], cut [0, 2, 3], cut [3]]

appendCut :: Cut -> Cut -> Cut
appendCut (Cut a) (Cut b) = Cut (a <> b)

cutLatticeLaws :: Bool
cutLatticeLaws =
  and
    [ sumCut a (sumCut b c) == sumCut (sumCut a b) c
    | a <- family,
      b <- family,
      c <- family
    ]
    && and [sumCut a b == sumCut b a && meetCut a b == meetCut b a | a <- family, b <- family]
    && and [sumCut a a == a && meetCut a a == a | a <- family]
    && and [sumCut a (meetCut a b) == a && meetCut a (sumCut a b) == a | a <- family, b <- family]
    && and [cutLeq (meetCut a b) a && cutLeq a (sumCut a b) | a <- family, b <- family]
  where
    family = cutLatticeFamily

invarianceTensor :: F.Array '[2, 2, 2] Rational
invarianceTensor = F.array [0, 0, 0, 0, 0, 1, 1, 0]

invarianceMaps :: LocalMaps '[2, 2, 2] '[2, 2, 2] Rational
invarianceMaps = m0 :& m1 :& m2 :& NoMaps
  where
    m0 = F.array @'[2, 2] [1, 1, 0, 1]
    m1 = F.array @'[2, 2] [1, 0, 1, 1]
    m2 = F.array @'[2, 2] [2, 1, 0, 1]

invarianceCuts :: [Cut]
invarianceCuts = map cut [[0], [1], [2], [0, 1], [0, 2], [1, 2]]

intInvarianceTensor :: F.Array '[2, 2, 2] Integer
intInvarianceTensor = F.array [0, 0, 0, 0, 0, 1, 1, 0]

intInvarianceMaps :: LocalMaps '[2, 2, 2] '[2, 2, 2] Integer
intInvarianceMaps = m0 :& m1 :& m2 :& NoMaps
  where
    m0 = F.array @'[2, 2] [1, 1, 0, 1]
    m1 = F.array @'[2, 2] [1, 0, 1, 1]
    m2 = F.array @'[2, 2] [1, 1, 0, 1]

priceLawFamily :: [Price]
priceLawFamily = [Price 0, Price 1, Price (-(3 / 2)), Price (7 / 3), Price 5]

priceLawsHold :: Bool
priceLawsHold =
  and [priceTensor (Price 0) a == a && priceTensor a (Price 0) == a | a <- family]
    && and [priceTensor a (priceTensor b c) == priceTensor (priceTensor a b) c | a <- family, b <- family, c <- family]
    && and [priceJoin a a == a | a <- family]
    && and [priceJoin a b == priceJoin b a | a <- family, b <- family]
    && and [priceJoin a (priceJoin b c) == priceJoin (priceJoin a b) c | a <- family, b <- family, c <- family]
    && and [priceTensor a (priceJoin b c) == priceJoin (priceTensor a b) (priceTensor a c) | a <- family, b <- family, c <- family]
  where
    family = priceLawFamily

doubleAbsPoint :: Spectral Double Double
doubleAbsPoint =
  Spectral
    { spectralName = "double-abs",
      spectralValue = abs,
      spectralTensor = (*),
      spectralSum = (+),
      spectralUnit = 1,
      spectralZero = 0,
      spectralOps = semiringLawOps,
      spectralLaws =
        [ Multiplicative (0.5, -0.25),
          Subadditive (-0.5, 0.25),
          RestrictionMonotone (4, 2),
          UnitNormalised,
          ZeroNormalised
        ]
    }

logMinPlusPoint :: Spectral Double (MinPlus Double)
logMinPlusPoint =
  Spectral
    { spectralName = "log-min-plus-quantale",
      spectralValue = \x -> MinPlus (logBase 2 x),
      spectralTensor = (*),
      spectralSum = (+),
      spectralUnit = 1,
      spectralZero = 0,
      spectralOps =
        LawOps
          { lawTensor = (*),
            lawSum = \(MinPlus a) (MinPlus b) -> MinPlus (logBase 2 (2 ** a + 2 ** b)),
            lawUnit = one,
            lawZero = Nothing,
            lawZeroCrossing = ExactBottomOutsideFinite,
            lawLeq = \(MinPlus a) (MinPlus b) -> a <= b + 1e-9,
            lawEq = \(MinPlus a) (MinPlus b) -> abs (a - b) < 1e-9
          },
      spectralLaws =
        [ Multiplicative (2, 3),
          Multiplicative (4, 5),
          Subadditive (2, 3),
          UnitNormalised
        ]
    }

decideSupplyTensor, decideTargetTensor :: F.Array '[2, 2, 2] Rational
decideSupplyTensor = F.array [1, 0, 0, 1, 2, 0, 0, 2]
decideTargetTensor = sharedLabel

decideResults :: [Verdict (CutClaim Rational)]
decideResults =
  decide
    someSplitRows
    witnessVerifies
    [cut [0], cut [3]]
    [matrixRankPoint]
    (Claim "rank-one supply cannot restrict to diagonal" (SomeTensor decideSupplyTensor) (SomeTensor decideTargetTensor) [])

identityRational, unitRational :: RationalMatrix
identityRational = A.array [2, 2] [1, 0, 0, 1]
unitRational = A.array [1, 1] [1]

restrictionLeft, restrictionRight :: RationalMatrix
restrictionLeft = A.array [1, 2] [1, 0]
restrictionRight = A.array [2, 1] [1, 0]

scalarDecideResults :: [Verdict (CutClaim Rational)]
scalarDecideResults =
  decide
    (\_ value -> Just value)
    (\_ _ _ -> False)
    [cut [0]]
    [archimedeanAbsolutePoint]
    (Claim "non-matrix spectral point" (1 :: Rational) 4 [])

supportPolytopeCheck :: MomentPolytope Double
supportPolytopeCheck =
  MomentPolytope
    ( Marginals (Triple [1 / 4, 3 / 4] [1] [1])
        :| [ Marginals (Triple [3 / 4, 1 / 4] [1] [1]),
             Marginals (Triple [1 / 2, 1 / 2] [1] [1])
           ]
    )
    []

supportHull :: ConvexHull Double
supportHull = convexHull (Point (1 / 4) 0 :| [Point (3 / 4) 0, Point (1 / 2) 0])

observedValues :: Verdict (CutObservation q) -> Maybe (q, q)
observedValues (Holds (ObservedPrices _ a b)) = Just (a, b)
observedValues (Refuted (ObservedPrices _ a b)) = Just (a, b)
observedValues _ = Nothing

isUnobservedCut :: Verdict (CutObservation q) -> Bool
isUnobservedCut (Inconclusive (UnobservedCut _)) = True
isUnobservedCut _ = False

zeroLedgerOut :: CertStep ch1 ch2 a b -> CertStep ch1 ch2 a b
zeroLedgerOut (CertStep (Step f)) = CertStep (Step (\input -> let ((_, s'), o) = f input in ((Price 0, s'), o)))

scanTestStep :: CertStep Int Int Int Int
scanTestStep = mkCertStep (\s i -> (s + i, Price (fromIntegral i), s + i))

certStepF, certStepG, certStepH :: CertStep Int Int Int Int
certStepF = mkCertStep (\s i -> (s + i, Price (fromIntegral (s + 1)), i + 10))
certStepG = mkCertStep (\s i -> (s * i, Price (fromIntegral (2 * s)), i * 2))
certStepH = mkCertStep (\s i -> (s - 2 * i, Price (fromIntegral (s + 3)), i - 1))

accreteAssociative :: Bool
accreteAssociative =
  and
    [ runCertStep (accrete (accrete certStepF certStepG) certStepH) c s i
        == runCertStep (accrete certStepF (accrete certStepG certStepH)) c s i
    | (c, s, i) <- [(Price 0, 2, 3), (Price (1 / 4), -1, 4), (Price 5, 3, -2)]
    ]

sharedCertL, sharedCertR :: CertStep Int Int Int String
sharedCertL = mkCertStep (\s a -> (s + a, Price (fromIntegral s), "f"))
sharedCertR = mkCertStep (\s c -> (s * c, Price (2 * fromIntegral s), "g"))

plainSharedL, plainSharedR :: (Int, Int) -> (Int, String)
plainSharedL (s, a) = (s + a, "f")
plainSharedR (s, c) = (s * c, "g")

scheduleLeftFirst, scheduleRightFirst :: Schedule Int
scheduleLeftFirst = Schedule (\s -> (s, Both LeftFirst))
scheduleRightFirst = Schedule (\s -> (s, Both RightFirst))

sharedRunLeft, sharedRunRight :: (Price, Int, These String String)
sharedRunLeft = runCertStep (sharedCert scheduleLeftFirst sharedCertL sharedCertR) (Price 0) 1 (2, 3)
sharedRunRight = runCertStep (sharedCert scheduleRightFirst sharedCertL sharedCertR) (Price 0) 1 (2, 3)

ledgerBitsRun :: CertStep Int Int (Int, Int) (These String String) -> Rational
ledgerBitsRun step = case runCertStep step (Price 0) 1 (2, 3) of
  (c, _, _) -> priceBits c

nonCommLeftBits, nonCommRightBits, nonCommGap, familyLedgerSpread :: Rational
nonCommLeftBits = ledgerBitsRun (sharedCert scheduleLeftFirst sharedCertL sharedCertR)
nonCommRightBits = ledgerBitsRun (sharedCert scheduleRightFirst sharedCertL sharedCertR)
nonCommGap = abs (nonCommLeftBits - nonCommRightBits)
familyLedgerSpread = maximum bits - minimum bits
  where
    bits = [ledgerBitsRun (sharedCert sched sharedCertL sharedCertR) | sched <- [scheduleLeftFirst, scheduleRightFirst, Schedule (\s -> (s, PickL)), Schedule (\s -> (s, PickR))]]

swapAxes01 :: F.Array '[2, 2, 2] Rational -> F.Array '[2, 2, 2] Rational
swapAxes01 arr = F.tabulate entry
  where
    entry indices = case S.fromFins indices of
      [i, j, k] -> F.index arr (S.UnsafeFins [j, i, k])
      _ -> error "swapAxes01: expected three indices"

basisChangeCertStep, swapCertStep :: CertStep () () (F.Array '[2, 2, 2] Rational) (F.Array '[2, 2, 2] Rational)
basisChangeCertStep = mkCertStep (\() x -> ((), Price 0, restrict invarianceMaps x))
swapCertStep = mkCertStep (\() x -> ((), Price 0, swapAxes01 x))

projectSiteZero :: LocalMaps '[2, 2, 2] '[2, 2, 2] Rational
projectSiteZero = F.array @'[2, 2] [1, 0, 0, 0] :& F.ident @[2, 2] :& F.ident @[2, 2] :& NoMaps

projectCertStep :: CertStep () () (F.Array '[2, 2, 2] Rational) (F.Array '[2, 2, 2] Rational)
projectCertStep = mkCertStep (\() x -> ((), Price 0, restrict projectSiteZero x))

-- ---------------------------------------------------------------------------
-- oracle-gaps section (curlew, TASK deep post 116) — labelled witnesses for
-- S2/S2b/S3/S4/W3/W4/N2/N5/N6/W7. Distinct names keep this block easy to
-- merge alongside other atg-axioma row groups; all arithmetic is exact
-- Integer/Rational with no external processes.

oracleGapsFullTwo, oracleGapsThree, oracleGapsNonSquare :: RationalMatrix
oracleGapsFullTwo = A.array [2, 2] [1, 0, 0, 2]
oracleGapsThree = A.array [3, 3] [1, 0, 0, 0, 1, 0, 0, 0, 1]
oracleGapsNonSquare = A.array [1, 2] [2, 1]

oracleGapsDiagonal :: Int -> RationalMatrix
oracleGapsDiagonal r = A.array [r, r] [if row == col then one else zero | row <- [0 .. r - 1], col <- [0 .. r - 1]]

oracleGapsExpand :: [(Rational, Int)] -> [Rational]
oracleGapsExpand = concatMap (\(value, multiplicity) -> P.replicate multiplicity value)

oracleGapsRootVals :: Integer -> [Integer] -> [Rational]
oracleGapsRootVals p coefficients = maybe [] oracleGapsExpand (rootValuations p coefficients)

oracleGapsProductSlopes :: Integer -> [Integer] -> [Integer] -> Bool
oracleGapsProductSlopes p f g = sort (oracleGapsRootVals p (multiplyPolynomials f g)) == sort (oracleGapsRootVals p f <> oracleGapsRootVals p g)

oracleGapsConvolve :: [Rational] -> [Rational] -> Int -> [Rational]
oracleGapsConvolve xs ys n = [sum [xs P.!! i * ys P.!! (k - i) | i <- [0 .. P.min k (P.length xs P.- 1)], k - i <= P.length ys P.- 1] | k <- [0 .. n P.- 1]]

oracleGapsSeriesIdentity :: Curve -> Bool
oracleGapsSeriesIdentity c = zetaSeries c 8 == oracleGapsConvolve numeratorCoefficients denomInverse 8
  where
    numeratorCoefficients = fmap fromIntegral (characteristicPolynomial c) :: [Rational]
    denomInverse = inverseSeries (fmap fromIntegral (zetaDenominator c)) 8

oracleGapsProductSeries :: Curve -> [Rational]
oracleGapsProductSeries c = oracleGapsConvolve (zetaSeries c 8) (fmap fromIntegral (zetaDenominator c)) 8

oracleGapsWrongDenominator :: Curve -> [Rational]
oracleGapsWrongDenominator c = oracleGapsConvolve (fmap fromIntegral (characteristicPolynomial c)) (inverseSeries [1, negate (fromIntegral q), 1] 8) 8
  where
    q = curvePrime c

oracleGapsNonResidue :: Integer -> Integer
oracleGapsNonResidue q = case [d | d <- [1 .. q - 1], P.all (\u -> (u * u) `P.mod` q /= d) [0 .. q - 1]] of
  d : _ -> d
  [] -> zero

-- Brute-force affine point count over F_{q^2} (plus the point at infinity)
oracleGapsFq2Count :: Integer -> Integer -> Integer -> Integer
oracleGapsFq2Count q a b = one + fromIntegral (P.length [() | x <- elems, y <- elems, mulP y y == rhs x])
  where
    d0 = oracleGapsNonResidue q
    elems = [(u0, u1) | u0 <- [0 .. q - 1], u1 <- [0 .. q - 1]]
    addP (u0, u1) (v0, v1) = ((u0 + v0) `P.mod` q, (u1 + v1) `P.mod` q)
    mulP (u0, u1) (v0, v1) = ((u0 * v0 + u1 * v1 * d0) `P.mod` q, (u0 * v1 + u1 * v0) `P.mod` q)
    emb x = (x `P.mod` q, zero)
    cube x = mulP (mulP x x) x
    rhs x = addP (addP (cube x) (mulP (emb a) x)) (emb b)

oracleGapsExtensionCurves :: [Curve]
oracleGapsExtensionCurves = [Curve 5 1 0, Curve 5 0 1, Curve 7 0 1, Curve 7 1 0]

oracleGapsExtensionCheck :: Bool
oracleGapsExtensionCheck = P.all ok oracleGapsExtensionCurves
  where
    ok c@(Curve q a b) =
      extensionCount c 1 == Just (countPoints c)
        && extensionCount c 2 == Just (oracleGapsFq2Count q a b)
        && extensionCounts c 2 == [countPoints c, oracleGapsFq2Count q a b]

oracleGapsAdditiveStrict :: Bool
oracleGapsAdditiveStrict =
  lawsHold matrixRankPoint
    && isHolds (checkLaw matrixRankPoint (Additive (oracleGapsFullTwo, oracleGapsThree)))
    && isHolds (checkLaw matrixRankPoint (Additive (oracleGapsFullTwo, oracleGapsNonSquare)))
    && isRefuted (checkLaw archimedeanAbsolutePoint (Additive (1, -1)))
    && maybe False (isRefuted . (\p -> checkLaw p (Additive (1, 1)))) (pAdicAbsolutePoint 3)
    && maybe False (isHolds . (\p -> checkLaw p (Subadditive (1, 1)))) (pAdicAbsolutePoint 3)

oracleGapsZeroSplit :: Bool
oracleGapsZeroSplit =
  lawsHold matrixRankPoint
    && lawsHold doubleAbsPoint
    && lawsHold logMinPlusPoint
    && isHolds (checkLaw doubleAbsPoint UnitNormalised)
    && isHolds (checkLaw doubleAbsPoint ZeroNormalised)
    && isHolds (checkLaw logMinPlusPoint UnitNormalised)
    && zeroCrossing (spectralOps logMinPlusPoint) == ExactBottomOutsideFinite
    && case checkLaw logMinPlusPoint ZeroNormalised of
      Inconclusive c -> lawReason c == Just OutsideFiniteBasis
      _ -> False
    && zeroCrossing (spectralOps undefinedZeroPoint) == UndefinedZeroCoordinate
    && case checkLaw undefinedZeroPoint ZeroNormalised of
      Inconclusive c -> lawReason c == Just UndefinedCoordinate
      _ -> False
  where
    undefinedZeroPoint = logMinPlusPoint {spectralOps = (spectralOps logMinPlusPoint) {lawZeroCrossing = UndefinedZeroCoordinate}}

oracleGapsRankIdentities :: Bool
oracleGapsRankIdentities =
  and
    [ spectralValue matrixRankPoint (oracleGapsDiagonal r) == fromIntegral r
    | r <- [1, 2, 3 :: Int]
    ]
    && cutMatrixRank (cut [0]) (sharedLabel @'[1] :: F.Array '[1] Rational) == Just 1
    && cutMatrixRank (cut [0]) (sharedLabel @'[2, 2, 2] :: F.Array '[2, 2, 2] Rational) == Just 2
    && cutMatrixRank (cut [0]) (sharedLabel @'[3, 3, 3] :: F.Array '[3, 3, 3] Rational) == Just 3
    && cutMatrixRank (cut [0]) (tensorProduct oracleGapsTensorA oracleGapsTensorB) == Just (2 * 2)
    && cutMatrixRank (cut [0]) (directSum (sharedLabel @'[2, 2, 2] :: F.Array '[2, 2, 2] Rational) (sharedLabel @'[3, 3, 3] :: F.Array '[3, 3, 3] Rational)) == Just (2 + 3)
  where
    oracleGapsTensorA = F.array @'[2, 2, 2] [2, 0, 0, 0, 0, 3, 0, 0] :: F.Array '[2, 2, 2] Rational
    oracleGapsTensorB = sharedLabel @'[2, 2, 2] :: F.Array '[2, 2, 2] Rational

oracleGapsWeilZeta :: Bool
oracleGapsWeilZeta =
  zetaDenominator (Curve 5 1 0) == [1, -6, 5]
    && zetaDenominator (Curve 7 0 1) == [1, -8, 7]
    && zetaSeries (Curve 5 1 0) 4 == [1, 4, 24, 124]
    && zetaSeries (Curve 5 1 0) 0 == []
    && oracleGapsSeriesIdentity (Curve 5 1 0)
    && oracleGapsSeriesIdentity (Curve 5 0 1)
    && oracleGapsProductSeries (Curve 5 1 0) == [1, -2, 5, 0, 0, 0, 0, 0]
    && zetaFunctional (Curve 5 1 0)
    && zetaFunctional (Curve 5 0 1)
    && zetaFunctional (Curve 7 0 1)
    && oracleGapsWrongDenominator (Curve 5 1 0) P./= zetaSeries (Curve 5 1 0) 8
    && oracleGapsWrongDenominator (Curve 5 0 1) P./= zetaSeries (Curve 5 0 1) 8

oracleGapsRootValuations :: Bool
oracleGapsRootValuations =
  rootValuations 5 [1, -6, 5] == Just [(0, 1), (1, 1)]
    && rootValuations 5 [1, -10, 25] == Just [(1, 2)]
    && rootValuations 5 [1, 0, 5] == Just [(1 / 2, 2)]
    && rootValuations 4 [1, -2, 4] == Nothing
    && rootValuations 5 [0, 0] == Nothing
    && rootValuations 5 [5] == Just []
    && multiplyPolynomials [1, -6, 5] [1, -2] == [1, -8, 17, -10]
    && multiplyPolynomials [1, 0, 5] [1, 0, 5] == [1, 0, 10, 0, 25]

oracleGapsProductSlopeOracle :: Bool
oracleGapsProductSlopeOracle =
  oracleGapsProductSlopes 5 [1, -6, 5] [1, -2]
    && oracleGapsProductSlopes 5 [1, 0, 5] [1, 0, 5]
    && oracleGapsProductSlopes 5 [1, -10, 25] [1, -6, 5]
    && oracleGapsRootVals 5 (multiplyPolynomials [1, 0, 5] [1, 0, 5]) == [1 / 2, 1 / 2, 1 / 2, 1 / 2]

oracleGapsSupersingular :: Bool
oracleGapsSupersingular =
  isSupersingularCurve (Curve 5 0 1) == Just True
    && isSupersingularCurve (Curve 7 1 0) == Just True
    && isSupersingularCurve (Curve 5 1 0) == Just False
    && isSupersingularCurve (Curve 7 0 1) == Just False
    && isSupersingularCurve (Curve 3 1 0) == Nothing
    && isSupersingularCurve (Curve 4 1 0) == Nothing
    && isSupersingularTrace 3 0 == Nothing
    && rootValuations 5 [1, -traceOfFrobenius (Curve 5 0 1), 5] == Just [(1 / 2, 2)]
    && rootValuations 7 [1, -traceOfFrobenius (Curve 7 1 0), 7] == Just [(1 / 2, 2)]
    && rootValuations 5 [1, -traceOfFrobenius (Curve 5 1 0), 5] == Just [(0, 1), (1, 1)]

oracleGapsWeilBoundary :: Bool
oracleGapsWeilBoundary =
  isInconclusive (certifyGenusOne 5 [1, -2])
    && isInconclusive (certifyGenusOne 5 [1, 0, 0, 1])
    && isInconclusive (certifyGenusOne 4 [1, -2, 4])
    && isRefuted (certifyGenusOne 5 [1, -5, 5])
    && isRefuted (certifyGenusOne 5 [2, -2, 5])
    && isHolds (certifyGenusOne 5 [1, -2, 5])
    && isInconclusive (certifyGenusOne 4 [1, 0, 0, 1])

oracleGapChecks :: [Check]
oracleGapChecks =
  [ Check "oracle-gaps: Additive strict equality witnesses on matrixRankPoint and Refuted on scalar absolute points" oracleGapsAdditiveStrict,
    Check "oracle-gaps: UnitNormalised and ZeroNormalised split; logMinPlus ZeroNormalised is Inconclusive OutsideFiniteBasis and UndefinedCoordinate stays distinct" oracleGapsZeroSplit,
    Check "oracle-gaps: rank product and sum identities on aligned cuts; diagonal unit rank r = 1,2,3" oracleGapsRankIdentities,
    Check "oracle-gaps: Weil zeta denominator, series identity, functional equation and wrong-denominator mutant" oracleGapsWeilZeta,
    Check "oracle-gaps: Newton root valuations with multiplicity, sign convention and polynomial-product oracle" oracleGapsRootValuations,
    Check "oracle-gaps: N6 product slope-multiset oracle on separated and repeated factors" oracleGapsProductSlopeOracle,
    Check "oracle-gaps: N5 supersingular predicate p >= 5 with cross-module slope and trace witnesses" oracleGapsSupersingular,
    Check "oracle-gaps: W7 degree != 2 Inconclusive vs wrong-trace degree 2 Refuted" oracleGapsWeilBoundary,
    Check "oracle-gaps: W4 extension counts recurrence cross-checked against brute-force F_{q^2} count" oracleGapsExtensionCheck
  ]

-- Reduction bridge witnesses

data ValuationClaim
  = ValuationAtLeastMinimum Integer [Rational]
  | ValuationEqualsMinimum Integer [Rational]
  | ValuationAtLeastValue Integer [Rational] Int
  deriving (Eq, Show)

data ValuationReport = ValuationReport
  { valuationClaimReport :: ValuationClaim,
    valuationSumValuation :: Maybe Int,
    valuationMinimumValuation :: Maybe Int,
    valuationMinimumCount :: Int,
    valuationReason :: Maybe ReductionReason
  }
  deriving (Eq, Show)

valuationTerms :: ValuationClaim -> (Integer, [Rational])
valuationTerms claim = case claim of
  ValuationAtLeastMinimum p xs -> (p, xs)
  ValuationEqualsMinimum p xs -> (p, xs)
  ValuationAtLeastValue p xs _ -> (p, xs)

valuationList :: Integer -> [Rational] -> Maybe [Int]
valuationList p xs = case xs of
  [] -> Just []
  x : rest -> case pAdicValuation p x of
    Nothing -> Nothing
    Just value -> fmap (value :) (valuationList p rest)

valuationReduce :: ValuationClaim -> ValuationReport
valuationReduce claim =
  ValuationReport
    { valuationClaimReport = claim,
      valuationSumValuation = sumValuation,
      valuationMinimumValuation = minimumValuation,
      valuationMinimumCount = minCount,
      valuationReason = reason
    }
  where
    (p, xs) = valuationTerms claim
    primeOk = case primeExponents p of
      [(factor, 1)] -> factor == p
      _ -> False
    total = sum xs
    sumValuation = if total == 0 then Nothing else pAdicValuation p total
    values = fromMaybe [] (valuationList p xs)
    minimumValuation = case values of
      [] -> Nothing
      _ -> Just (minimum values)
    minCount = case minimumValuation of
      Nothing -> 0
      Just low -> length [value | value <- values, value == low]
    reason
      | not primeOk = Just PremiseUnavailable
      | null xs = Just PremiseUnavailable
      | 0 `elem` xs = Just PremiseUnavailable
      | total == 0 = Just PremiseUnavailable
      | otherwise = Nothing

valuationCheck :: ValuationReport -> CheckResult 'Exact ValuationReport
valuationCheck report
  | Just _ <- valuationReason report = ExactCheck (Inconclusive report)
  | otherwise =
      ExactCheck $ case valuationClaimReport report of
        ValuationAtLeastMinimum _ _ -> boundVerdict
        ValuationEqualsMinimum _ _ -> equalityVerdict
        ValuationAtLeastValue _ _ lower -> lowerVerdict lower
  where
    unavailable = Inconclusive (report {valuationReason = Just PremiseUnavailable})
    boundVerdict = case (valuationSumValuation report, valuationMinimumValuation report) of
      (Just sumValue, Just minimumValue) -> if sumValue >= minimumValue then Holds report else Refuted report
      _ -> unavailable
    equalityVerdict = case (valuationSumValuation report, valuationMinimumValuation report, valuationMinimumCount report) of
      (Just sumValue, Just minimumValue, 1) -> if sumValue == minimumValue then Holds report else Refuted report
      (Just _, Just _, _) -> Inconclusive (report {valuationReason = Just PremiseUnavailable})
      _ -> unavailable
    lowerVerdict lower = case valuationSumValuation report of
      Just sumValue -> if sumValue >= lower then Holds report else Refuted report
      Nothing -> unavailable

valuationSumReduction :: Reduction 'Exact ValuationClaim ValuationReport ValuationReport
valuationSumReduction =
  Reduction
    { reductionName = "p-adic valuation-sum bounds",
      reduce = valuationReduce,
      check = valuationCheck,
      liftHolds = Just . valuationClaimReport,
      liftRefuted = Just . valuationClaimReport
    }

data CutRankClaim = CutRankClaim
  { cutRankClaimCut :: Cut,
    cutRankClaimTensor :: F.Array '[2, 2, 2] Rational,
    cutRankClaimLower :: Int
  }
  deriving (Eq)

data CutRankTarget = CutRankTarget
  { cutRankTargetClaim :: CutRankClaim,
    cutRankTargetMatrix :: Maybe (A.Array Rational)
  }

data CutRankReport = CutRankReport
  { cutRankReportClaim :: CutRankClaim,
    cutRankReportRank :: Maybe Int,
    cutRankReportReason :: Maybe ReductionReason
  }
  deriving (Eq)

cutRankReduce :: CutRankClaim -> CutRankTarget
cutRankReduce claim =
  CutRankTarget claim (splitCutRows (cutRankClaimCut claim) (cutRankClaimTensor claim))

cutRankCheck :: CutRankTarget -> CheckResult 'Exact CutRankReport
cutRankCheck target = ExactCheck outcome
  where
    claim = cutRankTargetClaim target
    required = cutRankClaimLower claim
    report rank reason = CutRankReport claim rank reason
    outcome = case cutRankTargetMatrix target of
      Nothing -> Inconclusive (report Nothing (Just PremiseUnavailable))
      Just matrix -> case rationalRank matrix of
        Nothing -> Inconclusive (report Nothing (Just PremiseUnavailable))
        Just rank ->
          if rank >= required
            then Holds (report (Just rank) Nothing)
            else Refuted (report (Just rank) Nothing)

cutRankReduction :: Reduction 'Exact CutRankClaim CutRankTarget CutRankReport
cutRankReduction =
  Reduction
    { reductionName = "cut flattening exact rational rank",
      reduce = cutRankReduce,
      check = cutRankCheck,
      liftHolds = Just . cutRankReportClaim,
      liftRefuted = const Nothing
    }

evalPolyMod :: Integer -> [Integer] -> Integer -> Integer
evalPolyMod modulus coefficients x = step 0 (P.reverse coefficients)
  where
    step acc [] = acc `P.mod` modulus
    step acc (c : rest) = step ((acc * x + c) `P.mod` modulus) rest

data PolynomialSample = PolynomialSample
  { samplePrime :: Integer,
    samplePoints :: [Integer],
    sampleAgrees :: Bool
  }
  deriving (Eq, Show)

polynomialProbe :: Integer -> [Integer] -> [Integer] -> [Integer] -> Probe PolynomialSample
polynomialProbe modulus left right points =
  if agrees
    then probeHolds payload
    else probeRefuted payload
  where
    agrees = all (\x -> evalPolyMod modulus left x == evalPolyMod modulus right x) points
    payload = PolynomialSample modulus points agrees

reductionPolynomialDifference, reductionZeroDifference :: [Integer]
reductionPolynomialDifference = [0, 4, 1, 4, 1]
reductionZeroDifference = [0]

reductionCollidingProbe :: Probe PolynomialSample
reductionCollidingProbe = polynomialProbe 5 reductionPolynomialDifference reductionZeroDifference [0]

reductionExhaustiveResult, reductionTruncatedResult, reductionDuplicateResult :: CheckResult 'Exact [PolynomialSample]
reductionExhaustiveResult = exhaustiveCheck [0 .. 4] (\x -> polynomialProbe 5 reductionPolynomialDifference reductionZeroDifference [x])
reductionTruncatedResult = exhaustiveCheck [0 .. 3] (\x -> polynomialProbe 5 reductionPolynomialDifference reductionZeroDifference [x])
reductionDuplicateResult = exhaustiveCheck [0, 1, 2, 3, 3] (\x -> polynomialProbe 5 reductionPolynomialDifference reductionZeroDifference [x])

data BallExceedsClaim = BallExceedsClaim
  { exceedsLeft :: Ball Rational,
    exceedsRight :: Ball Rational
  }
  deriving (Eq, Show)

ballExceedsReduction :: Reduction 'Bounded BallExceedsClaim BallExceedsClaim BallPair
ballExceedsReduction =
  Reduction
    { reductionName = "bounded enclosure exceeds",
      reduce = id,
      check = \claim -> BoundedCheck (checkExceeds (exceedsLeft claim) (exceedsRight claim)),
      liftHolds = \pair -> Just (BallExceedsClaim (ballLeft pair) (ballRight pair)),
      liftRefuted = \pair -> Just (BallExceedsClaim (ballLeft pair) (ballRight pair))
    }

reductionBudgetBall, reductionBudgetRightBall, reductionThresholdBall, reductionCombinedBall :: Ball Rational
reductionBudgetBall = fromEndpoints (11 / 10) (9 / 10)
reductionBudgetRightBall = fromEndpoints (9 / 10) (11 / 10)
reductionThresholdBall = exactBall (11 / 10)
reductionCombinedBall = reductionBudgetBall + reductionBudgetRightBall

reductionWidenedBall, reductionWidenedFlip :: Maybe (Ball Rational)
reductionWidenedBall = fmap (\r -> widenBall r reductionBudgetBall) (maybePositive (1 / 10 :: Rational))
reductionWidenedFlip = fmap (\r -> widenBall r reductionCombinedBall) (maybePositive (1 :: Rational))

reductionNegativeBudgetRejected :: Bool
reductionNegativeBudgetRejected = case maybePositive (-(1 / 10) :: Rational) of
  Nothing -> True
  Just _ -> False

checks :: [Check]
checks =
  [ Check "independent local restriction agrees with fused NumHask.Array evaluation" (restrict maps tensor == expectedRestriction && fusedRestriction == expectedRestriction),
    Check "identity local maps preserve the tensor" (restrict (F.ident :& F.ident :& NoMaps) tensor == tensor),
    Check "placed restriction retains sites and restricts the tensor" (case restrictPlaced maps placedExample of Placed sites a -> sites == placedSites placedExample && a == expectedRestriction),
    Check "direct sum creates separate local blocks" (directSum (F.ident @[2, 2]) (F.array @[1, 1] [7] :: F.Array '[1, 1] Int) == F.array [1, 0, 0, 0, 1, 0, 0, 0, 7]),
    Check "shared labels multiply dimensions and tensor powers group copies locally" (let binary = sharedLabel @'[2, 2, 2] :: F.Array '[2, 2, 2] Int; ternary = sharedLabel @'[3, 3, 3] :: F.Array '[3, 3, 3] Int in tensorProduct binary ternary == sharedLabel @'[6, 6, 6] && tensorPower @2 binary == sharedLabel @'[4, 4, 4] && tensorPower @0 binary == F.array @[1, 1, 1] [1]),
    Check "diagonal flattening has exact rank two and valid Frobenius norms" (let diagonalTensor = sharedLabel @'[2, 2, 2] :: F.Array '[2, 2, 2] Integer; left = F.ident @[2, 2]; right = F.array @[2, 4] [1, 0, 0, 0, 0, 0, 0, 1] in isHolds (certifyCutRank [0] diagonalTensor left right) && flattenCut @3 @4 [0] diagonalTensor == Nothing && flattenCut @2 @4 [0, 0] diagonalTensor == Nothing && frobeniusSquared diagonalTensor == 2 && frobeniusNorm (F.array @'[2] [3, 4] :: F.Array '[2] Double) == 5),
    Check "restricted supply terms reconstruct their demand exactly" (isHolds (certifyCompression pairCompression) && reconstruct pairCompression == F.array [3, 0, 0, 5]),
    Check "compression certification detects a changed demand" (isRefuted (certifyCompression (pairCompression {compressionDemand = F.array [3, 0, 0, 6]}))),
    Check "compression bound prices certified direct-sum overhead at the right arity" (compressionBound (Point 0 0 :| [Point 2 0]) pairCompression == Just 2 && compressionBound (Point 0 0 :| []) pairCompression == Nothing && compressionBound (Point 0 0 :| [Point 2 0]) (pairCompression {compressionDemand = F.array [3, 0, 0, 6]}) == Nothing),
    Check "full rank rejects a singular matrix" (fullRank (F.ident @[2, 2] :: F.Array '[2, 2] Rational) && not (fullRank (F.konst @[2, 2] one :: F.Array '[2, 2] Rational))),
    Check "rank certificate accepts exact factors and rejects wrong factors" (isHolds (certifyRank (F.ident @[2, 2]) (F.ident @[2, 2]) (F.ident @[2, 2])) && isRefuted (certifyRank (F.ident @[2, 2]) (F.ident @[2, 2]) (F.konst @[2, 2] zero))),
    Check "direct-sum rank mean is three rather than two sqrt two" (near (geometricMeanRank 3 3) 3 && not (near 3 (2 * sqrt 2))),
    Check "triangle wire price is three halves" (near (wirePrice triangle) 1.5),
    Check "independent wire prices add and dimensions are positive" (near (networkPrice [triangle, fromMaybe (error "invalid unit wire") (wire (Point 0 0 :| [Point 1 0]) 4)]) 3.5 && wire (Point 0 0 :| [Point 1 0]) 0 == Nothing),
    Check "profile mass integrates reading order against dR" (profileMass measurementProfile == 2 / 3),
    Check "scalar contact detects shifted overlap and rejects nonprimes" (scalarContact 2 measurementProfile == Just (1 / 6) && scalarContact 3 measurementProfile == Just zero && scalarContact 1 measurementProfile == Nothing && profile (Window 1 2 1 :| [Window 1 2 1]) == Nothing),
    Check "isolated pivots attain exact first and second layer bounds" (firstPivot 4 4 == 2 && secondPivot 4 1 4 == one),
    Check "height offset combines both kernels with finite scalar contact" (fmap (near (-0.21303095417660312)) (heightOffset (0.5772156649015329 + log (2 * pi)) [2] measurementProfile) == Just True),
    Check "marginal polytope validates weights normalization and facets" (validMomentPolytope 1e-12 (Triple 1 0 0) intervalPolytope && supportFunction (Marginals (Triple [1, 0] [0] [0])) intervalPolytope == 1),
    Check "W fixed support reaches the binary entropy value" (case fixedSupportEntropy uniformWeights wTensor of Just result -> near (entropyValue (supportResult result)) (logBase 2 3 - 2 / 3) && supportClaim result == FixedBasisApproximation && entropyGap (supportResult result) < 1e-5; Nothing -> False),
    Check "tight W support carries the approximation tag" (case tightStrassenEntropy TightBasis uniformWeights wTensor of Just result -> near (entropyValue (supportResult result)) (logBase 2 3 - 2 / 3) && supportClaim result == TightBasisApproximation; Nothing -> False),
    Check "quantum entropy uses the supplied moment polytope" (case supportPolytope wTensor of Just polytope -> validMomentPolytope 1e-12 uniformWeights polytope && near (entropyValue (quantumResult (quantumEntropy uniformWeights polytope))) (logBase 2 3 - 2 / 3); Nothing -> False),
    Check "prime factorization and scalar scaling satisfy the product formula" (primeExponents 360 == [(2, 3), (3, 2), (5, 1)] && case scalarLocals 360 of Just locals -> near (scalarProductSum locals) 0 && near (scalarProductSum (scaleScalarLocals 2.5 locals)) 0; Nothing -> False),
    Check "diagonal adelic gap grows and respects its height bound" (case (diagonalAdelic 2 1 1, diagonalAdelic 2 5 1) of (Just small, Just large) -> near (diagonalLocalLog small) (log 1.5) && diagonalGap large > diagonalGap small && diagonalGap large <= diagonalHeightBound large && isNothing (diagonalAdelic 4 1 1) && isNothing (scalarLocals 0); _ -> False),
    Check "abc radicals count each prime once" (radical 360 == Just 30 && radical 12 == Just 6 && radical 0 == Nothing),
    Check "the Reyssat triple has its exact radical and independent quality" (case abcTriple 2 6436341 6436343 of Just triple -> abcRadical triple == 15042 && near (abcQuality triple) 1.6299116841270482; Nothing -> False),
    Check "abc validation rejects noncoprime and nonsum inputs" (isNothing (abcTriple 2 4 6) && isNothing (abcTriple 1 2 4)),
    Check "effective abc thresholds retain the exact symbolic tower" (effectiveThreshold 1 == Just (Tower 6 2000000000000000) && effectiveThreshold (1 / 3) == Just (Tower 6 4000000000000000) && isNothing (effectiveThreshold 0)),
    Check "free exponentials normalize sums products and zero exactly" (let x = generator 'x'; y = generator 'y' in exponential (x + y) == exponential x * exponential y && exponential (x - x) == one && exponential x * exponential (negate x) == one),
    Check "free exponential arithmetic combines ring terms and generator powers" (let x = generator 'x'; y = generator 'y' in x * y + y * x == 2 * x * y && freeTerms (x * x) == [ExpTerm 1 [('x', 2)] Nothing]),
    Check "the free ring keeps Terza's quotient relations nonzero" (let p = generator "pi"; i = generator "i" in i * i + one /= zero && exponential (i * p) + one /= zero),
    Check "NumHask evaluation interprets the initial exponential tower" (let e = exponential (one :: FreeExp Char) in near (evalExp (const 0) e) 2.718281828459045 && near (evalExp (const 0) (exponential e)) 15.154262241479262),
    Check "PolyA normalizes ordered terms and rejects insufficient capacity" (termsA polyP == [(0, 1), (2, 3)] && degreeA polyP == Just 2 && coefficientA polyP 1 == 0 && isNothing (fromTermsA [(0, 1), (1, 1)] :: Maybe (PolyA 1 Int))),
    Check "PolyA ordered addition removes cancellations and negatives" (termsA (addA polyP polyQ) == [(0, 1), (1, 4)] && termsA (addA polyP (negateA polyP)) == []),
    Check "PolyA convolution and differentiation retain exact coefficients" (termsA (multiplyA polyLinear polyLinear) == [(0, 1), (1, 2), (2, 1)] && termsA (derivativeA (multiplyA polyLinear polyLinear)) == [(0, 2), (1, 2)]),
    Check "PolyA zero one and zero-capacity multiplication are canonical" (termsA (zeroA :: PolyA 0 Int) == [] && degreeA (zeroA :: PolyA 0 Int) == Nothing && termsA (oneA :: PolyA 1 Int) == [(0, 1)] && termsA (multiplyA (zeroA :: PolyA 0 Int) polyLinear) == []),
    Check "PolyA dense conversion checks bounds and round-trips sparse terms" (densifyA @4 polyP == Just (F.array [1, 0, 3, 0]) && densifyA @2 polyP == Nothing && fmap (termsA . sparsifyA) (densifyA @4 polyP) == Just (termsA polyP)),
    Check "PolyA evaluation shares powers and agrees with multiplication" (evaluateA polyP 2 == 13 && evaluateA (multiplyA polyLinear polyLinear) 3 == 16 && evaluateA (zeroA :: PolyA 0 Int) 3 == 0),
    Check "Lagrange bases match the book's three samples and reject duplicates" ((termsA <$> toList interpolationBasis) == [[(0, 1), (2, -1)], [(1, 1 / 2), (2, 1 / 2)], [(1, (-1) / 2), (2, 1 / 2)]] && isNothing (lagrangeBasisA (F.array [0, 0] :: F.Array '[2] Rational))),
    Check "interpolation recovers coefficients and builds the addition tensor" (interpolateA interpolationPoints (F.array [1, 6, 2]) == fromTermsA [(0, 1), (1, 2), (2, 3)] && interpolationAddition == additionTensor),
    Check "smooth maxima are stable bounded and scale aware" (smoothMaximum 2 (20 :| [20]) == Just 22 && smoothMaximum 0 (20 :| [4]) == Just 20 && maybe False (\value -> value >= 20 && value < 22) (smoothMaximum 2 (20 :| [4])) && isNothing (smoothMaximum (-1) (20 :| [4]))),
    Check "entropy weights attain the smooth maximum and validate distributions" (case (entropyWeights 2 (20 :| [4]), smoothMaximum 2 (20 :| [4])) of (Just probabilities, Just value) -> fmap (near value) (readableEntropyBound 1e-12 2 probabilities (20 :| [4])) == Just True; _ -> False),
    Check "transport copying and detour bounds match the book's placements" (fmap (near 0.4) (transportBound ((Point 0 0, Point 0.1 0, 16) :| [])) == Just True && fmap (near 1) (copyingBound (Point 0 0 :| [Point 3 4]) [Point 0 4] 2) == Just True && fmap (near 1) (detourGain (Point 0 0) (Point 3 4) (Point 0 4)) == Just True),
    Check "normalized heavy-wire placements are feasible and attain their optima" (case (oneHeavyPlacement 2, twoHeavyPlacement 1.5, twoHeavyPlacement 3) of (Just oneBound, Just twoBound, Just flat) -> near (placementMaxCost oneBound) 0.8 && near (placementMaxCost twoBound) (6 / 7) && near (halfPerimeter (placementSides oneBound)) 1 && all (feasibleTriangle . placementSides) [oneBound, twoBound, flat] && placementSides flat == Triangle 0.5 0.5 1 && feasibleTriangle (Triangle 1 1 2) && not (feasibleTriangle (Triangle 1 1 2.1)); _ -> False),
    Check "the triangle smooth maximum separates equal-cut-rank supplies" (case smoothMaximum 1.5 (logBase 2 63 :| [logBase 2 63, logBase 2 63]) of Just upper -> near (1.5 * logBase 2 64) 9 && upper < 9; Nothing -> False),
    Check "wire construction rejects nonfinite placements" (isNothing (wire (Point (0 / 0) 0 :| []) 1)),
    Check "restriction screening detects obstructions in both directions" (let screened = screenPair 1e-9 [FunctionalPair "first weight" (\(Triple a _ _) -> a) (const 0.5)] [Triple 1 0 0, Triple 0 1 0] in isRefuted (forwardScreen screened) && isRefuted (backwardScreen screened)),
    Check "rational simplex and crossing refinement preserve the sign bracket" (elem (Triple 0 (1 / 2) (1 / 2)) (simplexWeights 2) && let pair = FunctionalPair "first weight" (\(Triple a _ _) -> a) (const 0.5); (left, right) = refineCrossing 8 pair (Triple 1 0 0) (Triple 0 1 0) in functionalDifference pair left * functionalDifference pair right <= 0 && sum (fmap abs (liftA2 (-) right left)) < 0.01),
    Check "the scalar two-error decomposition validates its grids and norm exactly" (fmap (\result -> (twoErrorDenominatorBits result, twoErrorDivisibleBits result, twoErrorEpsilon result)) (twoError 2 3 0.25 (F.array @'[1] [1]) (F.array [(-27) / 4]) (F.array [8]) (F.array [(-1) / 4])) == Just (2, 3, 0.25) && isNothing (twoError 1 3 0.25 (F.array @'[1] [1]) (F.array [(-27) / 4]) (F.array [8]) (F.array [(-1) / 4])) && isNothing (twoError 2 3 0.01 (F.array @'[1] [1]) (F.array [(-27) / 4]) (F.array [8]) (F.array [(-1) / 4]))),
    Check "the rank-one impostor matches its exact outer product and denominator price" (twoErrorApproximation impostor == expectedImpostor && twoErrorTarget impostor == F.ident && twoErrorDenominatorBits impostor == 9 && twoErrorEpsilon impostor < 1 / 7 && isNothing (rankOneImpostor @4 0)),
    Check "Chapter 8's numerical rank bounds are 99 and 88" (rankBound 100 1 9 0.1 == Just (RankBound 99 88) && rankBound 3 0 1 0.5 == Just (RankBound 3 1) && isNothing (rankBound 100 1 9 1)),
    Check "reduction modulo two retains full rational rank" (fmap (const (fullRank modTwoApproximation && rankBound 3 0 1 0 == Just (RankBound 3 3))) (twoError 0 1 0 modTwoTarget modTwoApproximation (modTwoTarget - modTwoApproximation) zero) == Just True),
    Check "nearest divisible rounding and shared error rates match Chapter 9" (nearestDivisible 5 ((-64) - 1 / 8) == Just (-64) && fmap denominatorPenalty (errorRates 1 99 0.001) == Just 0.01 && fmap (\rates -> survivingFraction rates > 0 && survivingFraction rates < 1) (errorRates 1 99 0.001) == Just True),
    Check "the finite planar capacity bound exceeds 1418 wires" (case errorRates 1 99 0.001 of Just rates -> fmap (\bound -> bound > 1418 && bound < 1419) (wireCapacityBound rates (PlanarData 1500 1 3000 1.5) 1024) == Just True && isNothing (wireCapacityBound rates (PlanarData 1500 1 3000 1.5) 0); Nothing -> False),
    Check "modular tail rates divisibility exponents and strict cutoffs agree" (let alpha = logBase 2 (1 + 3 * 0.001); rates = fromMaybe (error "invalid rates") (errorRates 1 99 0.001) in fmap (\rate -> abs rate < 1e-12) (normTailRate 2 alpha 0.001) == Just True && fmap (< 0) (normTailRate 2 (alpha + 0.01) 0.001) == Just True && divisibilityExponent 2 6 8 2 == Just 0 && divisibilityExponent 2 6 8 3 == Just 8 && fmap (\fraction -> abs (fraction - 0.984) < 1e-12) (survivingTerms rates 0.005 0.011) == Just True && isNothing (survivingTerms rates 0.005 0.01)),
    Check "signed permutations and boundary propagation have exact modular witnesses" (signedPermutationGram (A.array [2, 2] [2, 0, 1, 1]) == Just (A.array [2, 2] [3, 0, 0, 3]) && modularGrid 2 [1, 0, 1] [0, 1, 1] == Just [[1, 0, 1], [1, 1, 0], [0, 1, 1]] && isNothing (signedPermutationGram (A.array [2, 2] [1, 2, 3]))),
    Check "the refined planar estimate reduces to the exact mod-two bound" (refinedPlanarBound (ErrorRates 0 0 1) 1.5 0 0 1.5 == Just 1.5),
    Check "quadratic units traces and transfer preserve exact arithmetic" (let quadraticUnit = fromMaybe (error "invalid unit") (powerQuadratic 2 (Quadratic 1 1 :: Quadratic Int)); transfer = quadraticTransfer (F.array @'[1] [1]) (F.array [1]) (F.array [1]) in normQuadratic quadraticUnit == 1 && traceQuadratic quadraticUnit == 6 && fmap (\result -> twoErrorDenominatorBits result == 0 && twoErrorDivisibleBits result == 1 && twoErrorEpsilon result == 0) transfer == Just True && cubicTrace (F.array @'[2] [1, 2] :: F.Array '[2] Int) zero zero == F.array [3, 6]),
    Check "certificate and Minkowski budgets retain their precision tradeoffs" (certificateDenominatorBits 2 3 == Just 6 && fmap (\value -> abs (value - 2.4) < 1e-12) (certificateVariationBound 2 6 2 0.1) == Just True && fmap (> 0) (minkowskiVolumeBudget (TraceBudget 0.9 0.1 10 1000 1 1)) == Just True && isNothing (certificateVariationBound 2 6 0.5 0.1)),
    Check "Chapter 12 forces 38 slices at dimension two to the forty" (fmap sliceIntegerBound sliceWitness == Just 38 && fmap sliceIntegerBound (sliceRankBound largeDimension (1 / 8)) == Just 1 && fmap sliceIntegerBound (naiveSliceRankBound largeDimension (1 / 18)) == Just 34),
    Check "orientation grouping beats naive wiring and matches the planar comparison" (case (sliceWitness, groupedSliceCost largeDimension 38, naiveSliceCost largeDimension 38, slicePlanarBound largeDimension (1 / 18)) of (Just bound, Just grouped, Just naive, Just planar) -> sliceRealBound bound > 37 && sliceRealBound bound < 38 && grouped < naive && planar <= grouped; _ -> False),
    Check "conjugate transfer checks the second grid and target-scale error" (fmap (\result -> (twoErrorDenominatorBits result, twoErrorDivisibleBits result, twoErrorEpsilon result)) conjugateWitness == Just (1, 3, 0.5) && isNothing (conjugateTransfer 1 3 0.5 (F.array @'[1] [1]) (F.array [1]) (F.array [15 / 2]) (F.array [1 / 4]) (F.array [1 / 4]))),
    Check "the encoded diagonal is exact only with its quadratic denominator price" (case encodedWitness of Just encoded -> encodedBits encoded == 2 && encodedBase encoded == 4 && encodedDenominatorBits encoded == 6 && encodedErrorRatio encoded <= 1 / 2 && twoErrorTarget (encodedDecomposition encoded) == sharedLabel; Nothing -> False),
    Check "primitive and local tensor heights agree and remain scale invariant" (primitiveEntries heightExample == Just [2, 3, 4] && primitiveFrobeniusSquared heightExample == Just 29 && tensorHeightBits [5 / 6] == Just 0 && tensorHeightBits heightExample == tensorHeightBits [2, 3, 4] && case tensorLocals heightExample of Just locals -> near (tensorLocalHeight locals) (logBase 2 (sqrt 29)) && fmap tensorPlace (toList locals) == [Infinity, Finite 3, Finite 7]; Nothing -> False),
    Check "p-adic cancellation and local advantages match Chapter 13" (pAdicValuation 2 (1 / 8) == Just (-3) && pAdicValuation 2 8 == Just 3 && fmap (near 0 . scalarProductSumBits) (scalarRatioLocals (-45) 28) == Just True && fmap (\b -> lowerBall b < (-4) && upperBall b > (-5)) (localAdvantageSum (2 :| [3, 5])) == Just True && isNothing (localAdvantageSum (2 :| [2, 3]))),
    Check "Smith comparison and diagonal infinite gaps respect their global budgets" ((case (smithComparison (6 :| []) 36 1, smithComparison (1 :| [4]) 17 1) of (Just scalar, Just diagonal) -> memberBall 0 (matrixLocalSum scalar - matrixHeightBound scalar) && lowerBall (matrixLocalSum scalar) > 0 && lowerBall (matrixLocalSum diagonal) <= upperBall (matrixHeightBound diagonal) && smithComparison (2 :| [3]) 9 1 == Nothing; _ -> False) && case diagonalAdelic 2 2 1 of Just diagonal -> diagonalInfiniteGap diagonal >= 0 && diagonalGap diagonal + diagonalInfiniteGap diagonal <= diagonalHeightBound diagonal + 1e-12 && diagonalInfiniteLog diagonal - diagonalGeometricLog diagonal + diagonalLocalLog diagonal - diagonalGeometricLog diagonal >= 0; Nothing -> False),
    Check "simultaneous gaps and placewise choice validate their numerical hypotheses" (simultaneousGapWeight (1 / 2) (1 / 4) [1, 2] == Just 6 && gapBudgetHolds 1 5 [WeightedGap 1 2] == Holds (GapBudgetSettled 2) && gapBudgetHolds 1 1 [WeightedGap 1 2] == Refuted (GapBudgetSettled 2) && gapBudgetHolds 1 5 [WeightedGap (-1) 2] == Inconclusive GapBudgetPremiseFailed && (case placewiseChoiceBound choiceWitness of Holds (PlacewiseChoiceSettled bound) -> lowerBall (placewiseBoundBall bound) > 2 && upperBall (placewiseBoundBall bound) < 15; _ -> False) && (case placewiseChoiceBound (choiceWitness {choiceErrorLogSum = 0}) of Inconclusive PlacewiseChoicePremiseFailed -> True; _ -> False)),
    Check "inspection tensors preserve the selected word and data wire" (F.index (inspectionTensor @2 @1 @Int) (S.UnsafeFins [1, 1, 1, 0]) == 1 && F.index (inspectionTensor @2 @1 @Int) (S.UnsafeFins [1, 1, 0, 1]) == 0 && inspectionCost 4 16 == Just 10 && inspectionSaving 3 == Just 1.5),
    Check "parity relabelling is invertible and retains the station parity" (F.mult parityMap (F.mult parityMap parityMap) == F.ident && F.index parityTensor (S.UnsafeFins [1, 1, 1]) == 1 && F.index parityTensor (S.UnsafeFins [1, 1, 0]) == 0 && inspectionCost 1 2 == Just 2.5),
    Check "repeated station blocks multiply through the inactive identity factor" (F.mult (stationBlock @2 stationB) (stationBlock @2 stationC) == stationBlock @2 (F.mult stationB stationC)),
    Check "inspection savings and tensor powers have the book's asymptotic thresholds" (fmap (\saving -> saving >= 0.25 / 3 && saving < 0.25 / 2) (midpointSaving 0.5) == Just True && fmap (< 0) (tensorPowerNetSaving 100 10) == Just True && fmap (> 0) (tensorPowerNetSaving 100 11) == Just True),
    Check "position tests retain exactly the guessed register and erasure leaves the guess wire" (positionTest @3 0 == Just (F.array [1, 0, 0]) && positionTest @3 1 == Just (F.array [0, 1, 0]) && positionTest @3 2 == Just (F.array [0, 0, 1]) && isNothing (positionTest @3 3) && erasedPosition @3 == F.ident),
    Check "position gains pair counts and parameter choices match Chapter 15" (positionGain 65536 == Just 8 && pairLabelSize 3 == Just 3 && pairLabelSize 4 == Just 6 && positionChoiceContradiction applicationChoice && upperOverhead applicationChoice < 6 && lowerOverhead applicationChoice == 7),
    Check "abc margins and three-probe local minima match the application ledger" (abcRadical applicationAbc == 30 && abcHeightRatio applicationAbc > 0.7 && abcHeightRatio applicationAbc < 0.702 && abcMargin applicationAbc > 0.298 && abcMargin applicationAbc < 0.3 && fmap (\b -> lowerBall b < (-6) && upperBall b < (-6) && lowerBall b > (-7)) (placewiseMinimumNorms (1 :| [8, 9])) == Just True),
    Check "rational and prime-field elimination distinguish powers from labels" (rationalRank (A.array [2, 2] [1, 0, 1, 2]) == Just 2 && modularRank 2 (A.array [2, 2] [1, 0, 1, 2]) == Just 1 && modularRank 2 (A.array [2, 3] [1, 0, 0, 0, 0, 1]) == Just 2 && isNothing (rationalRank (A.array [2, 2] [1, 2, 3]))),
    Check "masked value tensors gain one digit while direct digits gain nothing" (valueCutRank False [0, 1] maskedValueTerms == Just 4 && valueCutRank False [0, 1, 2] maskedValueTerms == Just 8 && fmap digitGainBits (digitRanks 2 1 1 DirectDigit) == Just 0 && fmap digitGainBits (digitRanks 2 1 1 DifferenceDigit) == Just 1 && fmap digitGainBits (digitRanks 2 1 2 DifferenceDigit) == Just 1),
    Check "separate auxiliary recovery and normalized excess match Chapter 16" (jointRecoveryGains 2 1 == Just (1, 1, 0) && normalizedExcess 2 12 8 2 == Just 1 && isNothing (normalizedExcess 0 12 8 2)),
    Check "degree and pressure bounds expose all three affine slopes" (degreeRatioBound 2 == Just 1 && pressureSlope 0 0 == Just 0 && pressureSlope 0 2 == Just 3 && pressureSlope 4 2.5 == Just 1 && pressureCrossover 4 == Just 3 && isNothing (pressureSlope 4 3)),
    Check "order filtrations and truncation have the exact worked means" (filtrationDimensions [0, 0, 1, 3, 6] == Just [3, 2, 2, 1, 1, 1] && meanOrder [0, 0, 1, 3, 6] == Just 2 && cappedMeanOrder 3 [0, 0, 1, 3, 6] == Just (7 / 5) && survivingLineBound 5 6 == Just (6 / 5)),
    Check "line and hyperbola orbits have exact polynomial remainder tests" (vanishesOnLineOrbit 2 lineOrbitMultiple && not (vanishesOnLineOrbit 2 lineOrbitNonMultiple) && vanishesOnHyperbolaOrbit hyperbolaOrbitFactor && null (lineOrbitRemainder 2 (lineOrbitFactor 2))),
    Check "bidegree evaluation rows and grids detect their full polynomial space" (evaluationRow 2 1 2 3 == Just [1, 3, 2, 6, 4, 12] && gridEvaluationCount 2 2 == Just 9 && gridEvaluationRank 2 2 (gridPoints 2 2) == Just 9 && gridEvaluationRank 2 2 (drop 1 (gridPoints 2 2)) == Just 8),
    Check "pressure over cuts suppresses outside-target cuts and tracks optimiser ranks" (let d = atomicDegree [(0, -4), (1, -1), (2, 2)]; yCut = cut [0, 1, 2]; target = cut [0, 1] in pressureOverCuts d yCut [(target, 3 / 2)] (-1) == 0 && pressureOverCuts d yCut [] (-1) == 1 && pressureOverCuts d yCut [(target, 3 / 2)] 2 == 7 / 2 && maximisingCuts d yCut [(target, 3 / 2)] 2 == [cut [1, 2]] && isSupermodularOn (subcuts yCut) d),
    Check "cut join is a lattice with idempotent, associative, commutative and absorption witnesses" (cutLatticeLaws && appendCut (cut [0, 1]) (cut [0, 1]) /= cut [0, 1]),
    Check "cutMatrixRank spans unequal cut ranks and splitCut checks matrix dimensions" (cutMatrixRank (cut [0]) invarianceTensor == Just 1 && cutMatrixRank (cut [1]) invarianceTensor == Just 2 && maybe False (\m -> F.size m == 8) (splitCut @2 @4 (cut [0]) invarianceTensor) && isNothing (splitCut @2 @4 (cut [9]) invarianceTensor)),
    Check "cut matrix rank is invariant under invertible LocalMaps on all six nontrivial cuts" (all (\c -> cutMatrixRank c invarianceTensor == cutMatrixRank c (restrict invarianceMaps invarianceTensor)) invarianceCuts),
    Check "integer rank factor certificate is invariant under unimodular LocalMaps" (case (certify (cut [0]) intInvarianceTensor (Factors (F.array @'[2, 1] [0, 1]) (F.array @'[1, 4] [0, 1, 1, 0])), certify (cut [0]) (restrict intInvarianceMaps intInvarianceTensor) (Factors (F.array @'[2, 1] [1, 1]) (F.array @'[1, 4] [1, 1, 2, 1]))) of (Holds r0, Holds r1) -> reportRank r0 == 1 && reportRank r1 == 1; _ -> False),
    Check "certify separates factor refutation from unflattenable cut Inconclusive" (isRefuted (certify (cut [0]) intInvarianceTensor (Factors (F.ident @[2, 2]) (F.konst @[2, 4] zero))) && isInconclusive (certify (cut [0]) intInvarianceTensor (Factors (F.konst @[3, 2] zero) (F.konst @[2, 4] zero)))),
    Check "Price laws hold exactly in Rational and smoothPriceJoin scale zero matches hard join" (priceLawsHold && smoothPriceJoin 0 (Price (1 / 3) :| [Price (2 / 3), Price (-(1 / 5))]) == Just (2 / 3 :: Double)),
    Check "Price unit-law mutant fails (non-vacuous law witness)" (priceTensor (Price 0) (Price (7 / 3)) == Price (7 / 3) && Price (priceBits (Price 0) * priceBits (Price (7 / 3))) /= Price (7 / 3)),
    Check "Spectral laws hold in Rational and Double codomains and catch tampered valuations" (lawsHold matrixRankPoint && lawsHold archimedeanAbsolutePoint && fmap lawsHold (pAdicAbsolutePoint 2) == Just True && fmap lawsHold (pAdicAbsolutePoint 3) == Just True && lawsHold doubleAbsPoint && not (lawsHold (archimedeanAbsolutePoint {spectralValue = \x -> abs x + 1}))),
    Check "quantale carrier MinPlus supports the four laws with explicit LawOps" (lawsHold logMinPlusPoint && not (lawsHold (logMinPlusPoint {spectralValue = \x -> MinPlus (logBase 2 x + 1)}))),
    Check "decide ranks spectral Refuted obstructions ahead of Inconclusive and carries numbers" (case decideResults of [first, second] -> (case first of Refuted (CutObserved c _ zs zt) -> cutAxes c == [0] && zs == 1 && zt == 2; _ -> False) && (case second of Inconclusive (CutUnobservable c) -> cutAxes c == [3]; _ -> False); _ -> False),
    Check "priceSup computes supremum of spectral point values" (priceSup [matrixRankPoint] identityRational == Just 2 && priceSup ([] :: [Spectral RationalMatrix Rational]) unitRational == Nothing),
    Check "Convex.support equals Functional.supportFunction on a worked marginal polytope (linear support, not entropy max)" (all (\w -> support (Point w 0) supportHull == supportFunction (Marginals (Triple [w, 0] [0] [0])) supportPolytopeCheck) [2, -1, 1 / 2] && abs (support (Point 2 0) supportHull - entropyValue (quantumResult (quantumEntropy (Triple 1 0 0) supportPolytopeCheck))) > 0.1),
    Check "accrete is associative with stateful non-commuting cert-carrying bodies and Price ledger starts at unit" (accreteAssociative && (case runCertStep (accrete (accrete certStepF certStepG) certStepH) (Price 0) 2 3 of (c, s, o) -> priceBits c == 81 && s == 13 && o == 25)),
    Check "accrete cert accumulation mutant (resetting ledger between steps) drops the first delta" (case (runCertStep (accrete certStepF certStepG) (Price 0) 2 3, runCertStep (accrete (zeroLedgerOut certStepF) (zeroLedgerOut certStepG)) (Price 0) 2 3) of ((c1, _, _), (c2, _, _)) -> priceBits c1 == 13 && priceBits c2 == 0 && c1 /= c2),
    Check "scanCertStep runner threads ledger and state over a tape and emits post-step observations" (fmap (\(c, o) -> (priceBits c, o)) (scanCertStep scanTestStep (Price 0) (0 :: Int) [1, 2, 3]) == [(1, 1), (3, 3), (6, 6)]),
    Check "sharedCert reproduces both sharedBy orderings on state and outputs and shows the price gap" (case (sharedRunLeft, sharedRunRight) of ((cL, sL, oL), (cR, sR, oR)) -> (sL, oL) == sharedBy scheduleLeftFirst plainSharedL plainSharedR (1, (2, 3)) && (sR, oR) == sharedBy scheduleRightFirst plainSharedL plainSharedR (1, (2, 3)) && sL == 9 && sR == 5 && priceBits cL == 7 && priceBits cR == 5),
    Check "sharedCert of commuting adders with constant deltas has zero price gap across orders" (let commA = mkCertStep (\s x -> (s + x, Price 1, "a")); commB = mkCertStep (\s y -> (s + y, Price 2, "b")); (cL, sL, _) = runCertStep (sharedCert scheduleLeftFirst commA commB) (Price 0) 5 (2, 7); (cR, sR, _) = runCertStep (sharedCert scheduleRightFirst commA commB) (Price 0) 5 (2, 7) in sL == sR && priceBits cL == priceBits cR && priceBits cL == 3),
    Check "knotCertStep hides the diagonal channel as a Knot and runs via Circuit.Syntax.run" (CS.run (knotCertStep (mkCertStep (\s i -> (i : s, Price 0, take 3 s)))) (7 :: Int) == [7, 7, 7]),
    Check "invariantAt witnesses cut-rank invariance under an invertible LocalMaps basis change" (invariantAt splitCutRows (cut [0]) matrixRankPoint () invarianceTensor basisChangeCertStep == Holds (ObservedPrices (cut [0]) 1 1) && invariantAt splitCutRows (cut [1]) matrixRankPoint () invarianceTensor basisChangeCertStep == Holds (ObservedPrices (cut [1]) 2 2) && isUnobservedCut (invariantAt splitCutRows (cut [9]) matrixRankPoint () invarianceTensor basisChangeCertStep)),
    Check "invariantAt refutes a non-invertible restriction where rank drops (invariance mutant)" (observedValues (invariantAt splitCutRows (cut [0]) matrixRankPoint () sharedLabel projectCertStep) == Just (2, 1) && isRefuted (invariantAt splitCutRows (cut [0]) matrixRankPoint () sharedLabel projectCertStep)),
    Check "observeDelta records non-invertible price reduction without a Refuted verdict and Nothing on a bad cut" (observeDelta splitCutRows (cut [0]) matrixRankPoint () sharedLabel projectCertStep == Just (2, 1) && observeDelta splitCutRows (cut [9]) matrixRankPoint () invarianceTensor basisChangeCertStep == Nothing),
    Check "axis swap at a fixed cut is a cut change that moves price from cut 1 to cut 0 via observeDelta" (case (observeDelta splitCutRows (cut [0]) matrixRankPoint () invarianceTensor swapCertStep, splitCutRows (cut [1]) invarianceTensor) of (Just (vin0, vout0), Just movedFromCut1) -> (vin0, vout0) == (1, 2) && vout0 == spectralValue matrixRankPoint movedFromCut1; _ -> False),
    Check "decide constructs Holds on a verified restriction witness and ranks Holds between Refuted and Inconclusive" (case decide (\_ m -> Just m) witnessVerifies [cut [1], cut [0]] [matrixRankPoint] (Claim "verified cut restriction" identityRational unitRational [RestrictionWitness (cut [0]) restrictionLeft restrictionRight]) of [Holds (CutObserved cH _ zs zt), Inconclusive (CutObserved cI _ _ _)] -> cH == cut [0] && (zs, zt) == (2, 1) && cI == cut [1]; _ -> False),
    Check
      "decide witness mutant (wrong multiplier product or rank-increasing target) never constructs Holds"
      ((not (any isHolds (decide (\_ m -> Just m) witnessVerifies [cut [0]] [matrixRankPoint] (Claim "bad witness" identityRational unitRational [RestrictionWitness (cut [0]) (A.array [1, 2] [0, 0]) restrictionRight])))) && (not (any isHolds (decide (\_ m -> Just m) witnessVerifies [cut [0]] [matrixRankPoint] (Claim "witness cannot override refutation" unitRational identityRational [RestrictionWitness (cut [0]) restrictionRight restrictionLeft]))))),
    Check
      "decide drives a non-matrix scalar spectral point through the same observation pipeline"
      (case scalarDecideResults of [Refuted (CutObserved c name zs zt)] -> c == cut [0] && name == "archimedean-absolute" && (zs, zt) == (1, 4); _ -> False),
    Check
      "non-commuting pair observed price gap is a strict lower bound on full family price spread and mutant sum fails"
      (nonCommGap == 2 && nonCommGap < familyLedgerSpread && nonCommLeftBits + nonCommRightBits > familyLedgerSpread),
    Check
      "Reduction check kinds compose by max Exact < Bounded < Inexact"
      (weaken Exact Bounded == Bounded && weaken Bounded Inexact == Inexact && weaken Exact Inexact == Inexact && weaken Inexact Exact == Inexact && Exact < Bounded && Bounded < Inexact),
    Check
      "Reduction valuation-sum bound and equality Holds on unique minimum of 1/2 + 1/4"
      ( case ( runReduction valuationSumReduction (ValuationAtLeastMinimum 2 [1 / 2, 1 / 4]),
               runReduction valuationSumReduction (ValuationEqualsMinimum 2 [1 / 2, 1 / 4])
             ) of
          (ExactCheck (Holds boundReport), ExactCheck (Holds equalityReport)) ->
            valuationSumValuation boundReport == Just (-2)
              && valuationMinimumValuation boundReport == Just (-2)
              && valuationMinimumCount boundReport == 1
              && valuationSumValuation equalityReport == Just (-2)
          _ -> False
      ),
    Check
      "Reduction ultrametric mutant non-unique minimum equality is Inconclusive while bound holds"
      ( case ( runReduction valuationSumReduction (ValuationAtLeastMinimum 2 [1 / 2, 1 / 2]),
               runReduction valuationSumReduction (ValuationEqualsMinimum 2 [1 / 2, 1 / 2])
             ) of
          (ExactCheck (Holds _), ExactCheck (Inconclusive report)) ->
            valuationMinimumCount report == 2
              && valuationReason report == Just PremiseUnavailable
          _ -> False
      ),
    Check
      "Reduction tampered overshooting valuation bound Refutes and unavailable premises are Inconclusive"
      ( case ( runReduction valuationSumReduction (ValuationAtLeastValue 2 [1 / 2, 1 / 4] (-1)),
               runReduction valuationSumReduction (ValuationAtLeastMinimum 4 [1 / 2]),
               runReduction valuationSumReduction (ValuationAtLeastMinimum 2 [1 / 2, 0])
             ) of
          (ExactCheck (Refuted _), ExactCheck (Inconclusive noPrime), ExactCheck (Inconclusive zeroSummand)) ->
            valuationReason noPrime == Just PremiseUnavailable
              && valuationReason zeroSummand == Just PremiseUnavailable
          _ -> False
      ),
    Check
      "Reduction valuation lifts Holds and Refuted back to source claims faithfully"
      ( case ( runReduction valuationSumReduction (ValuationAtLeastMinimum 2 [1 / 2, 1 / 4]),
               runReduction valuationSumReduction (ValuationAtLeastValue 2 [1 / 2, 1 / 4] (-1))
             ) of
          (ExactCheck held@(Holds heldReport), ExactCheck refuted@(Refuted refutedReport)) ->
            liftVerdict valuationSumReduction held == LiftedHolds (ValuationAtLeastMinimum 2 [1 / 2, 1 / 4]) heldReport
              && liftVerdict valuationSumReduction refuted == LiftedRefuted (ValuationAtLeastValue 2 [1 / 2, 1 / 4] (-1)) refutedReport
          _ -> False
      ),
    Check
      "Reduction cut-flattening rank Holds and lifts total paired with matrixRankPoint law witness"
      ( let claim = CutRankClaim (cut [0]) invarianceTensor 1
         in case runReduction cutRankReduction claim of
              ExactCheck held@(Holds report) ->
                liftRefuted cutRankReduction report == Nothing
                  && liftVerdict cutRankReduction held == LiftedHolds claim report
                  && isHolds (checkLaw matrixRankPoint (Multiplicative (A.array [2, 2] [1, 2, 2, 4], A.array [2, 2] [1, 0, 0, 3])))
              _ -> False
      ),
    Check
      "Reduction cut-flattening one-sided lift turns target Refuted into Inconclusive Unlifted and bad cut Inconclusive"
      ( let refutedClaim = CutRankClaim (cut [0]) invarianceTensor 2
            badClaim = CutRankClaim (cut [9]) invarianceTensor 1
         in case (runReduction cutRankReduction refutedClaim, runReduction cutRankReduction badClaim) of
              (ExactCheck (Refuted report), ExactCheck (Inconclusive badReport)) ->
                cutRankReportRank report == Just 1
                  && liftRefuted cutRankReduction report == Nothing
                  && liftVerdict cutRankReduction (Refuted report) == LiftedInconclusive report Unlifted
                  && cutRankReportRank badReport == Nothing
                  && cutRankReportReason badReport == Just PremiseUnavailable
                  && (case liftVerdict cutRankReduction (Inconclusive badReport) of LiftedInconclusive _ CheckInconclusive -> True; _ -> False)
              _ -> False
      ),
    Check
      "Reduction Probe colliding sample stays Probe while exhaustive F_5 cover Refutes and truncated or duplicate covers are mutant Holds"
      ( reductionCollidingProbe == probeHolds (PolynomialSample 5 [0] True)
          && case reductionExhaustiveResult of
            ExactCheck (Refuted payloads) -> payloads == [PolynomialSample 5 [4] False]
            _ -> False
          && case reductionTruncatedResult of
            ExactCheck (Holds payloads) -> length payloads == 4 && all sampleAgrees payloads
            _ -> False
          && case reductionDuplicateResult of
            ExactCheck (Holds payloads) -> length payloads == 5 && all sampleAgrees payloads
            _ -> False
      ),
    Check
      "Reduction enclosure touching endpoints separate strict Inconclusive from non-strict Holds and reverse ordering Refutes"
      ( checkExceeds (exactBall 1) (exactBall 1) == Inconclusive (BallPair (exactBall 1) (exactBall 1))
          && checkAtLeast (exactBall 1) (exactBall 1) == Holds (BallPair (exactBall 1) (exactBall 1))
          && case checkExceeds (exactBall 1) (exactBall 2) of Refuted _ -> True; _ -> False
          && case checkExceeds (exactBall 2) (exactBall 1) of Holds _ -> True; _ -> False
      ),
    Check
      "Reduction bounded Ball chain combines two Inconclusive intervals into Holds and rejects negative budget"
      ( let leftClaim = BallExceedsClaim reductionBudgetBall reductionThresholdBall
            rightClaim = BallExceedsClaim reductionBudgetRightBall reductionThresholdBall
            combinedClaim = BallExceedsClaim reductionCombinedBall reductionThresholdBall
         in lowerBall reductionBudgetBall == 9 / 10
              && upperBall reductionBudgetBall == 11 / 10
              && lowerBall reductionBudgetRightBall == 9 / 10
              && upperBall reductionBudgetRightBall == 11 / 10
              && case ( runReduction ballExceedsReduction leftClaim,
                        runReduction ballExceedsReduction rightClaim,
                        runReduction ballExceedsReduction combinedClaim
                      ) of
                (BoundedCheck (Inconclusive _), BoundedCheck (Inconclusive _), BoundedCheck held@(Holds pair)) ->
                  ballLeft pair == reductionCombinedBall
                    && ballRight pair == reductionThresholdBall
                    && liftVerdict ballExceedsReduction held == LiftedHolds combinedClaim pair
                _ -> False
              && reductionNegativeBudgetRejected
              && case reductionWidenedBall of
                Just widened -> lowerBall widened == 4 / 5 && upperBall widened == 6 / 5
                Nothing -> False
              && case reductionWidenedFlip of
                Just widened ->
                  case runReduction ballExceedsReduction (BallExceedsClaim widened reductionThresholdBall) of
                    BoundedCheck (Inconclusive _) -> True
                    _ -> False
                Nothing -> False
      ),
    Check
      "Reduction tolerance checks use Ball radii memberBall/containsBall not lawEq and zero reciprocal is Inconclusive PremiseUnavailable"
      ( case checkMember (1 / 2) (fromEndpoints 0 1) of Holds _ -> True; _ -> False
          && case checkMember (3 / 2) (fromEndpoints 0 1) of Refuted _ -> True; _ -> False
          && case checkContains (fromEndpoints 0 3) (fromEndpoints 1 2) of Holds _ -> True; _ -> False
          && case checkContains (fromEndpoints 0 2) (fromEndpoints 1 3) of Refuted _ -> True; _ -> False
          && fmap reciprocalReason (checkReciprocal (fromEndpoints 1 2)) == Holds Nothing
          && fmap reciprocalReason (checkReciprocal (fromEndpoints (-1) 1)) == Inconclusive (Just PremiseUnavailable)
      ),
    Check
      "Reduction extended log basis zero normalisation is total and crossing bottom is Inconclusive OutsideFiniteBasis"
      ( logBasisIsZero logBasisZero
          && fromLogBasis (logBasisZero :: LogBasis Rational) == Nothing
          && fromLogBasis (logBasisFinite (3 :: Rational)) == Just 3
          && fromLogBasis (logBasisFinite (0 / 0 :: Double)) == Nothing
          && fmap logBasisReason (crossLogBasis (logBasisZero :: LogBasis Rational)) == Inconclusive (Just R.OutsideFiniteBasis)
          && fmap logBasisReason (crossLogBasis (logBasisFinite (3 :: Rational))) == Holds Nothing
      ),
    Check
      "Price numhask instances agree with priceLawsHold and distributivity"
      ( priceLawsHold
          && all (\a -> a * one == a && one * a == a) priceLawFamily
          && all (\a -> a \/ a == a) priceLawFamily
          && and [a \/ b == priceJoin a b | a <- priceLawFamily, b <- priceLawFamily]
          && and [a * (b \/ c) == (a * b) \/ (a * c) | a <- priceLawFamily, b <- priceLawFamily, c <- priceLawFamily]
      ),
    Check
      "Price join instance mutant (min instead of max) fails the JoinSemiLattice witness"
      (let a = Price 3; b = Price 2 in (a \/ b == Price 3) && (Price (min (priceBits a) (priceBits b)) /= priceJoin a b)),
    Check
      "priceJoinBound exact n=1/n=2/n=power-of-two and cardinality interval n=3"
      ( priceJoinBound 1 (Price 3 :| []) == exactBall 3
          && priceJoinBound 2 (Price 0 :| [Price 0]) == exactBall 2
          && lowerBall (priceJoinBound 1 (Price 0 :| [Price 0, Price 0])) == 25 / 16
          && upperBall (priceJoinBound 1 (Price 0 :| [Price 0, Price 0])) == 13 / 8
          && upperBall (priceJoinBound 1 (Price 0 :| [Price 0, Price 0])) > priceBits (priceJoin (Price 0) (Price 0))
      ),
    Check
      "priceJoinBound cardinality mutant (dropping delta log2 n) under-bounds three terms"
      (let b = priceJoinBound 1 (Price 0 :| [Price 0, Price 0]) in upperBall b > priceBits (priceJoin (Price 0) (Price 0)) && exactBall 0 /= b),
    Check
      "placementWidthBall exact rational planar widths and sqrt2 certification"
      ( lowerBall (placementWidthBall (Point 0 0 :| [Point 3 4])) == 5
          && upperBall (placementWidthBall (Point 0 0 :| [Point 3 4])) == 5
          && lowerBall (placementWidthBall (Point 0 0 :| [Point 3 0, Point 3 4, Point 0 4])) == 7
          && upperBall (placementWidthBall (Point 0 0 :| [Point 3 0, Point 3 4, Point 0 4])) == 7
          && lowerBall (placementWidthBall (Point 0 0 :| [Point 0 0])) == 0
          && let d = placementWidthBall (Point 0 0 :| [Point 1 1]) in lowerBall d < upperBall d && lowerBall d * lowerBall d <= 2 && 2 <= upperBall d * upperBall d
      ),
    Check
      "placementWidthBall squared-distance mutant fails irrational enclosure"
      (let d = placementWidthBall (Point 0 0 :| [Point 1 1]) in not (lowerBall d <= 2 && 2 <= upperBall d)),
    Check
      "wirePriceBall exact rational wire price and nonpositive dimension validation"
      ( fmap lowerBall (wirePriceBall (Point 0 0 :| [Point 3 4]) 4) == Just 10
          && fmap upperBall (wirePriceBall (Point 0 0 :| [Point 3 4]) 4) == Just 10
          && fmap lowerBall (wirePriceBall (Point 0 0 :| [Point 3 0, Point 3 4, Point 0 4]) 4) == Just 14
          && wirePriceBall (Point 0 0 :| [Point 3 4]) 0 == Nothing
          && fmap lowerBall (wirePriceBall (Point 0 0 :| [Point 3 4]) 4) == Just 10
          && fmap lowerBall (Just (placementWidthBall (Point 0 0 :| [Point 3 4]))) /= Just 10
      ),
    Check
      "Budget fixed-instance certified-estimate inequality is exact and validates premises"
      ( fixedWeightedErrorSum (FixedBudget (1 / 2 :| [1 / 2]) (2 :| [4]) 5 1) == Just 3
          && isHolds (checkFixedBudget (FixedBudget (1 / 2 :| [1 / 2]) (2 :| [4]) 5 1))
          && isHolds (checkFixedBudget (FixedBudget (1 / 2 :| [1 / 2]) (4 :| [6]) 5 1))
          && case checkFixedBudget (FixedBudget (1 / 2 :| [1 / 2]) (4 :| [8]) 5 1) of Refuted (FixedBudgetChecked r) -> fbWeightedError r == 6 && fbMargin r == exactBall (-1); _ -> False
          && isInconclusive (checkFixedBudget (FixedBudget (1 / 2 :| [1 / 2]) (2 :| [4]) 5 0))
          && fixedWeightedErrorSum (FixedBudget (1 :| [1]) (2 :| [4]) 5 1) == Nothing
          && let weighted = FixedBudget (1 / 4 :| [1 / 4]) (4 :| [8]) 4 1 in isHolds (checkFixedBudget weighted) && sum (toList (fbErrors weighted)) > fbHeight weighted
      ),
    Check
      "Budget unweighted-sum mutant would Refute where weighted budget Holds"
      (let weighted = FixedBudget (1 / 4 :| [1 / 4]) (4 :| [8]) 4 1 in sum (toList (fbErrors weighted)) > fbHeight weighted && isHolds (checkFixedBudget weighted)),
    Check
      "Budget saving-zero mutant is Inconclusive rather than Holds"
      (isInconclusive (checkFixedBudget (FixedBudget (1 / 2 :| [1 / 2]) (2 :| [4]) 5 0))),
    Check
      "Adelic provenance helpers: placewise penalty enclosure and unclear-provenance helpers stay exact"
      ( fmap (\b -> lowerBall b < 4 && upperBall b > 3) (placewiseChoicePenalty 20 1) == Just True
          && (placewiseChoicePenalty 0 1 /= Just (exactBall 0))
          && placewiseMinimumSum 1 0 == Nothing
          && simultaneousGapWeight (1 / 2) (1 / 4) [1, 2] == Just 6
          && (simultaneousGapWeight 0 (1 / 4) [1, 2] /= Just 0)
      ),
    Check
      "Admissibility finite exact dyadic check: pass, refute, premises, tie and invalid inputs"
      ( fmap admissibilityNormSquared (checkAdmissibility 3 [1, 2] (1 / 2) 3) == Holds (Just 5)
          && fmap admissibilityNormSquared (checkAdmissibility 3 [1, 2] (1 / 2) 7) == Refuted (Just 5)
          && (case checkAdmissibility 3 [0, 8] 1 1 of Inconclusive r -> admissibilityResidues r == Just [0, 0] && admissibilityNormSquared r == Just 0; _ -> False)
          && (case checkAdmissibility 3 [3, 3] 1 1 of Inconclusive r -> admissibilityNormSquared r == Just 18; _ -> False)
          && (case checkAdmissibility 2 [2] 1 1 of Inconclusive r -> admissibilityResidues r == Just [-2] && admissibilityNormSquared r == Just 4 && admissibilityPhiBound r == Just 8; _ -> False)
          && (case checkAdmissibility 1 [1] 1 1 of Inconclusive r -> admissibilityNormSquared r == Nothing; _ -> False)
          && (case checkAdmissibility 3 [1] 0 1 of Inconclusive r -> admissibilityPremise r == Just "supplied phi values must be positive"; _ -> False)
      ),
    Check
      "Admissibility premism mutant: zero/oversized norm cannot become Holds and 4a weakening flips the rational pass"
      ( (case checkAdmissibility 3 [0, 8] 1 1 of Holds _ -> False; _ -> True)
          && (case checkAdmissibility 3 [1, 2] (1 / 2) 3 of Holds _ -> True; _ -> False)
          && (checkAdmissibility 3 [1, 2] (1 / 2) 7 == Refuted (AdmissibilityReport 3 [1, 2] (1 / 2) 7 (Just [1, 2]) (Just 5) (Just 6) Nothing))
      ),
    Check
      "Cut numhask JoinSemiLattice MeetSemiLattice LowerBounded agree with sumCut meetCut and empty cut"
      (let x = cut [0]; y = cut [1] in x \/ y == sumCut x y && x /\ y == meetCut x y && bottom == cut [] && x \/ bottom == x && x /\ bottom == bottom && meetCut x (x \/ y) == x),
    Check
      "Cut lattice mutant (swapped join/meet or nonempty bottom) fails the instance-agreement witness"
      (let x = cut [0]; y = cut [1] in meetCut x (x \/ y) == x && x \/ y /= x /\ y && cut [0] /= bottom)
  ]

main :: IO ()
main = do
  -- oracle-gaps rows append here so other atg-axioma row groups merge cleanly
  results <- traverse (\(Check name ok) -> putStrLn ((if ok then "PASS " else "FAIL ") <> name) >> pure ok) (checks <> oracleGapChecks)
  if and results
    then putStrLn "atg witnesses passed"
    else putStrLn "atg witnesses failed" >> exitFailure
