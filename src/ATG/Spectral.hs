{-# LANGUAGE RebindableSyntax #-}

-- | Stable smooth maxima, entropy bounds and finite spectral certificates.
--
-- A weak spectral valuation @ζ : v -> q@ is multiplicative on tensor products
-- (@ζ(A ⊗ B) = ζ(A) ζ(B)@; oracle ledger S1), subadditive on direct sums
-- (@ζ(A ⊕ B) <= ζ(A) + ζ(B)@; S10), monotone under restriction, and
-- normalised on unit and zero. A classical Strassen point belongs to the
-- stronger additive subclass, where @ζ(A ⊕ B) = ζ(A) + ζ(B)@ (S2) and
-- @ζ(⟨r⟩) = r@ (S4). The library's 'Subadditive' witnesses check only the
-- weak inequality (S10). 'Additive' is a separate strict-equality witness
-- constructor for finite direct-sum pairs (S2); the additive subclass is a
-- finite witness family, not a universal additive-law witness. Unit and zero
-- normalisation are separate witnesses, 'UnitNormalised' and
-- 'ZeroNormalised'. A 'Nothing' in 'lawZero' is not an unknown test result:
-- 'lawZeroCrossing' says whether the domain zero has an exact extended-basis
-- bottom outside the finite chart ('ExactBottomOutsideFinite': @-inf@ in
-- log-absolute basis, @+inf@ in valuation-exponent basis; the zero law is
-- total there) or no distinguished zero at all ('UndefinedZeroCoordinate').
-- 'ZeroNormalised' returns 'Inconclusive' with 'OutsideFiniteBasis' or
-- 'UndefinedCoordinate' accordingly, never 'Holds' and never a bare
-- unavailable reason (S2b).
--
-- Thus a point with @ζ(T) > ζ(S)@ refutes @S ↝ T@ through 'decide' (S5).
-- The asymptotic-rank lower-bound argument is literature prose tied to that
-- finite obstruction; no asymptotic-rank object or witness exists here (S9).
-- Additivity is needed for semiring-homomorphism and full-spectrum duality.
-- 'priceSup' takes only the maximum over the caller's finite list, not the
-- full-spectrum @Q~(a) = min ζ(a)@ or @R~(a) = max ζ(a)@ formula (S8, B3).
--
-- 'matrixRankPoint' supplies exact finite matrix/gauge checks (S6).
-- 'ATG.Cut.cutMatrixRank' remains a flattening observation, not a packaged
-- spectral point; its product and direct-sum rank identities are witnessed on
-- explicit tensors at an aligned cut (S3, narrowed scope), not asserted for
-- arbitrary cuts. The
-- archimedean and p-adic constructors are finite certificate checks on the
-- weaker scalar-domain interface with supplied restriction witnesses (S7,
-- A6, B1), not tensor spectral points or a cross-domain unification.
--
-- Codomain choice: the laws need an ordered semiring interface, carried here
-- explicitly by 'LawOps', rather than 'NumHask.Algebra.Quantale.Quantale'.
-- 'Quantale' requires 'NumHask.Algebra.Lattice.CompleteJoinSemiLattice', which
-- numhask does not instantiate for 'Double' or 'Rational', and on the tropical
-- quantale 'MinPlus' the join order is 'min'-induced and the semiring sum is
-- 'min', not the linear sum in subadditivity:
--
-- >>> joinLeq (MinPlus 3) (MinPlus 2 :: MinPlus Double)
-- True
-- >>> (MinPlus 3 + MinPlus 2 :: MinPlus Double)
-- MinPlus {getMinPlus = 2.0}
--
-- Supplying 'LawOps' lets 'Double', 'Rational', logarithmic 'Price' values and
-- quantale elements state the same four laws with their own multiplication,
-- sum, units and order, tested by 'checkLaw' on finite families.
module ATG.Spectral
  ( smoothMaximum,
    softmax,
    entropyWeights,
    readableEntropyBound,
    LawOps (..),
    semiringLawOps,
    Spectral (..),
    LawWitness (..),
    LawCheck (..),
    LawReason (..),
    ZeroCrossing (..),
    zeroCrossing,
    checkLaw,
    checkLaws,
    lawsVerdict,
    lawsHold,
    RationalMatrix,
    kronecker,
    matrixDirectSum,
    matrixSubmatrix,
    matrixRankPoint,
    archimedeanAbsolutePoint,
    pAdicAbsolutePoint,
    Claim (..),
    RestrictionWitness (..),
    CutClaim (..),
    decide,
    witnessVerifies,
    priceSup,
  )
where

import ATG.Adelic (pAdicAbsolute, primeExponents)
import ATG.Cut (Cut)
import ATG.Functional (shannonEntropy)
import ATG.Rank (rationalRank)
import ATG.Verdict (Verdict (..), isHolds)
import Data.List (sortOn)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NE
import NumHask.Array qualified as A
import NumHask.Array.Shape qualified as S
import NumHask.Free.Carriers (MinPlus (..))
import NumHask.Prelude
import Prelude qualified as P

-- $setup
-- >>> :m -Prelude
-- >>> :set -XRebindableSyntax
-- >>> import Data.List.NonEmpty (NonEmpty (..))
-- >>> import NumHask.Array qualified as A
-- >>> import NumHask.Prelude
-- >>> import ATG.Cut (cut)
-- >>> import NumHask.Free.Carriers (MinPlus (..))
-- >>> import ATG.Spectral
-- >>> import ATG.Verdict (Verdict (..), isHolds, isRefuted)

finite :: Double -> Bool
finite value = not (P.isNaN value || P.isInfinite value)

validCosts :: Double -> NonEmpty Double -> Bool
validCosts scale values = finite scale && all finite values

-- | Gibbs weights at a positive temperature scale around the largest value.
--
-- >>> softmax 2 (20 :| [20])
-- 1.0 :| [1.0]
softmax :: Double -> NonEmpty Double -> NonEmpty Double
softmax scale values = fmap (\value -> 2 ** ((value - peak) / scale)) values
  where
    peak = maximum values

-- | The exact direct-sum rule @a log(sum 2^(value/a))@, evaluated around the
-- largest value to avoid overflow. Scale zero is the limiting ordinary maximum.
--
-- >>> smoothMaximum 2 (20 :| [20])
-- Just 22.0
-- >>> fmap (\x -> x >= 20 && x <= 22) (smoothMaximum 2 (20 :| [4]))
-- Just True
-- >>> smoothMaximum 0 (20 :| [4])
-- Just 20.0
-- >>> smoothMaximum (-1) (20 :| [4])
-- Nothing
smoothMaximum :: Double -> NonEmpty Double -> Maybe Double
smoothMaximum scale values
  | not (validCosts scale values) || scale < 0 = Nothing
  | scale == 0 = Just (maximum values)
  | otherwise = Just (maximum values + scale * logBase 2 (sum (softmax scale values)))

-- | Probability weights maximizing geometric entropy plus expected block cost.
-- The scale must be positive.
--
-- >>> entropyWeights 2 (20 :| [20])
-- Just (0.5 :| [0.5])
-- >>> entropyWeights 0 (20 :| [20])
-- Nothing
entropyWeights :: Double -> NonEmpty Double -> Maybe (NonEmpty Double)
entropyWeights scale values
  | not (validCosts scale values) || scale <= 0 = Nothing
  | otherwise = Just (fmap (/ normalizer) weights)
  where
    weights = softmax scale values
    normalizer = sum weights

-- | The readable-label lower bound @a h(p) + sum p_j b_j@. Probabilities must
-- be normalized to the supplied tolerance and have one entry per block cost.
--
-- >>> readableEntropyBound 1e-12 1 (0.5 :| [0.5]) (3 :| [3])
-- Just 4.0
-- >>> readableEntropyBound 1e-12 1 (1 :| [0]) (3 :| [])
-- Nothing
readableEntropyBound :: Double -> Double -> NonEmpty Double -> NonEmpty Double -> Maybe Double
readableEntropyBound tolerance scale probabilities blockCosts
  | not (finite tolerance) || tolerance < 0 = Nothing
  | not (validCosts scale blockCosts) || scale < 0 = Nothing
  | length probabilities /= length blockCosts = Nothing
  | any (not . finite) probabilities || any (< -tolerance) probabilities = Nothing
  | abs (sum probabilities - 1) > tolerance = Nothing
  | otherwise = Just (scale * shannonEntropy (NE.toList probabilities) + sum (NE.zipWith (*) probabilities blockCosts))

-- | Where the domain zero sits in the codomain basis. 'lawZero' holds only
-- the finite-chart coordinate; 'lawZeroCrossing' records what a 'Nothing'
-- means, and 'zeroCrossing' classifies both consistently.
--
-- 'ExactBottomOutsideFinite' is an exact boundary element, not an unknown
-- test result: the sign convention belongs to the basis. Log-absolute basis
-- puts the coordinate of zero at @-inf@ (log 0 = -inf); valuation-exponent
-- basis puts it at @+inf@. In an extended basis the zero law is total and
-- exact; a finite chart cannot express the bottom, so 'ZeroNormalised'
-- reports 'OutsideFiniteBasis' rather than inventing a finite coordinate.
-- 'UndefinedZeroCoordinate' is the genuine absence of a distinguished zero
-- (reported as 'UndefinedCoordinate' on the 'LawReason' of an 'Inconclusive'
-- check).
data ZeroCrossing
  = FiniteCoordinate
  | ExactBottomOutsideFinite
  | UndefinedZeroCoordinate
  deriving (Eq, Show)

-- | Codomain operations used to state the four spectral laws on @q@.
-- 'lawZero' is the finite-chart coordinate of the multiplicative absorbing
-- zero; 'lawZeroCrossing' says what a 'Nothing' means ('ExactBottomOutsideFinite'
-- for an exact extended-basis bottom, 'UndefinedCoordinate' for a carrier with
-- no distinguished zero). Use 'zeroCrossing' rather than reading the fields
-- separately. The three zeros are distinct objects: the additive identity @0@
-- of a scalar or centre/radius enclosure, the multiplicative absorbing zero
-- ('lawZero', what 'ZeroNormalised' checks), and the bottom of an unbounded
-- join (@-inf@ for log-space prices, which 'Price' lacks in its finite chart
-- so 'lawZero' is 'Nothing' with 'ExactBottomOutsideFinite').
data LawOps q = LawOps
  { lawTensor :: q -> q -> q,
    lawSum :: q -> q -> q,
    lawUnit :: q,
    lawZero :: Maybe q,
    lawZeroCrossing :: ZeroCrossing,
    lawLeq :: q -> q -> Bool,
    lawEq :: q -> q -> Bool
  }

-- | Classify the domain-zero image of a codomain basis. A finite 'lawZero'
-- coordinate is 'FiniteCoordinate'; otherwise the declared 'lawZeroCrossing'
-- applies, with an inconsistent 'FiniteCoordinate' declaration treated
-- conservatively as 'UndefinedZeroCoordinate'.
zeroCrossing :: LawOps q -> ZeroCrossing
zeroCrossing ops = case lawZero ops of
  Just _ -> FiniteCoordinate
  Nothing -> case lawZeroCrossing ops of
    ExactBottomOutsideFinite -> ExactBottomOutsideFinite
    _ -> UndefinedZeroCoordinate

-- | Default codomain operations from numhask's semiring classes and 'Ord'.
semiringLawOps :: (Additive q, Multiplicative q, Ord q) => LawOps q
semiringLawOps =
  LawOps
    { lawTensor = (*),
      lawSum = (+),
      lawUnit = one,
      lawZero = Just zero,
      lawZeroCrossing = FiniteCoordinate,
      lawLeq = (<=),
      lawEq = (==)
    }

-- | A spectral point (monotone multiplicative valuation) on domain @v@ into
-- codomain @q@, carrying its domain tensor/sum/unit/zero operations, its
-- codomain 'LawOps', and the finite family of laws witnessed at construction.
data Spectral v q = Spectral
  { spectralName :: String,
    spectralValue :: v -> q,
    spectralTensor :: v -> v -> v,
    spectralSum :: v -> v -> v,
    spectralUnit :: v,
    spectralZero :: v,
    spectralOps :: LawOps q,
    spectralLaws :: [LawWitness v q]
  }

-- | A named law instance on one supplied value or pair. A list of these is a
-- finite test suite: 'checkLaws' evaluates exactly those instances and proves
-- no universal quantified law (oracle ledger B2). For 'RestrictionMonotone'
-- the pair is @(A, B)@ with the caller's premise that @A@ restricts to @B@
-- (for example built by extracting a submatrix or scaling by a non-expanding
-- factor).
--
-- 'Additive' (a @LawWitness@ data constructor, not numhask's 'Additive' class)
-- checks the strict direct-sum equality @ζ(A ⊕ B) = ζ(A) + ζ(B)@ with
-- 'lawEq' (S2); 'Subadditive' checks only the weak inequality @<=@ (S10).
--
-- 'UnitNormalised' checks the unit equation @ζ(unit) = one@ only.
-- 'ZeroNormalised' checks the zero equation @ζ(zero) = lawZero@ with 'lawEq';
-- when 'lawZero' is 'Nothing' it consults 'zeroCrossing' and returns
-- 'Inconclusive' with 'OutsideFiniteBasis' (exact extended-basis bottom) or
-- 'UndefinedCoordinate' (no distinguished zero), never 'Holds' (S2b).
data LawWitness v q
  = Multiplicative (v, v)
  | Additive (v, v)
  | Subadditive (v, v)
  | RestrictionMonotone (v, v)
  | UnitNormalised
  | ZeroNormalised
  deriving (Eq, Show)

-- | Why a law check could not be decided. 'OutsideFiniteBasis' means the
-- domain zero is an exact extended-basis bottom outside the finite chart
-- (@-inf@ in log-absolute basis, @+inf@ in valuation-exponent basis), not an
-- unknown value; 'UndefinedCoordinate' means the carrier has no distinguished
-- zero at all. Constructor names match @ATG.Reduction@'s reason vocabulary
-- where shared.
data LawReason
  = OutsideFiniteBasis
  | UndefinedCoordinate
  deriving (Eq, Show)

-- | Observed (left-hand side) and target/bound (right-hand side) values from
-- checking a law, plus an optional 'LawReason' when the law could not be
-- decided. 'Multiplicative', 'Additive', 'UnitNormalised' and
-- 'ZeroNormalised' test equality with 'lawEq' (S1, S2); 'Subadditive' and
-- monotone laws test @observed <= expected@ with 'lawLeq' (for restriction,
-- @ζ(B) <= ζ(A)@). In particular, 'Subadditive' never tests the classical
-- direct-sum equality (S2, S10). 'lawReason' is 'Just OutsideFiniteBasis' or
-- 'Just UndefinedCoordinate' only on an 'Inconclusive' 'ZeroNormalised' check.
data LawCheck q = LawCheck
  { lawObserved :: [q],
    lawExpected :: [q],
    lawReason :: Maybe LawReason
  }
  deriving (Eq, Show)

-- | Check one law on a spectral point, returning 'Holds' or 'Refuted' with
-- the observed and expected numbers, or 'Inconclusive' when the law cannot be
-- stated on the codomain (for example 'ZeroNormalised' with
-- @lawZero = Nothing@).
--
-- >>> let noZero = LawOps {lawTensor = (*), lawSum = (+), lawUnit = 1, lawZero = Nothing, lawZeroCrossing = ExactBottomOutsideFinite, lawLeq = (<=), lawEq = (==)} :: LawOps Rational
-- >>> let point = Spectral {spectralName = "no-zero", spectralValue = id, spectralTensor = (*), spectralSum = (+), spectralUnit = 1, spectralZero = 0, spectralOps = noZero, spectralLaws = []}
-- >>> fmap (const ()) (checkLaw point UnitNormalised)
-- Holds ()
-- >>> zeroCrossing noZero
-- ExactBottomOutsideFinite
-- >>> checkLaw point ZeroNormalised
-- Inconclusive (LawCheck {lawObserved = [0 :% 1], lawExpected = [], lawReason = Just OutsideFiniteBasis})
-- >>> let undefinedZero = point {spectralOps = noZero {lawZeroCrossing = UndefinedZeroCoordinate}}
-- >>> checkLaw undefinedZero ZeroNormalised
-- Inconclusive (LawCheck {lawObserved = [0 :% 1], lawExpected = [], lawReason = Just UndefinedCoordinate})
checkLaw :: Spectral v q -> LawWitness v q -> Verdict (LawCheck q)
checkLaw s w = case w of
  Multiplicative (a, b) ->
    let obs = [f (spectralTensor s a b)]
        expVals = [lawTensor ops (f a) (f b)]
     in verdictEq ops (LawCheck obs expVals Nothing)
  Additive (a, b) ->
    let obs = [f (spectralSum s a b)]
        expVals = [lawSum ops (f a) (f b)]
     in verdictEq ops (LawCheck obs expVals Nothing)
  Subadditive (a, b) ->
    let obs = [f (spectralSum s a b)]
        expVals = [lawSum ops (f a) (f b)]
     in verdictLeq ops (LawCheck obs expVals Nothing)
  RestrictionMonotone (a, b) ->
    let obs = [f b]
        expVals = [f a]
     in verdictLeq ops (LawCheck obs expVals Nothing)
  UnitNormalised -> verdictEq ops (LawCheck [f unitVal] [lawUnit ops] Nothing)
  ZeroNormalised -> case lawZero ops of
    Just z -> verdictEq ops (LawCheck [f zeroVal] [z] Nothing)
    Nothing -> case zeroCrossing ops of
      ExactBottomOutsideFinite -> Inconclusive (LawCheck [f zeroVal] [] (Just OutsideFiniteBasis))
      _ -> Inconclusive (LawCheck [f zeroVal] [] (Just UndefinedCoordinate))
  where
    f = spectralValue s
    ops = spectralOps s
    unitVal = spectralUnit s
    zeroVal = spectralZero s
    verdictEq ops' check = if allEq ops' (lawObserved check) (lawExpected check) then Holds check else Refuted check
    verdictLeq ops' check = if allLeq ops' (lawObserved check) (lawExpected check) then Holds check else Refuted check

allEq :: LawOps q -> [q] -> [q] -> Bool
allEq ops xs ys = case (xs, ys) of
  ([], []) -> True
  (x : xrest, y : yrest) -> lawEq ops x y && allEq ops xrest yrest
  _ -> False

allLeq :: LawOps q -> [q] -> [q] -> Bool
allLeq ops xs ys = case (xs, ys) of
  ([], []) -> True
  (x : xrest, y : yrest) -> lawLeq ops x y && allLeq ops xrest yrest
  _ -> False

-- | Check every law in 'spectralLaws', pairing each law with its verdict.
checkLaws :: Spectral v q -> [(LawWitness v q, Verdict (LawCheck q))]
checkLaws s = fmap (\w -> (w, checkLaw s w)) (spectralLaws s)

-- | 'Verdict' summary of 'checkLaws': 'Holds' with all checked laws when every
-- law holds, otherwise 'Refuted' with the failing witnesses.
lawsVerdict :: Spectral v q -> Verdict [LawWitness v q]
lawsVerdict s = case [w | (w, v) <- checkLaws s, not (isHolds v)] of
  [] -> Holds (spectralLaws s)
  failed -> Refuted failed

-- | 'lawsHold' holds on every built-in valuation and fails on a tampered one.
--
-- >>> lawsHold matrixRankPoint && lawsHold archimedeanAbsolutePoint
-- True
-- >>> lawsHold matrixRankPoint {spectralValue = \m -> 2 * spectralValue matrixRankPoint m}
-- False
lawsHold :: Spectral v q -> Bool
lawsHold = isHolds . lawsVerdict

-- | Rectangular matrix with a runtime shape and exact rational entries.
type RationalMatrix = A.Array Rational

matrixDimensions :: A.Array a -> Maybe (Int, Int)
matrixDimensions m
  | A.rank m == 2 && A.validate m = Just (S.getDim 0 (A.shape m), S.getDim 1 (A.shape m))
  | otherwise = Nothing

theDimensions :: A.Array a -> (Int, Int)
theDimensions = fromMaybe (error "ATG.Spectral: expected a valid matrix") . matrixDimensions

-- | Kronecker product of two rational matrices.
--
-- >>> kronecker (A.array [1,2] [1,2]) (A.array [1,2] [0,3]) == A.array [1,4] [0,3,0,6]
-- True
kronecker :: RationalMatrix -> RationalMatrix -> RationalMatrix
kronecker a b = A.tabulate [rowsA * rowsB, columnsA * columnsB] entry
  where
    (rowsA, columnsA) = theDimensions a
    (rowsB, columnsB) = theDimensions b
    entry [row, column] = (a `A.index` [row `P.div` rowsB, column `P.div` columnsB]) * (b `A.index` [row `P.mod` rowsB, column `P.mod` columnsB])
    entry _ = error "kronecker: non-matrix index"

-- | Block-diagonal direct sum @A ⊕ B@ of two rational matrices.
--
-- >>> matrixDirectSum (A.array [1,2] [1,2]) (A.array [1,1] [3]) == A.array [2,3] [1,2,0,0,0,3]
-- True
matrixDirectSum :: RationalMatrix -> RationalMatrix -> RationalMatrix
matrixDirectSum a b = A.tabulate [rowsA + rowsB, columnsA + columnsB] entry
  where
    (rowsA, columnsA) = theDimensions a
    (rowsB, columnsB) = theDimensions b
    entry [row, column]
      | row < rowsA && column < columnsA = a `A.index` [row, column]
      | row >= rowsA && column >= columnsA = b `A.index` [row - rowsA, column - columnsA]
      | otherwise = zero
    entry _ = error "matrixDirectSum: non-matrix index"

-- | Submatrix restriction by row and column index lists. Out-of-range indices
-- contribute zero; spectral witnesses use valid indices so @B@ is literally a
-- submatrix (linear restriction) of @A@.
--
-- >>> matrixSubmatrix [0,2] [0,1] (A.array [3,3] [1,0,2,0,1,0,2,0,4]) == A.array [2,2] [1,0,2,0]
-- True
matrixSubmatrix :: [Int] -> [Int] -> RationalMatrix -> RationalMatrix
matrixSubmatrix rows columns m = A.tabulate [length rows, length columns] entry
  where
    entry [row, column] = fromMaybe zero (m A.!? [rows !! row, columns !! column])
    entry _ = error "matrixSubmatrix: non-matrix index"

matrixRankValue :: RationalMatrix -> Rational
matrixRankValue m = maybe zero fromIntegral (rationalRank m)

-- | Matrix rank as an exact rational valuation on rectangular matrices, with
-- finite matrix/gauge witnesses (oracle ledger S6). Its tensor identity is
-- witnessed on named Kronecker products (S1); direct sums have two strict
-- @Additive@ equality witnesses on distinct block sizes and values (S2), plus
-- a retained 'Subadditive' witness for the weak interface (S10). Submatrix
-- restriction and the one-by-one unit/zero matrices supply the remaining
-- finite checks ('UnitNormalised', 'ZeroNormalised'). The additive subclass is
-- a finite witness family on these pairs, not a universal classical additive
-- law.
--
-- Exact named witnesses for the tensor and direct-sum identities:
--
-- >>> let a = A.array [2,2] [1,2,2,4] :: RationalMatrix
-- >>> let b = A.array [2,2] [1,0,0,3] :: RationalMatrix
-- >>> spectralValue matrixRankPoint (kronecker a b) == spectralValue matrixRankPoint a * spectralValue matrixRankPoint b
-- True
-- >>> spectralValue matrixRankPoint (matrixDirectSum a b) == spectralValue matrixRankPoint a + spectralValue matrixRankPoint b
-- True
-- >>> let c = A.array [2,2] [1,0,0,2] :: RationalMatrix
-- >>> let d = A.array [3,3] [1,0,0,0,1,0,0,0,1] :: RationalMatrix
-- >>> fmap (const ()) (checkLaw matrixRankPoint (Additive (c, d)))
-- Holds ()
-- >>> spectralValue matrixRankPoint (matrixDirectSum c d)
-- 5 :% 1
-- >>> fmap (const ()) (checkLaw matrixRankPoint (Additive (c, A.array [1,2] [2,1])))
-- Holds ()
-- >>> fmap (const ()) (checkLaw archimedeanAbsolutePoint (Additive (1, -1)))
-- Refuted ()
-- >>> fmap (isRefuted . (\p -> checkLaw p (Additive (1, 1)))) (pAdicAbsolutePoint 3)
-- Just True
--
-- The unequal ranks make non-lawful mutants fail rather than merely passing a
-- zero-rank or vacuous case. Doubling breaks multiplicativity; squaring rank
-- preserves it but breaks direct-sum additivity:
--
-- >>> let doubled = matrixRankPoint {spectralValue = \m -> 2 * spectralValue matrixRankPoint m}
-- >>> spectralValue doubled (kronecker a b) == spectralValue doubled a * spectralValue doubled b
-- False
-- >>> let squared = matrixRankPoint {spectralValue = \m -> let r = spectralValue matrixRankPoint m in r * r}
-- >>> spectralValue squared (matrixDirectSum a b) == spectralValue squared a + spectralValue squared b
-- False
--
-- A submatrix gives an exact restriction witness. Reversing the comparison is
-- the counterexample that a monotone check must reject:
--
-- >>> let source = A.array [3,3] [1,0,2,0,1,0,2,0,4] :: RationalMatrix
-- >>> let target = matrixSubmatrix [0] [0] source
-- >>> spectralValue matrixRankPoint target <= spectralValue matrixRankPoint source
-- True
-- >>> spectralValue matrixRankPoint source <= spectralValue matrixRankPoint target
-- False
-- >>> (spectralValue matrixRankPoint (spectralUnit matrixRankPoint), spectralValue matrixRankPoint (spectralZero matrixRankPoint))
-- (1 :% 1,0 :% 1)
-- >>> spectralValue (matrixRankPoint {spectralValue = \m -> spectralValue matrixRankPoint m + 1}) (spectralZero matrixRankPoint) == 0
-- False
matrixRankPoint :: Spectral RationalMatrix Rational
matrixRankPoint =
  Spectral
    { spectralName = "matrix-rank",
      spectralValue = matrixRankValue,
      spectralTensor = kronecker,
      spectralSum = matrixDirectSum,
      spectralUnit = A.array [1, 1] [one],
      spectralZero = A.array [1, 1] [zero],
      spectralOps = semiringLawOps,
      spectralLaws =
        [ Multiplicative (A.array [2, 2] [1, 2, 2, 4], A.array [2, 2] [1, 0, 0, 3]),
          Multiplicative (fullTwo, invertibleThree),
          Additive (fullTwo, invertibleThree),
          Additive (fullTwo, A.array [1, 2] [2, 1]),
          Subadditive (fullTwo, A.array [1, 2] [2, 1]),
          RestrictionMonotone (restrictedSource, matrixSubmatrix [0, 2] [0, 1] restrictedSource),
          UnitNormalised,
          ZeroNormalised
        ]
    }
  where
    fullTwo = A.array [2, 2] [1, 0, 0, 2]
    invertibleThree = A.array [3, 3] [1, 1, 0, 0, 1, 1, 1, 0, 1]
    restrictedSource = A.array [3, 3] [1, 0, 2, 0, 1, 0, 2, 0, 4]

-- | Archimedean absolute value @|x|@ on rationals as an exact weak scalar
-- valuation, with restriction witnesses given by scaling by @1/2@. Its domain
-- is the scalar-field semiring with ordinary addition, not tensors (oracle
-- ledger S7, A6, B1). It is a finite certificate-checking example, not a
-- tensor spectral point or part of a cross-domain duality.
--
-- >>> lawsHold archimedeanAbsolutePoint
-- True
-- >>> spectralValue archimedeanAbsolutePoint (2 / 3) * spectralValue archimedeanAbsolutePoint (-(3 / 5)) == spectralValue archimedeanAbsolutePoint ((2 / 3) * (-(3 / 5)))
-- True
-- >>> spectralValue (archimedeanAbsolutePoint {spectralValue = \x -> abs x + 1}) 0 == 0
-- False
archimedeanAbsolutePoint :: Spectral Rational Rational
archimedeanAbsolutePoint = absoluteSpectral "archimedean-absolute" abs (1 / 2)

-- | p-adic absolute value @|x|_p@ on rationals as an exact weak scalar
-- valuation, with restriction witnesses given by multiplication by the prime
-- (which has p-adic absolute value @1/p@). 'Nothing' for non-prime modulus.
-- Like the archimedean constructor, this is a scalar-domain finite certificate
-- check (oracle ledger S7, A6, B1), not a tensor spectral point.
--
-- >>> fmap lawsHold (pAdicAbsolutePoint 3)
-- Just True
-- >>> isNothing (pAdicAbsolutePoint 6)
-- True
pAdicAbsolutePoint :: Integer -> Maybe (Spectral Rational Rational)
pAdicAbsolutePoint p
  | not prime = Nothing
  | otherwise = Just (absoluteSpectral ("p-adic-absolute-" <> P.show p) (\x -> fromMaybe zero (pAdicAbsolute p x)) (fromInteger p))
  where
    prime = case primeExponents p of
      [(factor, 1)] -> factor == p
      _ -> False

absoluteSpectral :: String -> (Rational -> Rational) -> Rational -> Spectral Rational Rational
absoluteSpectral name value scale =
  Spectral
    { spectralName = name,
      spectralValue = value,
      spectralTensor = (*),
      spectralSum = (+),
      spectralUnit = one,
      spectralZero = zero,
      spectralOps = semiringLawOps,
      spectralLaws =
        [ Multiplicative (a, b) | (a, b) <- pairs
        ]
          <> [ Subadditive (a, b) | (a, b) <- pairs
             ]
          <> [ RestrictionMonotone (a, scale * a) | a <- [1 / 2, -3, 7 / 3]
             ]
          <> [UnitNormalised, ZeroNormalised]
    }
  where
    pairs = [(2 / 3, -(3 / 5)), (9 / 4, 8 / 27), (-(5 / 2), 5 / 2)]

-- | Caller-supplied linear restriction witness at a cut: multipliers @(U, V)@
-- claiming @U * supplyFlat * V == targetFlat@. 'decide' checks the supplied
-- witness verifier before constructing 'Holds'.
data RestrictionWitness = RestrictionWitness
  { witnessCut :: Cut,
    witnessLeft :: RationalMatrix,
    witnessRight :: RationalMatrix
  }
  deriving (Eq, Show)

-- | A restriction claim @S ↝ T@: supply tensor @S@ is claimed to restrict to
-- target tensor @T@, optionally backed by cut-flattening witnesses in
-- 'claimWitnesses'. Monotonicity requires @ζ(S) >= ζ(T)@ at every spectral
-- point, so one point with @ζ(T) > ζ(S)@ refutes the claim (oracle ledger S5).
data Claim t = Claim
  { claimName :: String,
    claimSupply :: t,
    claimTarget :: t,
    claimWitnesses :: [RestrictionWitness]
  }
  deriving (Eq, Show)

-- | Payload of a verdict from 'decide': either a spectral point's supply and
-- target values at a cut, or a cut that could not observe the tensors.
data CutClaim q
  = CutObserved Cut String q q
  | CutUnobservable Cut
  deriving (Eq, Show)

-- | Enumerate cuts and spectral points on a claim @S ↝ T@ and return ranked
-- verdicts (oracle ledger S5): 'Refuted' spectral obstructions first, then
-- 'Holds' backed by a caller-verified restriction witness, then 'Inconclusive'
-- (no witness, a rejected witness, or an unsplittable cut). The observation
-- and witness functions determine the value type, so non-matrix spectral
-- points use the same driver.
--
-- >>> let supply = A.array [2,2] [1,1,1,1] :: RationalMatrix
-- >>> let target = A.array [2,2] [1,0,0,1] :: RationalMatrix
-- >>> fmap (fmap (const ())) (decide (\_ m -> Just m) witnessVerifies [cut [0]] [matrixRankPoint] (Claim "rank obstruction" supply target []))
-- [Refuted ()]
-- >>> fmap (fmap (const ())) (decide (\_ m -> Just m) witnessVerifies [cut [0]] [matrixRankPoint] (Claim "rank consistent" target supply []))
-- [Inconclusive ()]
-- >>> let witness = RestrictionWitness (cut [0]) (A.array [1,2] [1,0]) (A.array [2,1] [1,0])
-- >>> fmap (fmap (const ())) (decide (\_ m -> Just m) witnessVerifies [cut [0]] [matrixRankPoint] (Claim "verified restriction" (A.array [2,2] [1,0,0,1]) (A.array [1,1] [1]) [witness]))
-- [Holds ()]
-- >>> fmap (fmap (const ())) (decide (\_ x -> Just x) (\_ _ _ -> False) [cut [0]] [archimedeanAbsolutePoint] (Claim "scalar obstruction" (1 :: Rational) 4 []))
-- [Refuted ()]
decide ::
  (Cut -> t -> Maybe v) ->
  (RestrictionWitness -> v -> v -> Bool) ->
  [Cut] ->
  [Spectral v q] ->
  Claim t ->
  [Verdict (CutClaim q)]
decide observe verifyWitness cuts points claim = sortOnPriority (concatMap perCut cuts)
  where
    perCut c = fmap (perPoint c) points
    perPoint c sp = case (observe c (claimSupply claim), observe c (claimTarget claim)) of
      (Just supplyValue, Just targetValue) ->
        let zs = spectralValue sp supplyValue
            zt = spectralValue sp targetValue
            payload = CutObserved c (spectralName sp) zs zt
            witnessed = any (\w -> witnessCut w == c && verifyWitness w supplyValue targetValue) (claimWitnesses claim)
         in if not (lawLeq (spectralOps sp) zt zs)
              then Refuted payload
              else if witnessed then Holds payload else Inconclusive payload
      _ -> Inconclusive (CutUnobservable c)
    sortOnPriority = sortOn priority
    priority (Refuted _) = 0 :: Int
    priority (Holds _) = 1
    priority (Inconclusive _) = 2

-- | Verify a matrix restriction witness by exact dynamic-array multiplication.
witnessVerifies :: RestrictionWitness -> RationalMatrix -> RationalMatrix -> Bool
witnessVerifies w supplyMat targetMat = case matMulMaybe (witnessLeft w) supplyMat >>= \us -> matMulMaybe us (witnessRight w) of
  Just productMat -> productMat == targetMat
  Nothing -> False

matMulMaybe :: RationalMatrix -> RationalMatrix -> Maybe RationalMatrix
matMulMaybe a b = do
  (rowsA, inner) <- matrixDimensions a
  (rowsB, _columnsB) <- matrixDimensions b
  if rowsA == 0 || inner == 0 || rowsB == 0 || inner /= rowsB
    then Nothing
    else Just (A.mult a b)

-- | Maximum of valuations over the supplied finite list (oracle ledger S8,
-- B3). When every supplied point obeys the required spectral laws, this finite
-- maximum gives a lower bound. It is not a search over the full spectrum and
-- computes neither the full @Q~(a) = min ζ(a)@ nor @R~(a) = max ζ(a)@
-- duality formula.
--
-- At @1/9@, the archimedean value is @1/9@ and the 3-adic value is @9@, so the
-- two-point maximum is exact and order-independent:
--
-- >>> let Just p3 = pAdicAbsolutePoint 3
-- >>> priceSup [archimedeanAbsolutePoint, p3] (1 / 9 :: Rational)
-- Just (9 :% 1)
-- >>> priceSup [p3, archimedeanAbsolutePoint] (1 / 9 :: Rational)
-- Just (9 :% 1)
-- >>> priceSup [archimedeanAbsolutePoint] (1 / 9 :: Rational) == Just 9
-- False
-- >>> priceSup ([] :: [Spectral Rational Rational]) (1 :: Rational)
-- Nothing
--
-- The omitted-p3 counterexample is precisely why the finite result must not
-- be described as a full-spectrum supremum.
priceSup :: (Ord q) => [Spectral v q] -> v -> Maybe q
priceSup points v = case fmap (\s -> spectralValue s v) points of
  [] -> Nothing
  x : xs -> Just (foldl max x xs)
