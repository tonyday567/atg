-- | Finite reduction and check kinds for cross-domain certificate spines.
--
-- This module is the typed spine from loom/atg-bridge.md: a reduction maps a
-- source claim to a finite check target, the check result is tagged by its
-- strength ('Exact', 'Bounded' or 'Inexact'), and the reduction's two
-- one-sided lifts state which verdicts can travel back to the source. This is
-- finite certificate checking, not a claim that scalar absolute values and
-- matrix rank are one spectral duality.
--
-- Three regimes stay apart in the type:
--
-- * 'Exact' checks use exact arithmetic and return a 'Verdict' payload.
-- * 'Bounded' checks run on rigorous 'Ball' 'Rational' enclosures; a tolerance
--   is a radius and membership/containment is checked by 'memberBall' or
--   'containsBall', never by putting non-transitive equality into @lawEq@.
-- * 'Inexact' checks wrap a 'Probe', which is opaque: it has no selector and
--   no verdict accessor. A 'Probe' is evidence about tested samples, never a
--   certificate. The only strengthening path is 'exhaustiveCheck' over a
--   supplied finite cover.
--
-- Composing check strengths takes the maximum ('weaken'), so
-- @Exact < Bounded < Inexact@ and the weakest check wins. An unavailable
-- premise is an 'Inconclusive' with a 'ReductionReason'; an unlifted verdict
-- becomes @LiftedInconclusive payload Unlifted@ rather than a fabricated
-- source verdict.
module ATG.Reduction
  ( CheckKind (..),
    weaken,
    CheckResult (..),
    Probe,
    probeHolds,
    probeRefuted,
    probeInconclusive,
    exhaustiveCheck,
    Reduction (..),
    ReductionReason (..),
    LiftedVerdict (..),
    LiftableCheckKind (liftVerdict),
    runReduction,
    BallPair (..),
    BallMembership (..),
    BallReciprocal (..),
    checkExceeds,
    checkAtLeast,
    checkMember,
    checkContains,
    checkReciprocal,
    LogBasis (..),
    logBasisZero,
    logBasisFinite,
    logBasisIsZero,
    LogBasisCarrier (..),
    fromLogBasis,
    LogBasisCrossing (..),
    crossLogBasis,
  )
where

import ATG.Verdict (Verdict (..))
import NumHask.Data.Positive (unPositive)
import NumHask.Prelude hiding (reduce)
import NumHask.Space.Ball
import Prelude qualified as P

-- $setup
-- >>> :m -Prelude
-- >>> :set -XRebindableSyntax
-- >>> import NumHask.Prelude
-- >>> import NumHask.Space.Ball
-- >>> import NumHask.Data.Positive (maybePositive)
-- >>> import ATG.Reduction
-- >>> import ATG.Verdict

-- | Strength of a finite check. The derived 'Ord' is the composition order:
-- @Exact < Bounded < Inexact@.
data CheckKind = Exact | Bounded | Inexact
  deriving (Eq, Ord, Show)

-- | Compose two check strengths; the weakest (maximum) wins.
--
-- >>> weaken Exact Bounded
-- Bounded
-- >>> weaken Inexact Bounded
-- Inexact
-- >>> weaken Exact Exact
-- Exact
weaken :: CheckKind -> CheckKind -> CheckKind
weaken = max

-- | Result of checking a reduced target, indexed by the check kind.
--
-- 'Exact' and 'Bounded' carry a 'Verdict' payload; 'Inexact' carries an opaque
-- 'Probe' instead, so an inexact sample cannot be mistaken for a proof.
data CheckResult (k :: CheckKind) payload where
  ExactCheck :: Verdict payload -> CheckResult 'Exact payload
  BoundedCheck :: Verdict payload -> CheckResult 'Bounded payload
  InexactCheck :: Probe payload -> CheckResult 'Inexact payload

instance (Show payload) => Show (CheckResult k payload) where
  show (ExactCheck verdict) = "ExactCheck (" P.++ P.show verdict P.++ ")"
  show (BoundedCheck verdict) = "BoundedCheck (" P.++ P.show verdict P.++ ")"
  show (InexactCheck probe) = "InexactCheck (" P.++ P.show probe P.++ ")"

-- | Opaque short-sample evidence. There is no exported constructor, selector or
-- verdict accessor: the only ways in are the smart builders, the only way to
-- strengthen to 'Exact' is 'exhaustiveCheck', and 'Show' reports for humans.
newtype Probe a = Probe (Verdict a)

instance (Show a) => Show (Probe a) where
  show (Probe verdict) = "Probe (" P.++ P.show verdict P.++ ")"

instance (Eq a) => Eq (Probe a) where
  Probe left == Probe right = left == right

-- | A probe that observed a passing sample.
--
-- >>> show (probeHolds (2 :: Int))
-- "Probe (Holds 2)"
probeHolds :: a -> Probe a
probeHolds = Probe . Holds

-- | A probe that observed a failing sample.
--
-- >>> show (probeRefuted (2 :: Int))
-- "Probe (Refuted 2)"
probeRefuted :: a -> Probe a
probeRefuted = Probe . Refuted

-- | A probe whose samples did not settle the claim.
--
-- >>> show (probeInconclusive (2 :: Int))
-- "Probe (Inconclusive 2)"
probeInconclusive :: a -> Probe a
probeInconclusive = Probe . Inconclusive

-- | Exhaustive finite cover: the only promotion from sample 'Probe' evidence to
-- an 'Exact' check. Every element of the supplied finite domain is tested; if
-- any element refutes, the exact result is 'Refuted' with the refuting
-- payloads, else if any is unsettled it is 'Inconclusive', else all are
-- 'Holds'. An empty supplied domain is 'Inconclusive' rather than a vacuous
-- certificate.
--
-- >>> let exactEven x = if even x then probeHolds x else probeRefuted x
-- >>> exhaustiveCheck [2, 4] exactEven
-- ExactCheck (Holds [2,4])
-- >>> exhaustiveCheck [2, 3] exactEven
-- ExactCheck (Refuted [3])
-- >>> exhaustiveCheck ([] :: [Int]) exactEven
-- ExactCheck (Inconclusive [])
exhaustiveCheck :: [c] -> (c -> Probe payload) -> CheckResult 'Exact [payload]
exhaustiveCheck domain sampleCheck
  | P.null outcomes = ExactCheck (Inconclusive [])
  | P.not (P.null refutedPayloads) = ExactCheck (Refuted refutedPayloads)
  | P.not (P.null inconclusivePayloads) = ExactCheck (Inconclusive inconclusivePayloads)
  | otherwise = ExactCheck (Holds holdsPayloads)
  where
    outcomes = P.map unwrap (P.map sampleCheck domain)
    unwrap (Probe verdict) = verdict
    refutedPayloads = [payload | Refuted payload <- outcomes]
    inconclusivePayloads = [payload | Inconclusive payload <- outcomes]
    holdsPayloads = [payload | Holds payload <- outcomes]

-- | A reduction from source claim or input @c@ to a finite check target @b@.
-- The lifts are the explicit soundness edges: 'liftHolds' says which source
-- claim a certificate on the target supports, and 'liftRefuted' says which
-- source claim a counterexample on the target refutes. Either may be empty
-- ('Nothing'), making one-sided reductions visible in the type rather than in
-- a comment.
data Reduction (k :: CheckKind) c b payload = Reduction
  { reductionName :: String,
    reduce :: c -> b,
    check :: b -> CheckResult k payload,
    liftHolds :: payload -> Maybe c,
    liftRefuted :: payload -> Maybe c
  }

-- | Why a reduced verdict did not lift back to the source. The zero-crossing
-- constructors match 'ATG.Spectral.LawReason' ('OutsideFiniteBasis',
-- 'UndefinedCoordinate') and 'ATG.Spectral.ZeroCrossing': 'Unlifted' means the
-- reduction declared no source edge, 'OutsideFiniteBasis' means a boundary
-- element (for example a log-basis bottom) is deliberately outside the finite
-- chart, 'UndefinedCoordinate' means the domain has no distinguished zero
-- coordinate at all, 'PremiseUnavailable' means an input premise was not
-- supplied, and 'CheckInconclusive' means the reduced check itself did not
-- decide.
data ReductionReason
  = Unlifted
  | OutsideFiniteBasis
  | UndefinedCoordinate
  | PremiseUnavailable
  | CheckInconclusive
  deriving (Eq, Show)

-- | A verdict after lifting through a 'Reduction'.
data LiftedVerdict c payload
  = LiftedHolds c payload
  | LiftedRefuted c payload
  | LiftedInconclusive payload ReductionReason
  deriving (Eq, Show)

-- | Kinds whose reduced check carries a 'Verdict' that can be lifted. 'Inexact'
-- has no instance: a 'Probe' cannot reach a source verdict at all.
class LiftableCheckKind (k :: CheckKind) where
  -- | Lift a target verdict through the reduction's declared soundness edges.
  -- An unlifted 'Holds' or 'Refuted' degrades to 'Inconclusive' carrying
  -- 'Unlifted'; a reduced check that was itself 'Inconclusive' stays
  -- 'Inconclusive' with 'CheckInconclusive'.
  --
  -- >>> let toy = Reduction "parity" even (\_ -> ExactCheck (Holds "ok")) (const (Just (2 :: Int))) (const Nothing)
  -- >>> liftVerdict toy (Holds "ok")
  -- LiftedHolds 2 "ok"
  -- >>> liftVerdict toy (Refuted "no")
  -- LiftedInconclusive "no" Unlifted
  liftVerdict :: Reduction k c b payload -> Verdict payload -> LiftedVerdict c payload

instance LiftableCheckKind 'Exact where
  liftVerdict = liftVerdictAny

instance LiftableCheckKind 'Bounded where
  liftVerdict = liftVerdictAny

liftVerdictAny :: Reduction k c b payload -> Verdict payload -> LiftedVerdict c payload
liftVerdictAny reduction verdict = case verdict of
  Holds payload -> case liftHolds reduction payload of
    Just claim -> LiftedHolds claim payload
    Nothing -> LiftedInconclusive payload Unlifted
  Refuted payload -> case liftRefuted reduction payload of
    Just claim -> LiftedRefuted claim payload
    Nothing -> LiftedInconclusive payload Unlifted
  Inconclusive payload -> LiftedInconclusive payload CheckInconclusive

-- | Reduce the source claim and run the target check.
runReduction :: Reduction k c b payload -> c -> CheckResult k payload
runReduction reduction = check reduction . reduce reduction

-- | A pair of rigorous rational enclosures, reported by both intervals so a
-- pair sorted by 'fromEndpoints' normalisation stays visible in the verdict.
data BallPair = BallPair
  { ballLeft :: Ball Rational,
    ballRight :: Ball Rational
  }
  deriving (Eq)

instance Show BallPair where
  show (BallPair left right) =
    "BallPair {left = "
      P.++ showInterval left
      P.++ ", right = "
      P.++ showInterval right
      P.++ "}"

-- | A point-versus-enclosure tolerance check payload. The enclosure radius is
-- the tolerance; the payload names the point, interval and radius.
data BallMembership = BallMembership
  { membershipPoint :: Rational,
    membershipBall :: Ball Rational
  }
  deriving (Eq)

instance Show BallMembership where
  show (BallMembership point interval) =
    "BallMembership {point = "
      P.++ P.show point
      P.++ ", interval = "
      P.++ showInterval interval
      P.++ ", radius = "
      P.++ P.show (unPositive (radius interval))
      P.++ "}"

showInterval :: Ball Rational -> P.String
showInterval interval =
  "["
    P.++ P.show (lowerBall interval)
    P.++ ","
    P.++ P.show (upperBall interval)
    P.++ "]"

-- | Strict enclosure inequality @lhs > rhs@. 'Holds' only when every point of
-- @lhs@ exceeds every point of @rhs@ (@lhsLo > rhsHi@); 'Refuted' symmetrically
-- when @rhsLo > lhsHi@; touching endpoints or overlap are 'Inconclusive'.
--
-- >>> checkExceeds (fromEndpoints 2 3) (exactBall 1) == Holds (BallPair (fromEndpoints 2 3) (exactBall 1))
-- True
-- >>> let touching = checkExceeds (exactBall 1) (exactBall 1)
-- >>> fmap (const ()) touching
-- Inconclusive ()
-- >>> let reversed = checkExceeds (exactBall 2) (exactBall 1)
-- >>> fmap (const ()) reversed
-- Holds ()
checkExceeds :: Ball Rational -> Ball Rational -> Verdict BallPair
checkExceeds lhs rhs
  | lowerBall lhs > upperBall rhs = Holds pair
  | lowerBall rhs > upperBall lhs = Refuted pair
  | otherwise = Inconclusive pair
  where
    pair = BallPair lhs rhs

-- | Non-strict enclosure inequality @lhs >= rhs@. 'Holds' when @lhsLo >= rhsHi@
-- including touching endpoints; 'Refuted' when @rhsLo > lhsHi@ strictly;
-- overlap is 'Inconclusive'.
--
-- >>> let touching = checkAtLeast (exactBall 1) (exactBall 1)
-- >>> fmap (const ()) touching
-- Holds ()
-- >>> let overlap = checkAtLeast (fromEndpoints 0 2) (exactBall 1)
-- >>> fmap (const ()) overlap
-- Inconclusive ()
checkAtLeast :: Ball Rational -> Ball Rational -> Verdict BallPair
checkAtLeast lhs rhs
  | lowerBall lhs >= upperBall rhs = Holds pair
  | lowerBall rhs > upperBall lhs = Refuted pair
  | otherwise = Inconclusive pair
  where
    pair = BallPair lhs rhs

-- | Tolerance membership: is the point inside the radius-stated ball? This
-- uses inclusive 'memberBall'; the radius in the payload is the tolerance, not
-- an equality law.
--
-- >>> fmap (const ()) (checkMember (1 / 2) (fromEndpoints 0 1))
-- Holds ()
-- >>> fmap (const ()) (checkMember (3 / 2) (fromEndpoints 0 1))
-- Refuted ()
checkMember :: Rational -> Ball Rational -> Verdict BallMembership
checkMember point interval
  | memberBall point interval = Holds payload
  | otherwise = Refuted payload
  where
    payload = BallMembership point interval

-- | Reciprocal-of-enclosure payload. When the band contains zero the
-- reciprocal premise is unavailable, so the verdict is 'Inconclusive' with
-- 'PremiseUnavailable' rather than a weaker 'Holds'.
data BallReciprocal = BallReciprocal
  { reciprocalInput :: Ball Rational,
    reciprocalOutput :: Maybe (Ball Rational),
    reciprocalReason :: Maybe ReductionReason
  }
  deriving (Eq, Show)

-- | Reciprocate a rigorous enclosure. 'recipBall' returns 'Nothing' when zero
-- lies in the band; that unavailable premise is 'Inconclusive' with
-- 'PremiseUnavailable', never a 'Holds' about a weakened statement.
--
-- >>> fmap reciprocalReason (checkReciprocal (fromEndpoints 1 2))
-- Holds Nothing
-- >>> fmap reciprocalReason (checkReciprocal (fromEndpoints (-1) 1))
-- Inconclusive (Just PremiseUnavailable)
checkReciprocal :: Ball Rational -> Verdict BallReciprocal
checkReciprocal interval = case recipBall interval of
  Just output -> Holds (BallReciprocal interval (Just output) Nothing)
  Nothing -> Inconclusive (BallReciprocal interval Nothing (Just PremiseUnavailable))

-- | Extended log-basis values: a finite log coordinate or the exact bottom
-- coordinate of zero. Zero-normalisation is total and exact in this basis.
data LogBasis q = BottomLog | FiniteLog q
  deriving (Eq, Show)

-- | The exact coordinate of zero in the extended log basis.
logBasisZero :: LogBasis q
logBasisZero = BottomLog

-- | Embed a finite log coordinate.
logBasisFinite :: q -> LogBasis q
logBasisFinite = FiniteLog

-- | Total zero-normalisation in the extended basis: true only at bottom.
--
-- >>> logBasisIsZero logBasisZero
-- True
-- >>> logBasisIsZero (logBasisFinite (0 :: Rational))
-- False
logBasisIsZero :: LogBasis q -> Bool
logBasisIsZero BottomLog = True
logBasisIsZero (FiniteLog _) = False

-- | Carriers whose finite log coordinates cross back to finite values. A
-- 'Double' crossing rejects NaN and infinities as well as bottom so an
-- inexact basis cannot quietly manufacture a numeric verdict.
class LogBasisCarrier q where
  finiteLogCoordinate :: q -> Maybe q

instance LogBasisCarrier Rational where
  finiteLogCoordinate = Just

instance LogBasisCarrier Double where
  finiteLogCoordinate value
    | P.isNaN value || P.isInfinite value = Nothing
    | otherwise = Just value

-- | Cross from the extended log basis back to finite values; 'Nothing' at
-- bottom (and for invalid floating coordinates).
--
-- >>> fromLogBasis (logBasisFinite (3 :: Rational))
-- Just (3 :% 1)
-- >>> fromLogBasis (logBasisZero :: LogBasis Rational)
-- Nothing
-- >>> fromLogBasis (logBasisFinite (0 / 0 :: Double))
-- Nothing
fromLogBasis :: (LogBasisCarrier q) => LogBasis q -> Maybe q
fromLogBasis BottomLog = Nothing
fromLogBasis (FiniteLog value) = finiteLogCoordinate value

-- | Payload for a log-basis crossing check, carrying the input, output and,
-- when unmapped, the reason.
data LogBasisCrossing q = LogBasisCrossing
  { logBasisInput :: LogBasis q,
    logBasisOutput :: Maybe q,
    logBasisReason :: Maybe ReductionReason
  }
  deriving (Eq, Show)

-- | Cross an extended log-basis value to finite values as a verdict. A bottom
-- (or invalid floating) crossing is 'Inconclusive' with 'OutsideFiniteBasis',
-- distinct from an arithmetic 'Refuted' and from 'UndefinedCoordinate'.
--
-- >>> fmap logBasisReason (crossLogBasis (logBasisFinite (3 :: Rational)))
-- Holds Nothing
-- >>> fmap logBasisReason (crossLogBasis (logBasisZero :: LogBasis Rational))
-- Inconclusive (Just OutsideFiniteBasis)
crossLogBasis :: (LogBasisCarrier q) => LogBasis q -> Verdict (LogBasisCrossing q)
crossLogBasis basis = case fromLogBasis basis of
  Just value -> Holds (LogBasisCrossing basis (Just value) Nothing)
  Nothing -> Inconclusive (LogBasisCrossing basis Nothing (Just OutsideFiniteBasis))

-- | Enclosure containment: does the outer tolerance band contain the inner
-- enclosure? This uses inclusive 'containsBall' and keeps both intervals in the
-- payload.
--
-- >>> fmap (const ()) (checkContains (fromEndpoints 0 2) (fromEndpoints 1 3))
-- Refuted ()
-- >>> fmap (const ()) (checkContains (fromEndpoints 0 3) (fromEndpoints 1 2))
-- Holds ()
checkContains :: Ball Rational -> Ball Rational -> Verdict BallPair
checkContains outer inner
  | containsBall outer inner = Holds pair
  | otherwise = Refuted pair
  where
    pair = BallPair outer inner
