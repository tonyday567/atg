{-# LANGUAGE RebindableSyntax #-}

-- | Certified channel steps on circuits' 'Step': the certificate ledger
-- ('Cert' = exact log-price 'Price') rides in the channel lane alongside body
-- state, and the interface lane carries the data.
--
-- Three different claims must not be conflated (oracle ledger B5).
-- 'invariantAt' checks equality of spectral values for an invertible local
-- basis change at one fixed cut. 'observeDelta' returns only the before/after
-- observation pair, including when a step moves value between cuts. A
-- non-invertible restriction instead has the one-sided monotonicity expectation
-- @ζ(out) <= ζ(in)@; a decrease is not a failed invariance theorem and
-- 'observeDelta' attaches no verdict.
--
-- A 'CertStep' is a body
--
-- > Step (,) (,) (Price, ch) (Price, ch') (->) i o
--
-- i.e. an arrow @((c, s), i) -> ((c', s'), o)@. Bodies built by 'mkCertStep'
-- from a local transition @(s, i) -> (s', dc, o)@ update the ledger by the
-- monoid of 'Price' ('priceTensor': bits add, unit @Price 0@), so sequential
-- composition 'accrete' adds certificates and is associative.
--
-- 'sharedCert' fuses two steps over one shared channel and one shared ledger
-- via "Circuit.Shared"'s 'sharedBy' and a 'Schedule': the ledger order is
-- chosen by the schedule and the price diverges between 'LeftFirst' and
-- 'RightFirst' exactly where the interleaved bodies do not commute.
-- 'knotCertStep' hides a diagonal channel with "Circuit.Knot"'s 'Knot'.
module ATG.CertStep
  ( Cert,
    CertStep (..),
    mkCertStep,
    runCertStep,
    accrete,
    sharedCert,
    scanCertStep,
    knotCertStep,
    CutObservation (..),
    invariantAt,
    observeDelta,
  )
where

import ATG.Cut (Cut)
import ATG.Price (Price (..), priceTensor)
import ATG.Spectral (LawOps (..), Spectral (..))
import ATG.Verdict (Verdict (..))
import Circuit.Category ((.))
import Circuit.Channel (Step (..))
import Circuit.Knot (Knot (..))
import Circuit.Shared (Schedule (..), sharedBy)
import Data.These (These (..))
import NumHask.Prelude hiding ((.))
import Prelude qualified as P

-- $setup
-- >>> :m -Prelude
-- >>> :set -XRebindableSyntax
-- >>> import NumHask.Prelude
-- >>> import NumHask.Array qualified as A
-- >>> import ATG.CertStep
-- >>> import ATG.Cut (cut)
-- >>> import ATG.Price (Price (..))
-- >>> import ATG.Spectral (RationalMatrix, matrixRankPoint)
-- >>> import qualified Circuit.Syntax as CS

-- | The accumulated certificate carried in the channel lane.
type Cert = Price

-- | A certified transition with body channel state @ch -> ch'@ and interface
-- data @i -> o@, whose full channel lane is @(Price, ch)@. Wraps circuits'
-- 'Step' so the body remains one arrow over the two lanes.
newtype CertStep ch ch' i o = CertStep
  { certStep :: Step (,) (,) (Price, ch) (Price, ch') (->) i o
  }

-- | Build a 'CertStep' from a local body transition @s i -> (s', deltaCert, o)@.
-- Each application multiplies the incoming ledger by the body's certificate
-- delta (adds their bit prices via 'priceTensor') and advances state and data.
--
-- >>> let step1 = mkCertStep (\s i -> (s + i, Price (fromIntegral i), i * 2))
-- >>> let (c', s', o) = runCertStep step1 (Price 1) 3 (4 :: Int)
-- >>> (s', o, priceBits c' == 5)
-- (7,8,True)
mkCertStep :: (ch -> i -> (ch', Price, o)) -> CertStep ch ch' i o
mkCertStep body = CertStep (Step transition)
  where
    transition (~(ledger, s), i) =
      let (s', deltaCert, o) = body s i
       in ((priceTensor ledger deltaCert, s'), o)

-- | Run one transition from an explicit ledger and state seed on an input,
-- returning the new ledger, new state and output.
runCertStep :: CertStep ch ch' i o -> Price -> ch -> i -> (Price, ch', o)
runCertStep (CertStep (Step f)) ledger s i =
  let ((ledger', s'), o) = f ((ledger, s), i)
   in (ledger', s', o)

-- | Sequential composition of certified steps: the second body runs after
-- the first on the threaded channel and interface, and their ledger updates
-- accumulate by the 'Price' monoid. The underlying arrows compose via
-- 'Circuit.Category.(.)'. Associative (up to arrow category composition and
-- exact 'priceTensor' associativity).
--
-- >>> let f = mkCertStep (\s i -> (s + i, Price (fromIntegral (s + 1)), i + 10))
-- >>> let g = mkCertStep (\s i -> (s * i, Price (fromIntegral (2 * s)), i * 2))
-- >>> let h = mkCertStep (\s i -> (s - 2 * i, Price (fromIntegral (s + 3)), i - 1))
-- >>> let left = accrete (accrete f g) h
-- >>> let right = accrete f (accrete g h)
-- >>> runCertStep left (Price (1 / 4)) (2 :: Int) (3 :: Int) == runCertStep right (Price (1 / 4)) (2 :: Int) (3 :: Int)
-- True
-- >>> let (c, s, o) = runCertStep (accrete f g) (Price 0) (2 :: Int) (3 :: Int)
-- >>> (priceBits c, s, o)
-- (13 :% 1,65,26)
-- >>> priceBits c == 10
-- False
--
-- The non-unit initial ledger, stateful bodies and unequal deltas expose
-- regrouping errors. The last comparison is the dropped-first-delta
-- counterexample: keeping only the second body's ten bits cannot pass.
accrete :: CertStep ch1 ch2 a b -> CertStep ch2 ch3 b c -> CertStep ch1 ch3 a c
accrete (CertStep (Step f)) (CertStep (Step g)) = CertStep (Step (g . f))

-- | Fuse two steps sharing one body state @s@ and one certificate ledger,
-- driven by a 'Schedule' on @s@ via 'Circuit.Shared.sharedBy'. The output
-- interface is partial ('These') just as in 'sharedBy': a 'PickL' or 'PickR'
-- choice advances only one side. With 'Both' 'LeftFirst' and 'Both'
-- 'RightFirst' schedules this reproduces the two 'sharedBy' orderings; the
-- accumulated ledger differs between them when the bodies do not commute.
sharedCert :: Schedule s -> CertStep s s a b -> CertStep s s c d -> CertStep s s (a, c) (These b d)
sharedCert (Schedule choose) (CertStep (Step f)) (CertStep (Step g)) =
  CertStep (Step (sharedBy (Schedule liftSchedule) f g))
  where
    liftSchedule (ledger, s) =
      let (s', pick) = choose s
       in ((ledger, s'), pick)

-- | Explicit runner over a finite input tape with an explicit ledger and
-- state seed, emitting post-step @(ledger, output)@ observations per tick.
scanCertStep :: CertStep s s i o -> Price -> s -> [i] -> [(Price, o)]
scanCertStep (CertStep (Step f)) ledger0 s0 = go ledger0 s0
  where
    go _ _ [] = []
    go ledger s (i : rest) =
      let ((ledger', s'), o) = f ((ledger, s), i)
       in (ledger', o) : go ledger' s' rest

-- | Hide the diagonal channel (ledger and state) of a diagonal 'CertStep' in
-- "Circuit.Knot"'s free traced normal form 'Knot'. Run it with
-- 'Circuit.Syntax.run' (the lazy trace on @(,)@); as with all lazy knots, the
-- body must produce its channel without forcing the feedback first.
--
-- >>> CS.run (knotCertStep (mkCertStep (\s i -> (i : s, Price 0, take 3 s)))) (7 :: Int)
-- [7,7,7]
knotCertStep :: CertStep s s i o -> Knot (,) (->) i o
knotCertStep (CertStep (Step f)) = Knot f

-- | Observation record at a cut: either the input and output spectral values
-- at the cut ('ObservedPrices') or a cut that could not observe the tensors
-- ('UnobservedCut').
data CutObservation q
  = ObservedPrices Cut q q
  | UnobservedCut Cut
  deriving (Eq, Show)

cutPrices ::
  (Cut -> t -> Maybe v) ->
  Cut ->
  Spectral v q ->
  ch ->
  t ->
  CertStep ch ch' t t ->
  Maybe (q, q)
cutPrices observe c sp initialState input (CertStep (Step f)) =
  case (observe c input, observe c output) of
    (Just mx, Just my) -> Just (spectralValue sp mx, spectralValue sp my)
    _ -> Nothing
  where
    ((_, _), output) = f ((Price 0, initialState), input)

-- | Invariance claim at a fixed 'Cut' (oracle ledger B5): run the step once
-- from initial ledger 'Price 0' and the supplied initial state, and test
-- @ζ(out) == ζ(in)@ at that cut. This is the claim for an invertible local
-- basis change, not for a general restriction. 'Holds' or 'Refuted' carry
-- @(ζ(in), ζ(out))@; 'Inconclusive' means the cut could not split the input
-- or output tensor.
--
-- Conjugation by an invertible matrix preserves exact rank; projection is a
-- counterexample to using invariance for every step:
--
-- >>> let basis = A.array [2,2] [1,1,0,1] :: RationalMatrix
-- >>> let unbasis = A.array [2,2] [1,-1,0,1] :: RationalMatrix
-- >>> let rankOne = A.array [2,2] [1,2,2,4] :: RationalMatrix
-- >>> let basisStep = mkCertStep (\() m -> ((), Price 0, A.mult unbasis (A.mult m basis)))
-- >>> invariantAt (\_ m -> Just m) (cut [0]) matrixRankPoint () rankOne basisStep
-- Holds (ObservedPrices (Cut [0]) (1 :% 1) (1 :% 1))
-- >>> let projection = A.array [2,2] [1,0,0,0] :: RationalMatrix
-- >>> let projectStep = mkCertStep (\() m -> ((), Price 0, A.mult projection (A.mult m projection)))
-- >>> let rankTwo = A.array [2,2] [1,0,0,1] :: RationalMatrix
-- >>> invariantAt (\_ m -> Just m) (cut [0]) matrixRankPoint () rankTwo projectStep
-- Refuted (ObservedPrices (Cut [0]) (2 :% 1) (1 :% 1))
invariantAt ::
  (Cut -> t -> Maybe v) ->
  Cut ->
  Spectral v q ->
  ch ->
  t ->
  CertStep ch ch' t t ->
  Verdict (CutObservation q)
invariantAt observe c sp initialState input step = case cutPrices observe c sp initialState input step of
  Nothing -> Inconclusive (UnobservedCut c)
  Just (vin, vout) ->
    let payload = ObservedPrices c vin vout
     in if lawEq (spectralOps sp) vout vin then Holds payload else Refuted payload

-- | Observed @(ζ(in), ζ(out))@ pair at a 'Cut' with no verdict attached
-- (oracle ledger B5), for a step that legitimately changes rank or moves it
-- between cuts. For a non-invertible restriction the directional check is
-- @ζ(out) <= ζ(in)@, not the equality tested by 'invariantAt'. Returns
-- 'Nothing' when the cut cannot split the input or output tensor.
--
-- >>> let projection = A.array [2,2] [1,0,0,0] :: RationalMatrix
-- >>> let projectStep = mkCertStep (\() m -> ((), Price 0, A.mult projection (A.mult m projection)))
-- >>> let rankTwo = A.array [2,2] [1,0,0,1] :: RationalMatrix
-- >>> observeDelta (\_ m -> Just m) (cut [0]) matrixRankPoint () rankTwo projectStep
-- Just (2 :% 1,1 :% 1)
-- >>> fmap (\(before, after) -> after <= before) (observeDelta (\_ m -> Just m) (cut [0]) matrixRankPoint () rankTwo projectStep)
-- Just True
-- >>> fmap (\(before, after) -> after >= before) (observeDelta (\_ m -> Just m) (cut [0]) matrixRankPoint () rankTwo projectStep)
-- Just False
observeDelta ::
  (Cut -> t -> Maybe v) ->
  Cut ->
  Spectral v q ->
  ch ->
  t ->
  CertStep ch ch' t t ->
  Maybe (q, q)
observeDelta = cutPrices
