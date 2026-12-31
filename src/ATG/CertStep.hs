{-# LANGUAGE RebindableSyntax #-}

-- | Certified channel steps on circuits' 'Step': the certificate ledger
-- ('Cert' = exact log-price 'Price') rides in the channel lane alongside body
-- state, and the interface lane carries the data.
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
-- 'observeAt' checks spectral valuation behaviour at a chosen 'Cut' of a
-- step's data transition. 'knotCertStep' hides a diagonal channel with
-- "Circuit.Knot"'s 'Knot'.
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
    observeAt,
  )
where

import ATG.Cut (Cut)
import ATG.Price (Price (..), priceTensor)
import ATG.Spectral (LawOps (..), Spectral (..))
import ATG.Verdict (Verdict (..))
import Circuit.Channel (Step (..))
import Circuit.Knot (Knot (..))
import Circuit.Shared (Schedule (..), sharedBy)
import Data.These (These (..))
import NumHask.Prelude
import Prelude qualified as P

-- $setup
-- >>> :m -Prelude
-- >>> :set -XRebindableSyntax
-- >>> import NumHask.Prelude
-- >>> import ATG.CertStep
-- >>> import ATG.Price (Price (..))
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
-- accumulate by the 'Price' monoid. Associative (up to 'Step' composition and
-- exact 'priceTensor' associativity).
accrete :: CertStep ch1 ch2 a b -> CertStep ch2 ch3 b c -> CertStep ch1 ch3 a c
accrete (CertStep (Step f)) (CertStep (Step g)) = CertStep (Step (\input -> g (f input)))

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

-- | Observe a step at a 'Cut': run the step once from initial ledger 'Price 0'
-- and the supplied initial state on @input@, evaluate spectral point @sp@ on
-- the observed cut flattenings of input and output, and test monotonicity of
-- the price @ζ(out) <= ζ(in)@ (cut/restriction may not increase this price).
-- 'Holds' carries @(ζ(in), ζ(out))@, 'Refuted' carries the pair when the price
-- grew (e.g. a cut change that exposes more rank), and 'Inconclusive' means
-- the cut could not split the input or output tensor.
observeAt ::
  (Cut -> t -> Maybe v) ->
  Cut ->
  Spectral v q ->
  ch ->
  t ->
  CertStep ch ch' t t ->
  Verdict (CutObservation q)
observeAt observe c sp initialState input (CertStep (Step f)) =
  case (observe c input, observe c output) of
    (Just mx, Just my) ->
      let vin = spectralValue sp mx
          vout = spectralValue sp my
          payload = ObservedPrices c vin vout
       in if lawLeq (spectralOps sp) vout vin then Holds payload else Refuted payload
    _ -> Inconclusive (UnobservedCut c)
  where
    ((_, _), output) = f ((Price 0, initialState), input)
