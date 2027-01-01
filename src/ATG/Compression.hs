{-# LANGUAGE RebindableSyntax #-}

-- | Exact restriction-and-sum compressions and their spectral price bounds.
--
-- Source ⟜ arithmetic tensor geometry [AT] @main.tex:279-298@ and
-- @main.tex:5638-5644@ (`eq:A-sum`): the direct-sum/ordinary-sum soft rule
-- @H(Σ_j V_j) ≤ Δ log₂ Σ_j 2^{H(V_j)/Δ} ≤ max_j H(V_j) + Δ log₂ m@.
-- 'certifyCompression' checks exact reconstruction as a 'Verdict';
-- 'compressionBound' evaluates the soft clause in the legacy Double planar
-- carrier (see the deferred carrier note on 'compressionBound').
-- Oracle ledger ⟜ P3.
module ATG.Compression
  ( Restricted (..),
    CompressionTerm (..),
    Compression (..),
    reconstruct,
    certifyCompression,
    compressionBound,
  )
where

import ATG.Planar (placementWidth)
import ATG.Spectral (smoothMaximum)
import ATG.Tensor (LocalMaps, restrict)
import ATG.Verdict (Verdict (..), isHolds)
import Data.List.NonEmpty (NonEmpty (..))
import NumHask.Array.Fixed qualified as F
import NumHask.Array.Shape qualified as S
import NumHask.Prelude
import NumHask.Space.Point (Point)

-- $setup
-- >>> :m -Prelude
-- >>> :set -XRebindableSyntax
-- >>> :set -XDataKinds
-- >>> :set -XTypeApplications
-- >>> import Data.List.NonEmpty (NonEmpty (..))
-- >>> import NumHask.Array.Fixed qualified as F
-- >>> import NumHask.Prelude
-- >>> import NumHask.Space.Point (Point (..))
-- >>> import ATG.Compression
-- >>> import ATG.Verdict (isHolds)
-- >>> import ATG.Tensor (LocalMaps (..))

-- | A supply tensor and independent local maps producing a common demand shape.
data Restricted s a where
  Restricted :: (S.KnownNats t) => LocalMaps t s a -> F.Array t a -> Restricted s a

-- | One restricted supply term and an upper bound on its logarithmic spectral price.
data CompressionTerm s a = CompressionTerm
  { termRestriction :: Restricted s a,
    termPrice :: Double
  }

-- | A nonempty exact expansion of a demand tensor.
data Compression s a = Compression
  { compressionDemand :: F.Array s a,
    compressionTerms :: NonEmpty (CompressionTerm s a)
  }

evaluateTerm :: (Additive a, Multiplicative a) => CompressionTerm s a -> F.Array s a
evaluateTerm (CompressionTerm (Restricted maps supply) _) = restrict maps supply

-- | Evaluate the restricted terms and add them entrywise.
reconstruct :: (S.KnownNats s, Additive a, Multiplicative a) => Compression s a -> F.Array s a
reconstruct (Compression _ (term :| terms)) = foldl (F.zipWith (+)) (evaluateTerm term) (evaluateTerm <$> terms)

-- | Certify exact demand reconstruction. 'Holds' and 'Refuted' both carry the
-- computed reconstruction so the payload is compared against 'compressionDemand'.
--
-- >>> let embed0 = (F.array @'[2, 1] [1, 0] :: F.Array '[2, 1] Int)
-- >>> let embed1 = (F.array @'[2, 1] [0, 1] :: F.Array '[2, 1] Int)
-- >>> let term0 = CompressionTerm (Restricted (embed0 :& embed0 :& NoMaps) (F.array @'[1, 1] [3])) 0
-- >>> let term1 = CompressionTerm (Restricted (embed1 :& embed1 :& NoMaps) (F.array @'[1, 1] [5])) 0
-- >>> let compression = Compression (F.array [3, 0, 0, 5]) (term0 :| [term1])
-- >>> isHolds (certifyCompression compression)
-- True
-- >>> isHolds (certifyCompression (compression {compressionDemand = F.array [3, 0, 0, 6]}))
-- False
certifyCompression :: (S.KnownNats s, Eq a, Additive a, Multiplicative a) => Compression s a -> Verdict (F.Array s a)
certifyCompression compression =
  let rebuilt = reconstruct compression
   in if compressionDemand compression == rebuilt then Holds rebuilt else Refuted rebuilt

-- | Bound a sum of restricted terms by the smooth maximum of their prices.
--
-- This is the [AT] @main.tex:279-298@ / @:5638-5644@ soft sum rule
-- @H(Σ_j V_j) ≤ Δ log₂ Σ_j 2^{H(V_j)/Δ}@ with @Δ = placementWidth sites@,
-- evaluated by 'smoothMaximum'. The second discrete cardinality clause
-- (@+ Δ log₂ m@) is not included here; it is 'ATG.Price.priceJoinBound' for
-- bits. The term prices must bound the same compatible spectral system at the
-- given placement.
--
-- Carrier status ⟜ this function stays @Maybe Double@ because
-- 'CompressionTerm.termPrice' is Double and 'placementWidth' is the legacy
-- Double planar geometry; it returns 'Nothing' both for an arity mismatch
-- and for a failed 'certifyCompression'. That makes it a numerical calculator
-- and validation wrapper, not a claim check; the reconstruction claim is
-- 'certifyCompression' ('Verdict'). An exact/Ball variant would need the term
-- carrier lifted first; Planar.placementWidthBall and Price.wirePriceBall
-- provide the exact rational planar geometry for that future path. Do not
-- read 'Nothing' as a refutation of a compression claim.
--
-- >>> let embed0 = (F.array @'[2, 1] [1, 0] :: F.Array '[2, 1] Int)
-- >>> let embed1 = (F.array @'[2, 1] [0, 1] :: F.Array '[2, 1] Int)
-- >>> let term0 = CompressionTerm (Restricted (embed0 :& embed0 :& NoMaps) (F.array @'[1, 1] [3])) 0
-- >>> let term1 = CompressionTerm (Restricted (embed1 :& embed1 :& NoMaps) (F.array @'[1, 1] [5])) 0
-- >>> let compression = Compression (F.array [3, 0, 0, 5]) (term0 :| [term1])
-- >>> compressionBound (Point 0 0 :| [Point 2 0]) compression
-- Just 2.0
-- >>> compressionBound (Point 0 0 :| []) compression
-- Nothing
compressionBound :: forall s a. (S.KnownNats s, Eq a, Additive a, Multiplicative a) => NonEmpty (Point Double) -> Compression s a -> Maybe Double
compressionBound sites compression@(Compression _ terms)
  | length sites /= S.rankOf @s || not (isHolds (certifyCompression compression)) = Nothing
  | otherwise = smoothMaximum (placementWidth sites) (termPrice <$> terms)
