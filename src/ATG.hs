-- | Arithmetic tensor geometry as finite local certificate checking.
--
-- The blocker is reducing a claim to finite observations: "ATG.Cut" selects
-- finite matrices, ranks are integers, "ATG.Price" records rational bits,
-- and local factors are integer polynomials. 'ATG.Verdict.Verdict' separates
-- certificates, counterexamples and residuals; "ATG.CertStep" carries the
-- exact ledger through circuit steps.
--
-- A weak spectral valuation is multiplicative on tensor product (oracle
-- ledger S1), subadditive on direct sum (S10), monotone under restriction,
-- and normalised on unit and zero. This is not the classical additive
-- Strassen law (S2). The asymptotic-rank obstruction argument remains prose
-- tied to 'ATG.Spectral.decide'; no asymptotic-rank object exists (S5, S9).
-- 'ATG.Spectral.LawWitness' checks are finite tests, not universal proofs
-- (B2), and 'ATG.Spectral.priceSup' is a supplied finite maximum rather than
-- full-spectrum duality (S8, B3).
--
-- Matrix rank supplies exact finite matrix/gauge checks (S6). Flattening rank
-- is not packaged as a spectral point and has no product/sum law claim (S3).
-- Scalar absolute values use the weaker scalar-domain interface with supplied
-- restriction witnesses (S7, A6, B1); no cross-domain spectral unification is
-- claimed. 'Price' distinguishes value from log units (B4), and 'CertStep'
-- distinguishes invariance, observation and restriction monotonicity (B5).
module ATG
  ( module ATG.Abc,
    module ATG.ExponentialRing,
    module ATG.Filtration,
    module ATG.PolyA,
    module ATG.Tensor,
    module ATG.TwoError,
    module ATG.Transfer,
    module ATG.Value,
    module ATG.Rank,
    module ATG.Price,
    module ATG.Reduction,
    module ATG.Position,
    module ATG.Pressure,
    module ATG.Compression,
    module ATG.CertStep,
    module ATG.Measurement,
    module ATG.Modular,
    module ATG.Planar,
    module ATG.Functional,
    module ATG.Inspection,
    module ATG.Support,
    module ATG.Adelic,
    module ATG.Restriction,
    module ATG.Spectral,
    module ATG.SliceRank,
    module ATG.Verdict,
    module ATG.Laurent,
    module ATG.Weil,
    module ATG.NewtonHodge,
    cutAxes,
    cutLeq,
    sumCut,
    meetCut,
    splitCut,
    splitCutRows,
    someSplitRows,
    cutMatrixRank,
    Factors (..),
    certify,
  )
where

import ATG.Abc
import ATG.Adelic
import ATG.CertStep
import ATG.Compression
import ATG.Cut (Factors (..), certify, cutAxes, cutLeq, cutMatrixRank, meetCut, someSplitRows, splitCut, splitCutRows, sumCut)
import ATG.ExponentialRing
import ATG.Filtration
import ATG.Functional
import ATG.Inspection
import ATG.Laurent
import ATG.Measurement
import ATG.Modular
import ATG.NewtonHodge
import ATG.Planar
import ATG.PolyA
import ATG.Position
import ATG.Pressure
import ATG.Price
import ATG.Rank
import ATG.Reduction (ReductionReason (CheckInconclusive, PremiseUnavailable, Unlifted))
import ATG.Reduction hiding (ReductionReason (OutsideFiniteBasis, UndefinedCoordinate))
import ATG.Restriction
import ATG.SliceRank
import ATG.Spectral
import ATG.Support
import ATG.Tensor
import ATG.Transfer
import ATG.TwoError
import ATG.Value
import ATG.Verdict
import ATG.Weil
