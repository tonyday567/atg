-- | Arithmetic tensor geometry as finite local certificate checking.
--
-- The library has one idea: reduce a claim to finite observations that a
-- program can check. The surface follows four moves.
--
-- [Price] A spectral point obeys weak laws on tensor product, direct sum,
-- restriction and units ("ATG.Spectral"). "ATG.Price" records the
-- logarithmic shadow of a multiplicative price in exact base-two bits, and
-- 'ATG.Reduction.LogBasis' keeps the extended bottom out of the finite chart.
-- 'ATG.Admissibility' checks the finite dyadic admissibility test.
--
-- [Factor and contract] "ATG.Cut" selects a finite flattening or lattice
-- observation, 'ATG.Rank' certifies exact rank, "ATG.Tensor" supplies
-- restrictions and shared labels, "ATG.Compression" reconstructs exact
-- restricted sums, and "ATG.PolyA"/"ATG.Laurent" carry exact polynomials.
--
-- [Reduce and lift] 'ATG.Verdict.Verdict' separates certificates,
-- counterexamples and residuals; "ATG.Reduction" carries one-sided
-- @liftHolds@/@liftRefuted@ edges and check kinds; "ATG.CertStep" carries the
-- exact price ledger through circuit steps. "ATG.Budget" checks a fixed
-- certified-estimate instance; it is not an all-k theorem.
--
-- [Enclose and budget] Tolerance is a radius, never a law equality:
-- @Ball Rational@ enclosures travel through "ATG.Reduction"
-- (@checkExceeds@, @checkAtLeast@, @checkMember@, @checkContains@), and a
-- boundary is stated once in its canonical module and linked from callers.
--
-- Boundaries are deliberate. Finite 'LawWitness' checks are tests, not
-- universal proofs, and 'ATG.Spectral.priceSup' is a supplied finite maximum,
-- not full-spectrum duality. Flattening rank is an observation, not a packaged
-- spectral point. Matrix rank and scalar absolute values use their own exact
-- finite checks; no cross-domain spectral unification is claimed. Analytic
-- objects (harmonic forms, spectral determinants, infinite Hilbert spaces) are
-- prose boundaries, not fake types. Oracle IDs and paper citations are kept in
-- @loom/atg-oracle-ledger.md@.
module ATG
  ( module ATG.Abc,
    module ATG.Adelic,
    module ATG.Admissibility,
    module ATG.Budget,
    module ATG.CertStep,
    module ATG.Compression,
    module ATG.ExponentialRing,
    module ATG.Filtration,
    module ATG.Functional,
    module ATG.Inspection,
    module ATG.Laurent,
    module ATG.Measurement,
    module ATG.Modular,
    module ATG.NewtonHodge,
    module ATG.Planar,
    module ATG.PolyA,
    module ATG.Position,
    module ATG.Pressure,
    module ATG.Price,
    module ATG.Rank,
    module ATG.Reduction,
    module ATG.Restriction,
    module ATG.SliceRank,
    module ATG.Spectral,
    module ATG.Support,
    module ATG.Tensor,
    module ATG.Transfer,
    module ATG.TwoError,
    module ATG.Value,
    module ATG.Verdict,
    module ATG.Weil,
    Cut (..),
    cut,
    cutAtoms,
    cutRank,
    cutExcess,
    subcuts,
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
import ATG.Admissibility
import ATG.Budget
import ATG.CertStep
import ATG.Compression
import ATG.Cut (Cut (..), Factors (..), certify, cut, cutAtoms, cutAxes, cutExcess, cutLeq, cutMatrixRank, cutRank, meetCut, someSplitRows, splitCut, splitCutRows, subcuts, sumCut)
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
import ATG.Pressure hiding (Cut (..), cut, cutAtoms, cutExcess, cutRank, subcuts)
import ATG.Price
import ATG.Rank
import ATG.Reduction (ReductionReason (CheckInconclusive, PremiseUnavailable, Unlifted))
import ATG.Reduction hiding (ReductionReason (..))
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
