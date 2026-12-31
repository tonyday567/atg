-- | Arithmetic tensor geometry, local functionals and exact number-theory witnesses.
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
