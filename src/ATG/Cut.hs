{-# LANGUAGE DataKinds #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RebindableSyntax #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

-- | One cut type and its lattice, flattening and rank certificate operations.
--
-- A cut is a finite subset of site indices (stored sorted and unique). The
-- same subset lattice serves Boolean bundle cuts (pressure over cuts, where
-- 'sumCut' is union and 'cutRank' is cardinality) and tensor flattening cuts
-- (where 'splitCut' selects the row axes and 'cutMatrixRank' measures the rank
-- of the flattened matrix). Exact flattening certificates return 'Verdict'
-- rather than 'Bool' so a bad cut query ('Inconclusive') is not confused with a
-- refuted factorisation ('Refuted'). 'cutMatrixRank' is not packaged as a
-- 'ATG.Spectral.Spectral' point, and no product or direct-sum identity is
-- claimed for flattening rank (oracle ledger S3).
module ATG.Cut
  ( Cut (..),
    cut,
    cutAtoms,
    cutAxes,
    cutRank,
    cutExcess,
    cutLeq,
    sumCut,
    meetCut,
    subcuts,
    splitCut,
    splitCutRows,
    someSplitRows,
    cutMatrixRank,
    Factors (..),
    certify,
  )
where

import ATG.Rank (RankReport (..), certifyCutRank, rationalRank)
import ATG.Tensor (SomeTensor (..), flattenCut)
import ATG.Verdict (Verdict)
import Data.List (nub, sort, sortOn)
import GHC.TypeNats (KnownNat)
import NumHask.Array qualified as A
import NumHask.Array.Fixed qualified as F
import NumHask.Array.Shape qualified as S
import NumHask.Prelude
import Prelude qualified as P

-- $setup
-- >>> :m -Prelude
-- >>> :set -XRebindableSyntax
-- >>> :set -XDataKinds
-- >>> :set -XTypeApplications
-- >>> import NumHask.Array.Fixed qualified as F
-- >>> import NumHask.Prelude
-- >>> import ATG.Cut
-- >>> import ATG.Tensor (sharedLabel)
-- >>> import ATG.Verdict
-- >>> import ATG.Rank (RankReport (..))

-- | A finite set of site indices or basis atoms, sorted and unique.
newtype Cut = Cut [Int]
  deriving (Eq, Ord, Show)

-- | Normalise a list of site indices into a cut.
--
-- >>> cut [2, 0, 2, 1]
-- Cut [0,1,2]
cut :: [Int] -> Cut
cut = Cut . sort . nub

-- | Atoms (site indices) of a cut.
cutAtoms :: Cut -> [Int]
cutAtoms (Cut atoms) = atoms

-- | Cut axes: alias for 'cutAtoms' in flattening contexts.
cutAxes :: Cut -> [Int]
cutAxes = cutAtoms

-- | Cardinality of a cut (its Boolean-lattice rank, not matrix rank).
--
-- >>> cutRank (cut [0, 2])
-- 2
cutRank :: Cut -> Int
cutRank = P.length . cutAtoms

-- | Rank excess of the first cut outside the target cut.
--
-- >>> cutExcess (cut [0, 2]) (cut [0, 1])
-- 1
cutExcess :: Cut -> Cut -> Int
cutExcess x target = P.length [atom | atom <- cutAtoms x, atom `P.notElem` cutAtoms target]

-- | Subset order on cuts: @cutLeq a b@ iff @a@ is contained in @b@.
--
-- >>> cutLeq (cut [0, 2]) (cut [0, 1, 2])
-- True
-- >>> cutLeq (cut [0, 1, 2]) (cut [0, 2])
-- False
cutLeq :: Cut -> Cut -> Bool
cutLeq a b = sumCut a b == b

-- | Lattice join of cuts (union of sites). Associative, commutative, idempotent.
--
-- >>> sumCut (cut [0, 2]) (cut [1, 2])
-- Cut [0,1,2]
-- >>> sumCut (cut [0]) (sumCut (cut [1]) (cut [2])) == sumCut (sumCut (cut [0]) (cut [1])) (cut [2])
-- True
-- >>> sumCut (cut [0, 2]) (cut [1, 2]) == sumCut (cut [1, 2]) (cut [0, 2])
-- True
-- >>> sumCut (cut [0, 2]) (cut [0, 2]) == cut [0, 2]
-- True
-- >>> sumCut (cut [0, 2]) (cut [1]) == cut [0, 2]
-- False
sumCut :: Cut -> Cut -> Cut
sumCut a b = cut (cutAtoms a <> cutAtoms b)

-- | Lattice meet of cuts (intersection of sites).
--
-- >>> meetCut (cut [0, 2]) (cut [1, 2])
-- Cut [2]
-- >>> sumCut (cut [0, 2]) (meetCut (cut [0, 2]) (cut [1, 2])) == cut [0, 2]
-- True
-- >>> meetCut (cut [0, 2]) (cut [1]) == cut [0, 2]
-- False
meetCut :: Cut -> Cut -> Cut
meetCut a b = cut [atom | atom <- cutAtoms a, atom `P.elem` cutAtoms b]

-- | 'sumCut' and 'meetCut' are the numhask lattice operations. The existing
-- @atg-axioma@ @cutLatticeLaws@ witness covers the finite law family.
--
-- >>> let x = cut [0]; y = cut [1]
-- >>> (x \/ y, x /\ y, bottom) == (sumCut x y, meetCut x y, cut [])
-- True
instance JoinSemiLattice Cut where
  (\/) = sumCut

instance MeetSemiLattice Cut where
  (/\) = meetCut

instance LowerBounded Cut where
  bottom = cut []

-- | All cuts contained in a given cut.
--
-- >>> subcuts (cut [0, 1])
-- [Cut [],Cut [1],Cut [0],Cut [0,1]]
subcuts :: Cut -> [Cut]
subcuts (Cut atoms) = fmap Cut (choose atoms)
  where
    choose [] = [[]]
    choose (atom : rest) =
      let smaller = choose rest
       in smaller <> fmap (atom :) smaller

-- | Split (flatten) a tensor across a cut into a fixed-shape matrix. Axes of
-- the cut are the rows; residual sites are the columns in canonical order.
--
-- >>> fmap toList (splitCut @2 @4 (cut [0]) (sharedLabel @[2, 2, 2] :: F.Array '[2, 2, 2] Int))
-- Just [1,0,0,0,0,0,0,1]
-- >>> fmap (const ()) (splitCut @3 @4 (cut [0]) (sharedLabel @[2, 2, 2] :: F.Array '[2, 2, 2] Int))
-- Nothing
splitCut :: forall m n s a. (KnownNat m, KnownNat n, S.KnownNats s) => Cut -> F.Array s a -> Maybe (F.Array '[m, n] a)
splitCut c tensor = flattenCut @m @n (cutAxes c) tensor

-- | Split a tensor across a cut into a dynamic matrix, without type-level row
-- and column dimensions. Returns 'Nothing' when a cut axis is outside the
-- tensor's site count.
splitCutRows :: forall s a. (S.KnownNats s) => Cut -> F.Array s a -> Maybe (A.Array a)
splitCutRows c tensor
  | not validCut = Nothing
  | otherwise = Just (A.tabulate [rows, cols] entry)
  where
    dimensions = S.valuesOf @s
    siteCount = length dimensions
    axes = cutAxes c
    validCut = all (\axis -> axis >= 0 && axis < siteCount) axes
    rowAxes = filter (`elem` axes) [0 .. siteCount - 1]
    columnAxes = filter (`notElem` axes) [0 .. siteCount - 1]
    rowDimensions = (dimensions !!) <$> rowAxes
    columnDimensions = (dimensions !!) <$> columnAxes
    rows = product rowDimensions
    cols = product columnDimensions
    entry [row, column] =
      let rowIndices = zip rowAxes (S.shapenL rowDimensions row)
          columnIndices = zip columnAxes (S.shapenL columnDimensions column)
          sourceIndices = snd <$> sortOn fst (rowIndices <> columnIndices)
       in F.index tensor (S.UnsafeFins sourceIndices)
    entry _ = error "splitCutRows: non-matrix index"

-- | Split a shape-existential tensor across a cut into dynamic-matrix form.
someSplitRows :: Cut -> SomeTensor a -> Maybe (A.Array a)
someSplitRows c (SomeTensor tensor) = splitCutRows c tensor

-- | Exact rational matrix rank of a cut flattening. 'Nothing' when a cut axis
-- is out of range for the tensor. These diagonal shared-label ranks are finite
-- instances of @ζ(⟨r⟩) = r@ (oracle ledger S4), not a proof for general @r@
-- and not a spectral-point packaging of flattening rank (S3).
--
-- >>> cutMatrixRank (cut [0]) (sharedLabel @[2, 2, 2] :: F.Array '[2, 2, 2] Rational)
-- Just 2
-- >>> cutMatrixRank (cut [0]) (sharedLabel @[3, 3, 3] :: F.Array '[3, 3, 3] Rational)
-- Just 3
-- >>> cutMatrixRank (cut [0]) (sharedLabel @[3, 3, 3] :: F.Array '[3, 3, 3] Rational) == Just 2
-- False
-- >>> cutMatrixRank (cut [3]) (sharedLabel @[2, 2, 2] :: F.Array '[2, 2, 2] Rational)
-- Nothing
cutMatrixRank :: (S.KnownNats s) => Cut -> F.Array s Rational -> Maybe Int
cutMatrixRank c tensor = splitCutRows c tensor >>= rationalRank

-- | Integer factors @L, R@ for a certified rank-@r@ factorisation @A = L R@ of
-- an @m@-by-@n@ flattening.
data Factors where
  Factors ::
    ( KnownNat m,
      KnownNat r,
      KnownNat n,
      S.KnownNats '[m, n],
      S.KnownNats '[m, r],
      S.KnownNats '[r, n]
    ) =>
    F.Array '[m, r] Integer ->
    F.Array '[r, n] Integer ->
    Factors

-- | Certify the exact rank of a cut flattening from integer factors.
-- 'Holds' carries the certified rank, 'Refuted' carries a factor or Gram
-- failure, and 'Inconclusive' means the cut could not be split to shape.
--
-- >>> let diagonal = F.ident @[2, 2, 2] :: F.Array '[2, 2, 2] Integer
-- >>> let left = F.ident @[2, 2]
-- >>> let right = F.array @[2, 4] [1, 0, 0, 0, 0, 0, 0, 1]
-- >>> fmap reportRank (certify (cut [0]) diagonal (Factors left right))
-- Holds 2
-- >>> fmap reportFlattened (certify (cut [0]) diagonal (Factors (F.konst @[3, 2] zero) (F.konst @[2, 4] zero)))
-- Inconclusive False
certify :: (S.KnownNats s) => Cut -> F.Array s Integer -> Factors -> Verdict RankReport
certify c tensor (Factors left right) = certifyCutRank (cutAxes c) tensor left right
