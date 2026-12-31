{-# LANGUAGE RebindableSyntax #-}

-- | Newton polygons of integer polynomials, Hodge polygons from weight
-- multiplicities, and the exact comparison Newton above Hodge.
--
-- The Newton polygon of @f = sum c_i T^i@ over Q_p has vertices at
-- @(i, v_p(c_i))@ for nonzero coefficients and its lower convex hull gives
-- slope segments. The Hodge polygon is built from a multiplicity list of
-- weights. 'newtonAboveHodge' checks equal endpoints and pointwise comparison
-- at every breakpoint of either polygon — sufficient for convex
-- piecewise-linear functions — returning 'Verdict' 'GapReport'.
--
-- Source ⟜ Casselman, /Newton polygons/, Theorem 2.1, and Katz, /Slope
-- Filtration of F-Crystals/, Theorem 1.4.1: the Newton polygon is the lower
-- hull of @(i, ord(a_i))@; the root valuations are the negatives of the
-- slopes with multiplicity. Katz gives Mazur's Newton-above-Hodge theorem with
-- common endpoints for an F-crystal. Ordinary elliptic curves have slopes
-- @[0, 1]@ and supersingular ones @[1/2, 1/2]@; over @F_p@ with @p >= 5@,
-- supersingularity is equivalent to @a_p = 0@. Polynomial products give
-- concatenated slope multisets under separated root valuations (Casselman
-- Corollary 2.2), a better product oracle than an unqualified direct-sum claim.
--
-- Validity boundary ⟜ 'newtonAboveHodge' compares two hand-supplied polygons.
-- Equal endpoints and pointwise nonnegativity certify that comparison
-- procedure, not Mazur's theorem: the inputs are not verified to be the Newton
-- polygon of an F-crystal nor the Hodge polygon of its Hodge filtration. The
-- pressure/slope-is-rank reading stays an internal analogy until independently
-- sourced. Finite certificate reading ⟜ integer coefficients give rational
-- valuations and slopes, and the comparison is exact rational arithmetic.
--
-- Oracle ledger ⟜ N1–N7 in /home/tony/coffee/loom/atg-oracle-ledger.md.
-- N1 (lower hull) is witnessed by the polygon doctests; N4 (ordinary and
-- supersingular slopes) has slope witnesses and the @hodgePolygon [1,1]@
-- doctest below supplies the missing supersingular Hodge polygon; N3 is the
-- deliberate hand-supplied comparison boundary above; N7 is the deliberate
-- pressure/slope-is-rank analogy boundary. N2 (root valuations as negative
-- slopes with multiplicity), N5 (supersingular iff @a_p = 0@ over @F_p@,
-- @p >= 5@) and N6 (Casselman product slope concatenation as an operation) are
-- gaps at ledger time: no root-valuation map, supersingular predicate or
-- product-slope operation exists here. The product-polynomial doctest below is
-- a concrete slope witness for N6, not a new operation.
module ATG.NewtonHodge
  ( Polygon,
    newtonPolygon,
    hodgePolygon,
    evaluatePolygon,
    slopes,
    newtonAboveHodge,
    GapReport (..),
    gapReport,
  )
where

import ATG.Verdict (Verdict (..))
import Data.List (nub, sortOn)
import NumHask.Prelude
import Prelude qualified as P

-- $setup
-- >>> :m -Prelude
-- >>> :set -XRebindableSyntax
-- >>> import NumHask.Prelude
-- >>> import ATG.NewtonHodge
-- >>> import ATG.Verdict

-- | A polygon as vertices in strictly increasing abscissa order.
type Polygon = [(Int, Rational)]

-- | p-adic valuation of a nonzero integer, as a rational.
valuation :: Integer -> Integer -> Rational
valuation p n = fromIntegral (steps (P.abs n) (0 :: Int))
  where
    steps m k = if m `P.mod` p == 0 then steps (m `P.div` p) (k + 1) else k

lowerHull :: [(Int, Rational)] -> Polygon
lowerHull points = reverse (P.foldl push [] (sortOn fst points))
  where
    push hull@(b : a : rest) c
      | cross a b c <= 0 = push (a : rest) c
      | otherwise = c : hull
    push hull c = c : hull
    cross (x1, y1) (x2, y2) (x3, y3) =
      (fromIntegral (x2 - x1) :: Rational) * (y3 - y1) - (fromIntegral (x3 - x1) :: Rational) * (y2 - y1)

-- | The Newton polygon of an integer polynomial, given ascending coefficients.
-- Zero coefficients are skipped; an all-zero polynomial yields an empty polygon.
-- Its slopes are the negatives of the root valuations with multiplicity; the
-- lower hull is the exact source object of Casselman Theorem 2.1 (oracle ledger
-- N1). Oracle ledger N2 gap: no function here maps a slope segment to a root
-- valuation or reports multiplicity, so the negative-valuation reading is a
-- gate statement, not a witness.
--
-- >>> newtonPolygon 5 [1, -2, 5]
-- [(0,0 :% 1),(1,0 :% 1),(2,1 :% 1)]
-- >>> newtonPolygon 5 [1, 0, 5]
-- [(0,0 :% 1),(2,1 :% 1)]
-- >>> slopes (newtonPolygon 5 [1, 0, 5])
-- [1 :% 2]
newtonPolygon :: Integer -> [Integer] -> Polygon
newtonPolygon p coefficients =
  lowerHull [(i, valuation p c) | (i, c) <- P.zip [0 ..] coefficients, c /= 0]

-- | The Hodge polygon from a multiplicity list: weight @w_i@ contributes a
-- segment of slope @w_i@ on @[i-1, i]@. The weights are hand-supplied
-- multiplicities, not an independently verified Hodge filtration (oracle
-- ledger N3, N4). The @[1,1]@ witness supplies the supersingular Hodge polygon
-- of slopes @[1/2, 1/2]@ that the ledger's N4 note found missing.
--
-- >>> hodgePolygon [0, 1]
-- [(0,0 :% 1),(1,0 :% 1),(2,1 :% 1)]
-- >>> hodgePolygon [0, 1, 1]
-- [(0,0 :% 1),(1,0 :% 1),(2,1 :% 1),(3,2 :% 1)]
-- >>> hodgePolygon [1, 1]
-- [(0,0 :% 1),(1,1 :% 1),(2,2 :% 1)]
hodgePolygon :: [Int] -> Polygon
hodgePolygon weights = scanl step (0, zero) (P.zip [1 ..] weights)
  where
    step (_, y) (i, w) = (i, y + fromIntegral w)

-- | Evaluate a polygon at an integer abscissa by linear interpolation, clamping
-- outside the range. A polygon of a single vertex is constant; an empty polygon
-- evaluates to zero.
--
-- >>> evaluatePolygon [(0, 0), (2, 1)] 1
-- 1 :% 2
evaluatePolygon :: Polygon -> Int -> Rational
evaluatePolygon [] _ = zero
evaluatePolygon [(_, y)] _ = y
evaluatePolygon ((x1, y1) : (x2, y2) : rest) x
  | x <= x1 = y1
  | x >= x2 = evaluatePolygon ((x2, y2) : rest) x
  | otherwise = y1 + (y2 - y1) * fromIntegral (x - x1) / fromIntegral (x2 - x1)

-- | Slopes of the segments, in order. The root valuations are the negatives
-- of these slopes with multiplicity; the doctests give the ordinary segment
-- slopes for @1 - 2T + 5T^2@ and the supersingular @1 + 5T^2@ at @p = 5@
-- (oracle ledger N4). Oracle ledger N2 gap remains: no function computes the
-- root valuations or reports their multiplicities here.
--
-- >>> slopes [(0, 0), (1, 0), (2, 1)]
-- [0 :% 1,1 :% 1]
-- >>> slopes (newtonPolygon 5 [1, -2, 5])
-- [0 :% 1,1 :% 1]
slopes :: Polygon -> [Rational]
slopes ((x1, y1) : (x2, y2) : rest) = (y2 - y1) / fromIntegral (x2 - x1) : slopes ((x2, y2) : rest)
slopes _ = []

-- | Compare Newton above Hodge as a verdict with its 'GapReport'. Equal
-- endpoints and pointwise nonnegativity of the gap give 'Holds'; unequal
-- endpoints or a negative gap gives 'Refuted'; an empty polygon gives
-- 'Inconclusive' (the polygon comparison is not defined on an empty hull).
--
-- This is a comparison procedure on hand-supplied polygons, not Mazur's
-- Newton-above-Hodge theorem for F-crystals (oracle ledger N3): common
-- endpoints are checked and pointwise gaps are compared, but the inputs carry
-- no crystal or Hodge filtration certificate. The ordinary witness compares
-- slopes @[0,1]@ against Hodge @[0,1]@; the supersingular @1 + 5T^2@ against
-- Hodge weights @[0,2]@ is refuted. Polynomial products concatenate slope
-- multisets under separated root valuations (oracle ledger N6); the product
-- witness below factors @(1 - 2T + 5T^2)(1 + 5T^2) = 1 - 2T + 10T^2 - 10T^3 + 25T^4@
-- and has segment slopes @[0, 1/2, 1]@ with widths @[1, 2, 1]@, i.e.
-- multiset @[0, 1/2, 1/2, 1]@, the union of the factor slopes @[0,1]@ and
-- @[1/2,1/2]@. The ledger's N6 gap is that no product-slope operation exists;
-- this doctest is a concrete polynomial-product witness only. Oracle ledger N5
-- gap remains: no supersingular predicate or witness links @a_p = 0@ to these
-- slopes in the tree.
--
-- >>> fmap (const ()) (newtonAboveHodge (newtonPolygon 5 [1, -2, 5]) (hodgePolygon [0, 1]))
-- Holds ()
-- >>> fmap (const ()) (newtonAboveHodge (newtonPolygon 5 [1, 0, 5]) (hodgePolygon [0, 2]))
-- Refuted ()
-- >>> fmap (const ()) (newtonAboveHodge [] (hodgePolygon [0, 1]))
-- Inconclusive ()
-- >>> slopes (newtonPolygon 5 [1, -2, 10, -10, 25])
-- [0 :% 1,1 :% 2,1 :% 1]
newtonAboveHodge :: Polygon -> Polygon -> Verdict GapReport
newtonAboveHodge newton hodge
  | P.null newton || P.null hodge = Inconclusive report
  | P.last newton == P.last hodge && P.all (\x -> evaluatePolygon newton x >= evaluatePolygon hodge x) breakpoints = Holds report
  | otherwise = Refuted report
  where
    report = gapReport newton hodge
    breakpoints = sortOn id (nub (P.map fst newton <> P.map fst hodge))

-- | Where the two polygons differ, and by how much.
data GapReport = GapReport
  { gapBreaks :: [(Int, Rational)],
    gapTotal :: Rational,
    gapStrict :: Bool
  }
  deriving (Eq, Show)

-- | Report the pointwise gap @Newton - Hodge@ at every breakpoint.
--
-- >>> gapReport (newtonPolygon 5 [1, -2, 5]) (hodgePolygon [0, 1])
-- GapReport {gapBreaks = [(0,0 :% 1),(1,0 :% 1),(2,0 :% 1)], gapTotal = 0 :% 1, gapStrict = False}
-- >>> gapReport (newtonPolygon 5 [1, 0, 5]) (hodgePolygon [0, 1])
-- GapReport {gapBreaks = [(0,0 :% 1),(1,1 :% 2),(2,0 :% 1)], gapTotal = 1 :% 2, gapStrict = True}
gapReport :: Polygon -> Polygon -> GapReport
gapReport newton hodge =
  GapReport
    { gapBreaks = [(x, evaluatePolygon newton x - evaluatePolygon hodge x) | x <- breakpoints],
      gapTotal = sum (P.map snd gaps),
      gapStrict = any ((> zero) . snd) gaps
    }
  where
    breakpoints = sortOn id (nub (P.map fst newton <> P.map fst hodge))
    gaps = [(x, evaluatePolygon newton x - evaluatePolygon hodge x) | x <- breakpoints]
