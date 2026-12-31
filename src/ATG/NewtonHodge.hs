{-# LANGUAGE RebindableSyntax #-}

-- | Newton polygons of integer polynomials, Hodge polygons from weight
-- multiplicities, and the exact comparison Newton above Hodge (Mazur's
-- inequality for the modeled polygons).
--
-- The Newton polygon of @f = sum c_i T^i@ over Q_p has vertices at
-- @(i, v_p(c_i))@ for nonzero coefficients and its lower convex hull gives
-- slope segments. The Hodge polygon is built from a multiplicity list of
-- weights. 'comparePolygons' checks equal endpoints and pointwise comparison
-- at every breakpoint of either polygon — sufficient for convex
-- piecewise-linear functions — returning 'Verdict' 'GapReport'.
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
--
-- >>> newtonPolygon 5 [1, -2, 5]
-- [(0,0 :% 1),(1,0 :% 1),(2,1 :% 1)]
-- >>> newtonPolygon 5 [1, 0, 5]
-- [(0,0 :% 1),(2,1 :% 1)]
newtonPolygon :: Integer -> [Integer] -> Polygon
newtonPolygon p coefficients =
  lowerHull [(i, valuation p c) | (i, c) <- P.zip [0 ..] coefficients, c /= 0]

-- | The Hodge polygon from a multiplicity list: weight @w_i@ contributes a
-- segment of slope @w_i@ on @[i-1, i]@.
--
-- >>> hodgePolygon [0, 1]
-- [(0,0 :% 1),(1,0 :% 1),(2,1 :% 1)]
-- >>> hodgePolygon [0, 1, 1]
-- [(0,0 :% 1),(1,0 :% 1),(2,1 :% 1),(3,2 :% 1)]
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

-- | Slopes of the segments, in order.
--
-- >>> slopes [(0, 0), (1, 0), (2, 1)]
-- [0 :% 1,1 :% 1]
slopes :: Polygon -> [Rational]
slopes ((x1, y1) : (x2, y2) : rest) = (y2 - y1) / fromIntegral (x2 - x1) : slopes ((x2, y2) : rest)
slopes _ = []

-- | Compare Newton above Hodge as a verdict with its 'GapReport'. Equal
-- endpoints and pointwise nonnegativity of the gap give 'Holds'; unequal
-- endpoints or a negative gap gives 'Refuted'; an empty polygon gives
-- 'Inconclusive' (the polygon comparison is not defined on an empty hull).
--
-- >>> fmap (const ()) (newtonAboveHodge (newtonPolygon 5 [1, -2, 5]) (hodgePolygon [0, 1]))
-- Holds ()
-- >>> fmap (const ()) (newtonAboveHodge (newtonPolygon 5 [1, 0, 5]) (hodgePolygon [0, 2]))
-- Refuted ()
-- >>> fmap (const ()) (newtonAboveHodge [] (hodgePolygon [0, 1]))
-- Inconclusive ()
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
