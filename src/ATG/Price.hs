{-# LANGUAGE RebindableSyntax #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}

-- | Placed tensors, wire-network prices and exact logarithmic value prices.
--
-- 'Price' stores a base-two logarithm of a multiplicative spectral value, not
-- the value itself: @Price b@ represents a value @v@ with @log_2 v = b@
-- (oracle ledger B4). Tensor composition adds these log units and joining
-- alternatives takes their maximum. This is separate from the planar 'Wire'
-- prices, whose widths and dimensions are computed in 'Double' by the legacy
-- calculator; 'wirePriceBall' is the exact rational/Ball planar path.
module ATG.Price
  ( Price (..),
    priceTensor,
    priceJoin,
    priceJoinBound,
    smoothPriceJoin,
    Placed (..),
    restrictPlaced,
    Wire,
    wire,
    wireSites,
    wireDimension,
    wirePrice,
    wirePriceBall,
    networkPrice,
  )
where

import ATG.Planar (placementWidth, placementWidthBall, validPlacement)
import ATG.Spectral (smoothMaximum)
import ATG.Tensor (LocalMaps, restrict)
import Data.List.NonEmpty (NonEmpty (..))
import NumHask.Array.Fixed qualified as F
import NumHask.Array.Shape qualified as S
import NumHask.Prelude
import NumHask.Space.Ball (Ball, exactBall, fromEndpoints)
import NumHask.Space.Point (Point)
import Prelude qualified as P

-- $setup
-- >>> :m -Prelude
-- >>> :set -XRebindableSyntax
-- >>> :set -XDataKinds
-- >>> import Data.List.NonEmpty (NonEmpty (..))
-- >>> import NumHask.Prelude
-- >>> import NumHask.Space.Ball (lowerBall, upperBall)
-- >>> import NumHask.Space.Point (Point (..))
-- >>> import ATG.Price

-- | A tensor with one planar point for each site.
data Placed s a = Placed
  { placedSites :: F.Array '[S.Eval (S.Rank s)] (Point Double),
    placedTensor :: F.Array s a
  }
  deriving (Eq)

-- | Restrict every tensor site while retaining its placement.
restrictPlaced :: (S.Eval (S.Rank s) ~ S.Eval (S.Rank t), Additive a, Multiplicative a) => LocalMaps s t a -> Placed s a -> Placed t a
restrictPlaced maps (Placed sites a) = Placed sites (restrict maps a)

-- | A shared finite label on a nonempty set of sites.
data Wire = Wire
  { wireSites :: NonEmpty (Point Double),
    wireDimension :: Int
  }
  deriving (Eq, Show)

-- | Construct a wire with a positive label dimension.
--
-- >>> wire (Point 0 0 :| [Point 3 4]) 0
-- Nothing
wire :: NonEmpty (Point Double) -> Int -> Maybe Wire
wire sites dimension
  | dimension <= 0 || not (validPlacement sites) = Nothing
  | otherwise = Just (Wire sites dimension)

-- | Log-base-two wire price: planar mean width times the label dimension's logarithm.
--
-- >>> let Just w = wire (Point 0 0 :| [Point 3 4]) 2
-- >>> wirePrice w
-- 5.0
wirePrice :: Wire -> Double
wirePrice (Wire sites dimension) = placementWidth sites * logBase 2 (fromIntegral dimension)

-- | Exact rational planar wire price in a 'Ball Rational'.
--
-- This is the exact/Ball companion of 'wirePrice' for rational planar sites:
-- 'placementWidthBall' encloses the planar mean width and the dimension term
-- uses a rational @log2@ enclosure. In bits, @W(S) log2 d@. The legacy 'Wire'
-- carrier remains 'Point Double' for existing examples; a nonpositive
-- dimension is invalid ('Nothing'). A general n-D or arbitrary-metric wire
-- width is not claimed.
--
-- >>> let Just b = wirePriceBall (Point 0 0 :| [Point 3 4]) 2
-- >>> (lowerBall b, upperBall b)
-- (5 :% 1,5 :% 1)
-- >>> wirePriceBall (Point 0 0 :| [Point 3 4]) 0
-- Nothing
wirePriceBall :: NonEmpty (Point Rational) -> Int -> Maybe (Ball Rational)
wirePriceBall sites dimension
  | dimension <= 0 = Nothing
  | otherwise = Just (placementWidthBall sites * log2Ball (fromIntegral dimension))

-- | Sum the prices of independent wires.
networkPrice :: [Wire] -> Double
networkPrice = sum . fmap wirePrice

-- | Exact logarithmic price in bits: @priceBits = log_2@ of a multiplicative
-- spectral value (oracle ledger B4). Unit price is @0@ bits; multiplying
-- constituents adds bits.
--
-- For additive *cost* budgets use the sign that makes larger cost larger in
-- your domain (negate bits to read a value price as a cost price); this type
-- keeps the valuation convention so 'priceJoin' is the maximum value branch
-- and 'smoothPriceJoin' uses 'smoothMaximum' directly.
newtype Price = Price
  { priceBits :: Rational
  }
  deriving (Eq, Ord, Show)

-- | Multiplication of constituents in log space: exponents (bits) add. The
-- unit is @Price 0@ and composition is associative.
--
-- >>> priceTensor (Price 2) (Price (3 / 2))
-- Price {priceBits = 7 :% 2}
-- >>> priceTensor (Price 0) (Price (7 / 3)) == Price (7 / 3)
-- True
-- >>> priceTensor (Price 1) (Price (7 / 3)) == Price (7 / 3)
-- False
-- >>> priceTensor (Price 1) (priceTensor (Price 2) (Price 4)) == priceTensor (priceTensor (Price 1) (Price 2)) (Price 4)
-- True
-- >>> priceTensor (Price 1) (Price 2) == Price 1
-- False
--
-- The second witness is the unit identity; the third is its non-unit
-- counterexample, so multiplication in place of addition cannot pass both.
-- The unequal associativity operands expose regrouping errors, and the last
-- comparison rejects a left-projection mutant.
priceTensor :: Price -> Price -> Price
priceTensor (Price a) (Price b) = Price (a + b)

instance Semigroup Price where
  (<>) = priceTensor

instance Monoid Price where
  mempty = Price 0

-- | numhask multiplicative instance: tensor composition of log prices adds
-- bits, with unit @Price 0@; agrees with the 'Semigroup'/'Monoid' methods.
instance Multiplicative Price where
  (*) = priceTensor
  one = Price 0

-- | Join (alternative branch) of log prices: the larger value exponent.
-- Idempotent, commutative, associative, and distributes with 'priceTensor'.
--
-- >>> priceJoin (Price 3) (Price (5 / 2))
-- Price {priceBits = 3 :% 1}
-- >>> priceJoin (Price 3) (Price 3) == Price 3
-- True
-- >>> priceJoin (Price 3) (Price 2) == priceJoin (Price 2) (Price 3)
-- True
-- >>> priceJoin (Price 1) (priceJoin (Price 3) (Price 2)) == priceJoin (priceJoin (Price 1) (Price 3)) (Price 2)
-- True
-- >>> priceTensor (Price 1) (priceJoin (Price 3) (Price 2)) == priceJoin (priceTensor (Price 1) (Price 3)) (priceTensor (Price 1) (Price 2))
-- True
-- >>> priceJoin (Price 3) (Price 2) == Price 2
-- False
--
-- The unequal branches make a minimum-for-maximum mutant fail the
-- distributivity witness and its explicit counterexample.
priceJoin :: Price -> Price -> Price
priceJoin (Price a) (Price b) = Price (max a b)

-- | numhask join instance: alternative branches join by the larger log price
-- (the bit maximum), matching 'priceJoin' and 'Semigroup'/'Monoid' laws.
instance JoinSemiLattice Price where
  (\/) = priceJoin

-- | Certified ordinary-sum bound for @n@ log prices in bits (oracle ledger P3).
--
-- Source ⟜ Euclid @build/prices.tex:125-128@ and the Dec 14 simultaneous
-- adelic comparison @main.tex:304-312@:
--
-- @
-- H(Σ_i T_i) ≤ δ log₂ Σ_i 2^(H(T_i)/δ)
--             ≤ max_i H(T_i) + δ log₂ #{i}
-- @
--
-- Units ⟜ @H@ and @δ@ are base-two log bits (same units as 'Price');
-- @δ ≥ 0@ is the placement scale. The first (soft) clause is the numerical
-- 'smoothPriceJoin' / 'smoothMaximum' half in 'Double'. This function is the
-- discrete cardinality clause: exact rational @max_i H(T_i)@ plus
-- @δ log₂ n@ enclosed in 'Ball Rational'. Since @log₂ n@ is irrational for
-- non-power-of-two @n@, the result is a Ball, not a 'Price' rational.
-- The rational @log₂@ enclosure uses @n^16@ (scale @16@), so @n = 3@ has the
-- interval @[25/16, 26/16]@; power-of-two @n@ and @n = 1@ are exact.
-- Negative @δ@ is outside the stated positive-scale formula and is rejected.
--
-- >>> priceJoinBound 1 (Price 3 :| []) == exactBall 3
-- True
-- >>> priceJoinBound 2 (Price 0 :| [Price 0]) == exactBall 2
-- True
-- >>> priceJoinBound 0 (Price 3 :| [Price 5, Price 2]) == exactBall 5
-- True
-- >>> let b = priceJoinBound 1 (Price 0 :| [Price 0, Price 0])
-- >>> (lowerBall b, upperBall b)
-- (25 :% 16,13 :% 8)
-- >>> upperBall (priceJoinBound 1 (Price 0 :| [Price 0, Price 0])) > priceBits (priceJoin (Price 0) (Price 0))
-- True
priceJoinBound :: Rational -> NonEmpty Price -> Ball Rational
priceJoinBound delta prices
  | delta < 0 = error "priceJoinBound: negative scale"
  | otherwise = exactBall peak + exactBall delta * log2Ball (fromIntegral (length prices))
  where
    peak = maximum (fmap priceBits prices)

-- | Rational enclosure of @log₂ n@ for positive integer @n@ at dyadic scale 16.
log2Ball :: Integer -> Ball Rational
log2Ball n
  | n <= 0 = error "log2Ball: nonpositive argument"
  | n == 1 = exactBall zero
  | n == power = exactBall (fromIntegral whole)
  | otherwise = fromEndpoints (ratio part) (ratio (part + 1))
  where
    scale = 16 :: Int
    powered = n P.^ scale
    part = floorLog2 powered
    whole = floorLog2 n
    power = 2 P.^ whole
    ratio value = fromIntegral value / fromIntegral scale

floorLog2 :: Integer -> Int
floorLog2 n = go n 0
  where
    go m k
      | m <= 1 = k
      | otherwise = go (m `P.div` 2) (k + 1)

-- | Smooth join of log prices in bits, with 'smoothMaximum' as the numerical
-- witness. Scale zero is the hard maximum and agrees with folding 'priceJoin'.
--
-- >>> smoothPriceJoin 0 (Price 2 :| [Price 5, Price (7 / 2)])
-- Just 5.0
-- >>> smoothPriceJoin 0 (Price (1 / 3) :| [Price (2 / 3)]) == Just (2 / 3 :: Double)
-- True
smoothPriceJoin :: Double -> NonEmpty Price -> Maybe Double
smoothPriceJoin scale values = smoothMaximum scale (fmap (fromRatio . priceBits) values)
