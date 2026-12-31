{-# LANGUAGE RebindableSyntax #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}

-- | Placed tensors and wire-network prices.
module ATG.Price
  ( Price (..),
    priceTensor,
    priceJoin,
    smoothPriceJoin,
    Placed (..),
    restrictPlaced,
    Wire,
    wire,
    wireSites,
    wireDimension,
    wirePrice,
    networkPrice,
  )
where

import ATG.Planar (placementWidth, validPlacement)
import ATG.Spectral (smoothMaximum)
import ATG.Tensor (LocalMaps, restrict)
import Data.List.NonEmpty (NonEmpty (..))
import NumHask.Array.Fixed qualified as F
import NumHask.Array.Shape qualified as S
import NumHask.Prelude
import NumHask.Space.Point (Point)

-- $setup
-- >>> :m -Prelude
-- >>> :set -XRebindableSyntax
-- >>> :set -XDataKinds
-- >>> import Data.List.NonEmpty (NonEmpty (..))
-- >>> import NumHask.Prelude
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

-- | Sum the prices of independent wires.
networkPrice :: [Wire] -> Double
networkPrice = sum . fmap wirePrice

-- | Exact logarithmic price in bits: @priceBits = log_2@ of a multiplicative
-- spectral value. Unit price is @0@ bits; multiplying constituents adds bits.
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
priceTensor :: Price -> Price -> Price
priceTensor (Price a) (Price b) = Price (a + b)

instance Semigroup Price where
  (<>) = priceTensor

instance Monoid Price where
  mempty = Price 0

-- | Join (alternative branch) of log prices: the larger value exponent.
-- Idempotent, commutative, associative, and distributes with 'priceTensor'.
--
-- >>> priceJoin (Price 3) (Price (5 / 2))
-- Price {priceBits = 3 :% 1}
priceJoin :: Price -> Price -> Price
priceJoin (Price a) (Price b) = Price (max a b)

-- | Smooth join of log prices in bits, with 'smoothMaximum' as the numerical
-- witness. Scale zero is the hard maximum and agrees with folding 'priceJoin'.
--
-- >>> smoothPriceJoin 0 (Price 2 :| [Price 5, Price (7 / 2)])
-- Just 5.0
-- >>> smoothPriceJoin 0 (Price (1 / 3) :| [Price (2 / 3)]) == Just (2 / 3 :: Double)
-- True
smoothPriceJoin :: Double -> NonEmpty Price -> Maybe Double
smoothPriceJoin scale values = smoothMaximum scale (fmap (fromRatio . priceBits) values)
