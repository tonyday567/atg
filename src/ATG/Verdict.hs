{-# LANGUAGE DeriveTraversable #-}
{-# LANGUAGE RebindableSyntax #-}

-- | Three-way verdicts for claim evaluators: a certificate, a counterexample,
-- or an unsettled finite check.
--
-- 'Maybe' and 'Bool' collapse distinct outcomes. An exact certificate check
-- either verifies its witness ('Holds') or exhibits a mismatch ('Refuted'); a
-- finite sample search that finds no counterexample has only checked a sample
-- ('Inconclusive'), which is neither a proof nor a refutation. This residual
-- discipline also governs finite 'ATG.Spectral.LawWitness' tests (oracle
-- ledger B2).
--
-- 'Maybe' remains the right return type for input validation and partial
-- numerical formulas (malformed parameters, non-prime moduli where a function
-- is undefined, or breakpoints where no single slope exists). 'Verdict' is for
-- claims and certificates, where "not found" and "false" must not share a
-- constructor.
module ATG.Verdict
  ( Verdict (..),
    isHolds,
    isRefuted,
    isInconclusive,
    verdictLabel,
    bindVerdict,
  )
where

import NumHask.Prelude

-- $setup
-- >>> :m -Prelude
-- >>> :set -XRebindableSyntax
-- >>> import NumHask.Prelude
-- >>> import ATG.Verdict

-- | Outcome of evaluating a claim: a witness, a counterexample, or a residual
-- record of what was checked without settling the claim.
data Verdict a
  = Holds a
  | Refuted a
  | Inconclusive a
  deriving (Eq, Show, Functor, Foldable, Traversable)

-- | Whether the claim was verified with a witness.
--
-- >>> isHolds (Holds (2 :: Int))
-- True
-- >>> isHolds (Inconclusive (0 :: Int))
-- False
isHolds :: Verdict a -> Bool
isHolds (Holds _) = True
isHolds _ = False

-- | Whether a counterexample refuted the claim.
--
-- >>> isRefuted (Refuted "obstruction")
-- True
-- >>> isRefuted (Inconclusive "sampled only")
-- False
isRefuted :: Verdict a -> Bool
isRefuted (Refuted _) = True
isRefuted _ = False

-- | Whether the check was inconclusive.
--
-- >>> isInconclusive (Inconclusive ([3] :: [Int]))
-- True
isInconclusive :: Verdict a -> Bool
isInconclusive (Inconclusive _) = True
isInconclusive _ = False

-- | Short constructor label, useful in reports and ranked tables.
--
-- >>> verdictLabel (Inconclusive ())
-- "Inconclusive"
verdictLabel :: Verdict a -> String
verdictLabel (Holds _) = "Holds"
verdictLabel (Refuted _) = "Refuted"
verdictLabel (Inconclusive _) = "Inconclusive"

-- | Thread a successful witness into the next check, carrying a refutation or
-- an inconclusive residual out unchanged. This is the iteration trace step for
-- a fixed residual type; it is deliberately not a 'Monad' instance.
--
-- >>> bindVerdict (Holds (2 :: Int)) (\x -> Holds (x + 1))
-- Holds 3
-- >>> bindVerdict (Inconclusive (7 :: Int)) (\x -> Holds (x + 1))
-- Inconclusive 7
-- >>> bindVerdict (Refuted (7 :: Int)) (\x -> Holds (x + 1))
-- Refuted 7
--
-- The last two witnesses distinguish short-circuiting from applying the next
-- check to every constructor.
bindVerdict :: Verdict a -> (a -> Verdict a) -> Verdict a
bindVerdict (Holds a) f = f a
bindVerdict (Refuted a) _ = Refuted a
bindVerdict (Inconclusive a) _ = Inconclusive a
