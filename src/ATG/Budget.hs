{-# LANGUAGE RebindableSyntax #-}

-- | Fixed-instance certified-estimate budget checks.
--
-- Paper I, Theorem 2.2 (@preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex:1173-1202@)
-- and the guide (@guide/guide.tex:215-227@): for a fixed instance with
-- normalized place weights @n_v = [F_v:Q_{v|Q}]/[F:Q]@, local error budgets
-- @a_v > 0@, price saving @delta > 0@ and projective height @h(T)@, the
-- conclusion is
--
-- @sum_{v in S} n_v a_v <= h(T).@
--
-- This module checks that finite arithmetic inequality exactly for the supplied
-- fixed instance. The existence of approximants @D_{v,k}@ for arbitrarily
-- large @k@ is an external premise and is not verified here; @delta@ is the
-- positive price saving premise and does not enter the inequality itself.
-- 'checkFixedBudget' certifies only THIS fixed instance and never the
-- universal all-@k@ theorem. Oracle ledger P2.
module ATG.Budget
  ( FixedBudget (..),
    FixedBudgetReport (..),
    FixedBudgetOutcome (..),
    fixedWeightedErrorSum,
    checkFixedBudget,
  )
where

import ATG.Verdict (Verdict (..))
import Data.List.NonEmpty (NonEmpty (..))
import NumHask.Prelude
import NumHask.Space.Ball (Ball, exactBall)

-- $setup
-- >>> :m -Prelude
-- >>> :set -XRebindableSyntax
-- >>> import NumHask.Prelude
-- >>> import ATG.Budget
-- >>> import ATG.Verdict
-- >>> import Data.List.NonEmpty (NonEmpty (..))
-- >>> import NumHask.Space.Ball

-- | One fixed instance's normalized local weights, local error budgets,
-- projective height and positive price saving. The fixed @k@, @T@ and
-- approximants @D_{v,k}@ are external witnesses; this record carries the
-- finite arithmetic summary whose inequality is checked.
data FixedBudget = FixedBudget
  { fbWeights :: NonEmpty Rational,
    fbErrors :: NonEmpty Rational,
    fbHeight :: Rational,
    fbSaving :: Rational
  }
  deriving (Eq, Show)

-- | Exact arithmetic report for a checked fixed instance: the weighted error
-- sum, the supplied height and the exact margin ball @h(T) - sum n_v a_v@.
data FixedBudgetReport = FixedBudgetReport
  { fbWeightedError :: Rational,
    fbReportedHeight :: Rational,
    fbMargin :: Ball Rational
  }
  deriving (Eq, Show)

-- | Outcome of a fixed-instance budget check: the arithmetic report when the
-- premises hold, or an explicit premise failure (mismatched lists, nonpositive
-- weights/errors/saving, non-normalized weight sum above one, or negative
-- height).
data FixedBudgetOutcome
  = FixedBudgetChecked FixedBudgetReport
  | FixedBudgetPremiseFailed
  deriving (Eq, Show)

-- | Validate the supplied fixed-instance premises and compute the exact
-- weighted error sum @sum_v n_v a_v@.
--
-- >>> fixedWeightedErrorSum (FixedBudget (1 / 2 :| [1 / 2]) (2 :| [4]) 5 1)
-- Just (3 :% 1)
-- >>> fixedWeightedErrorSum (FixedBudget (1 / 2 :| [1 / 2]) (2 :| [4]) 5 0)
-- Nothing
fixedWeightedErrorSum :: FixedBudget -> Maybe Rational
fixedWeightedErrorSum budget
  | not valid = Nothing
  | otherwise = Just (sum (zipWith (*) weights errors))
  where
    weights = toList (fbWeights budget)
    errors = toList (fbErrors budget)
    weightSum = sum weights
    valid =
      length weights == length errors
        && all (\weight -> weight > 0 && weight <= 1) weights
        && weightSum <= 1
        && all (> 0) errors
        && fbHeight budget >= 0
        && fbSaving budget > 0

-- | Check the fixed-instance certified-estimate budget @sum_{v in S} n_v a_v
-- <= h(T)@ from Paper I, Theorem 2.2 (I/paper.tex:1173-1202; guide:215-227).
-- The payload margin is exact ('exactBall' of a rational). @Holds@ certifies
-- only this fixed instance, never the universal all-@k@ theorem;
-- @Refuted@ exhibits a strict arithmetic violation for this instance;
-- @Inconclusive FixedBudgetPremiseFailed@ reports invalid supplied premises.
-- If exposed through 'Reduction', @liftHolds@/@liftRefuted@ lift only THIS
-- fixed instance, never the all-@k@ theorem. The positive price saving
-- @delta@ is validated as a premise and is distinct from the error budgets
-- @a_v@ and the checked height inequality.
--
-- >>> let valid = FixedBudget (1 / 2 :| [1 / 2]) (2 :| [4]) 5 1
-- >>> isHolds (checkFixedBudget valid)
-- True
-- >>> fixedWeightedErrorSum valid
-- Just (3 :% 1)
-- >>> let boundary = FixedBudget (1 / 2 :| [1 / 2]) (4 :| [6]) 5 1
-- >>> isHolds (checkFixedBudget boundary)
-- True
-- >>> let violating = FixedBudget (1 / 2 :| [1 / 2]) (4 :| [8]) 5 1
-- >>> case checkFixedBudget violating of Refuted (FixedBudgetChecked report) -> fbMargin report == exactBall (-1); _ -> False
-- True
-- >>> isInconclusive (checkFixedBudget valid {fbSaving = 0})
-- True
-- >>> fixedWeightedErrorSum valid {fbWeights = 1 :| [1]}
-- Nothing
-- >>> let weighted = FixedBudget (1 / 4 :| [1 / 4]) (4 :| [8]) 4 1
-- >>> isHolds (checkFixedBudget weighted) && sum (toList (fbErrors weighted)) > fbHeight weighted
-- True
checkFixedBudget :: FixedBudget -> Verdict FixedBudgetOutcome
checkFixedBudget budget = case fixedWeightedErrorSum budget of
  Nothing -> Inconclusive FixedBudgetPremiseFailed
  Just weighted
    | weighted <= fbHeight budget ->
        Holds (FixedBudgetChecked (report weighted))
    | otherwise ->
        Refuted (FixedBudgetChecked (report weighted))
  where
    report weighted =
      FixedBudgetReport
        { fbWeightedError = weighted,
          fbReportedHeight = fbHeight budget,
          fbMargin = exactBall (fbHeight budget - weighted)
        }
