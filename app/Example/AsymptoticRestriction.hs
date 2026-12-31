{-# LANGUAGE RebindableSyntax #-}

-- | example-asymptotic-restriction ⟜ functional obstructions as Refuted
-- verdicts and unrefuted finite samples as Inconclusive.
--
-- @--mutant sample-as-proof@ treats an 'Inconclusive' forward screen as a
-- certificate that demand is below supply, which the witnesses reject.
module Main (main) where

import ATG.Functional
import ATG.Restriction
import ATG.Verdict
import Example.PolytopeData
import NumHask.Prelude
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hPutStrLn, stderr)
import Text.Printf (printf)
import Prelude qualified as P

data Mutant
  = Exact
  | SampleAsProof
  deriving (Eq, Show)

data Check = Check String Bool

uniformWeights :: Triple Double
uniformWeights = Triple (1 / 3) (1 / 3) (1 / 3)

axis2Weights :: Triple Double
axis2Weights = Triple 0 (1 / 2) (1 / 2)

quantumPair :: String -> MomentPolytope Double -> MomentPolytope Double -> FunctionalPair
quantumPair name demand supply = FunctionalPair name (evaluate demand) (evaluate supply)
  where
    evaluate polytope weights = entropyValue $ quantumResult $ quantumEntropy weights polytope

ghzWPair :: FunctionalPair
ghzWPair = quantumPair "uniform and simplex quantum functionals" ghzPolytope wPolytope

wGhzPair :: FunctionalPair
wGhzPair = quantumPair "uniform and simplex quantum functionals" wPolytope ghzPolytope

t10T11Pair :: FunctionalPair
t10T11Pair = quantumPair "Nurmiev T10/T11 quantum functionals" t10Polytope t11Polytope

wWPair :: FunctionalPair
wWPair = quantumPair "identical W quantum functionals" wPolytope wPolytope

simplex :: [Triple Double]
simplex = fmap (fmap fromRatio) (simplexWeights 3)

midpoint :: Triple Double -> Triple Double -> Triple Double
midpoint = liftA2 (\a b -> (a + b) / 2)

-- | A screen settles "demand <= supply" only for Holds. No finite screen
-- returns Holds here, so Exact rejects unrefuted samples as proofs; the mutant
-- accepts Inconclusive and mistakes absence of sampled obstruction for proof.
settled :: Mutant -> Verdict ScreenEvidence -> Bool
settled Exact v = isHolds v
settled SampleAsProof v = isHolds v || isInconclusive v

checks :: Mutant -> PairScreen -> PairScreen -> PairScreen -> PairScreen -> (Triple Double, Triple Double) -> [Check]
checks mutant ghzW wGhz wW t10T11 (left, right) =
  [ Check
      "GHZ demand from W supply is refuted at uniform weights"
      ( case forwardScreen ghzW of
          Refuted evidence ->
            P.any (\obstruction -> obstructionWeights obstruction == uniformWeights && obstructionDemand obstruction > obstructionSupply obstruction) (screenObstructions evidence)
          _ -> False
      ),
    Check
      "W demand from GHZ supply has forward Inconclusive and backward Refuted"
      ( case (forwardScreen wGhz, backwardScreen wGhz) of
          (Inconclusive fEv, Refuted _) -> null (screenObstructions fEv)
          _ -> False
      ),
    Check
      "published T10/T11 crossings refute both directions (incomparable)"
      (isRefuted (forwardScreen t10T11) && isRefuted (backwardScreen t10T11)),
    Check
      "identical W screens are inconclusive both ways, and inconclusive is not a proof"
      ( isInconclusive (forwardScreen wW)
          && isInconclusive (backwardScreen wW)
          && not (settled mutant (forwardScreen wW))
          && not (settled mutant (forwardScreen wGhz))
      ),
    Check
      "crossing refinement retains opposite signs in a tight bracket"
      (functionalDifference t10T11Pair left * functionalDifference t10T11Pair right <= 0 && sum (fmap abs (liftA2 (-) right left)) < 0.001),
    Check
      "the crossing midpoint separates T10 and T11"
      (abs (functionalDifference t10T11Pair (midpoint left right)) < 0.01)
  ]

main :: IO ()
main = do
  args <- getArgs
  mutant <- case args of
    [] -> pure Exact
    ["--mutant", "sample-as-proof"] -> pure SampleAsProof
    _ -> hPutStrLn stderr "usage: example-asymptotic-restriction [--mutant sample-as-proof]" >> exitFailure
  let ghzW = screenPair 1e-7 [ghzWPair] simplex
      wGhz = screenPair 1e-7 [wGhzPair] simplex
      wW = screenPair 1e-7 [wWPair] simplex
      t10T11 = screenPair 1e-7 [t10T11Pair] [uniformWeights, axis2Weights]
      bracket = refineCrossing 12 t10T11Pair uniformWeights axis2Weights
      results = checks mutant ghzW wGhz wW t10T11 bracket
  mapM_ (\(Check name ok) -> putStrLn ((if ok then "PASS " else "FAIL ") <> name)) results
  printf "GHZ from W forward: %s; W from GHZ forward: %s; W from W forward: %s; T10/T11 forward: %s\n" (verdictLabel (forwardScreen ghzW)) (verdictLabel (forwardScreen wGhz)) (verdictLabel (forwardScreen wW)) (verdictLabel (forwardScreen t10T11))
  case forwardScreen ghzW of
    Refuted (ScreenEvidence _ _ (obstruction : _)) -> printf "GHZ/W obstruction: demand %.12f supply %.12f\n" (obstructionDemand obstruction) (obstructionSupply obstruction)
    _ -> pure ()
  printf "T10/T11 crossing differences: %.12f %.12f\n" (functionalDifference t10T11Pair uniformWeights) (functionalDifference t10T11Pair axis2Weights)
  if all (\(Check _ ok) -> ok) results
    then putStrLn "asymptotic restriction witnesses passed"
    else hPutStrLn stderr "asymptotic restriction witnesses failed" >> exitFailure
