{-# LANGUAGE RebindableSyntax #-}

-- | example-pressure ⟜ pressure over cuts (BSD Definition 8.40) on a finite
-- cut lattice.
--
-- @--mutant free-targets@ drops the target-cut penalties and must fail.
module Main (main) where

import NumHask.ATG.Pressure
import NumHask.Prelude
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hPutStrLn, stderr)
import Prelude qualified as P

data Mutant
  = Exact
  | FreeTargets
  deriving (Eq, Show)

data Check = Check String Bool

y, target :: Cut
y = cut [0, 1, 2]
target = cut [0, 1]

degree :: Cut -> Rational
degree = atomicDegree [(0, -4), (1, -1), (2, 2)]

neutral :: Cut -> Rational
neutral x = if cutRank x == 0 then 0 else -1

tilted :: Cut -> Rational
tilted x = degree x + (1 / 2) * fromIntegral (cutRank x)

targetsFor :: Mutant -> [(Cut, Rational)]
targetsFor mutant = case mutant of
  Exact -> [(target, 3 / 2)]
  FreeTargets -> []

pressureFor :: Mutant -> Rational -> Rational
pressureFor mutant = pressureOverCuts degree y (targetsFor mutant)

optimisersFor :: Mutant -> Rational -> [Cut]
optimisersFor mutant = maximisingCuts degree y (targetsFor mutant)

checks :: Mutant -> [Check]
checks mutant =
  [ Check
      "the target penalty suppresses the t = -1 cut (pressure 0 rather than 1)"
      (pressureFor mutant (-1) == 0),
    Check
      "the t = 2 pressure is 7/2 with unique optimiser Cut [1,2]"
      (pressureFor mutant 2 == 7 / 2 && optimisersFor mutant 2 == [cut [1, 2]]),
    Check
      "the convex curve has optimiser ranks 0, 1, 2, 3 across thresholds"
      ( optimisersFor mutant (-1) == [cut []]
          && optimisersFor mutant 0 == [cut [2]]
          && optimisersFor mutant 2 == [cut [1, 2]]
          && optimisersFor mutant 5 == [cut [0, 1, 2]]
      ),
    Check
      "the pressure values are 0, 1/2, 7/2, 21/2 at t = -1, 0, 2, 5"
      ( pressureFor mutant (-1) == 0
          && pressureFor mutant 0 == 1 / 2
          && pressureFor mutant 2 == 7 / 2
          && pressureFor mutant 5 == 21 / 2
      ),
    Check
      "zero-target truncation gives (w - l)+ |U0| = 6 or 0"
      ( pressureOverCuts (const 0) y [] 2 == 6
          && pressureOverCuts (const 0) y [] (-2) == 0
      ),
    Check
      "tensoring with a rank-one factor shifts the tilt by its degree"
      ( pressureOverCuts tilted y (targetsFor mutant) 2
          == pressureOverCuts degree y (targetsFor mutant) (5 / 2)
      ),
    Check
      "a non-additive supermodular neutral degree maximises at the full cut"
      ( isSupermodularOn (subcuts y) neutral
          && isNeutralOn (subcuts y) neutral
          && pressureOverCuts neutral y [] (1 / 2) == 1 / 2
          && pressureOverCuts neutral y [] (1 / 5) == 0
      ),
    Check
      "the additive toy degree is supermodular on the cut lattice"
      (isSupermodularOn (subcuts y) degree)
  ]

main :: IO ()
main = do
  args <- getArgs
  mutant <- case args of
    [] -> pure Exact
    ["--mutant", "free-targets"] -> pure FreeTargets
    _ -> hPutStrLn stderr "usage: example-pressure [--mutant free-targets]" >> exitFailure
  let results = checks mutant
  mapM_ (\(Check name ok) -> putStrLn ((if ok then "PASS " else "FAIL ") <> name)) results
  putStrLn ("pressure at t = 2: " <> show (pressureFor mutant 2))
  putStrLn ("optimisers at t = 2: " <> show (optimisersFor mutant 2))
  if P.all (\(Check _ ok) -> ok) results
    then putStrLn "pressure-over-cuts witnesses passed"
    else hPutStrLn stderr "pressure-over-cuts witnesses failed" >> exitFailure
