{-# LANGUAGE RebindableSyntax #-}

-- | example-frobenius ⟜ exact Euler truncations, genus-one purity certificates
-- and Newton-Hodge comparisons with three-way verdicts.
--
-- Default run ⟜ exact witnesses, including all three 'Verdict' outcomes on
-- real evaluators and the bridge from curve numerators to Euler local factors.
-- Mutants:
-- @--mutant euler@ corrupts a local factor coefficient so the zeta Euler
-- certificate is refuted rather than verified;
-- @--mutant conflate@ treats an 'Inconclusive' sample verdict as settling a
-- claim, which the inconclusive-verdict checks reject. Both must fail.
module Main (main) where

import ATG.Laurent
import ATG.NewtonHodge
import ATG.Verdict
import ATG.Weil
import NumHask.Prelude
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hPutStrLn, stderr)
import Prelude qualified as P

data Mutant
  = Exact
  | EulerCorrupt
  | ConflateInconclusive
  deriving (Eq, Show)

data Check = Check String Bool

primesTo :: Integer -> [Integer]
primesTo n = [k | k <- [2 .. n], P.all (\d -> k `P.mod` d /= 0) [2 .. isqrt k]]
  where
    isqrt m = P.last [r | r <- [0 .. m], r * r <= m]

-- | Whether a verdict settles a claim as verified. The mutant wrongly accepts
-- every verdict, including 'Inconclusive'.
settles :: Mutant -> Verdict a -> Bool
settles ConflateInconclusive = const True
settles _ = isHolds

eulerFactors :: Mutant -> [LocalFactor]
eulerFactors mutant = [lf | p <- primesTo 40, Just lf <- [localFactor p (polyAt p)]]
  where
    polyAt p
      | mutant == EulerCorrupt && p == 2 = [1, -2]
      | otherwise = [1, -1]

zetaOracle :: [(Integer, Rational)]
zetaOracle = [(n, 1) | n <- [1 .. 40]]

sweepCurves :: [Curve]
sweepCurves =
  [ Curve p a b
  | p <- [5, 7, 11, 13],
    a <- [0 .. p - 1],
    b <- [0 .. p - 1],
    (4 * a * a * a + 27 * b * b) `P.mod` p /= 0
  ]

ordinaryNewton, supersingularNewton, hodgePolygon01 :: Polygon
ordinaryNewton = newtonPolygon 5 [1, -2, 5]
supersingularNewton = newtonPolygon 5 [1, 0, 5]
hodgePolygon01 = hodgePolygon [0, 1]

checks :: Mutant -> [Check]
checks mutant =
  [ Check
      "zeta Euler truncation to 40 certifies against the all-ones oracle"
      (isHolds zetaVerdict && coefficients == zetaOracle),
    Check
      "an incomplete computed series is inconclusive at the first missing index"
      (inconclusiveVerdict == Inconclusive 11 && not (isRefuted inconclusiveVerdict)),
    Check
      "a wrong coefficient refutes at the exact first disagreeing index"
      (refutedVerdict == Refuted 4),
    Check
      "only a Holds verdict settles the zeta certificate, and inconclusive does not settle it"
      (settles mutant zetaVerdict && not (settles mutant inconclusiveVerdict) && not (settles mutant refutedVerdict)),
    Check
      "a curve numerator builds a local factor at its prime norm"
      (fmap localPoly (localFactor 5 (P.map fromIntegral (characteristicPolynomial (Curve 5 1 0)))) == Just [1, -2, 5]),
    Check
      "log-form Euler product equals reciprocal series at both test factors"
      (P.all agreeLocal localFactors),
    Check
      "genus-one purity on y^2 = x^3 + x over F_5 verifies with discriminant -16"
      ( case certifyPurity (Curve 5 1 0) of
          Holds cert ->
            certificatePurity cert
              && certificateFunctional cert
              && certificatePoints cert == 4
              && certificateTrace cert == 2
              && certificateDiscriminant cert == (-16)
          _ -> False
      ),
    Check
      "Hasse sweep: every curve over F_5, F_7, F_11, F_13 certifies"
      (P.all (\c -> isHolds (certifyPurity c)) sweepCurves),
    Check
      "certifyGenusOne refutes an over-trace numerator and is inconclusive off prime modulus"
      (isRefuted (certifyGenusOne 5 [1, -5, 5]) && isInconclusive (certifyGenusOne 4 [1, -2, 4])),
    Check
      "Newton above Hodge holds for ordinary and supersingular with the right gaps"
      ( isHolds (newtonAboveHodge ordinaryNewton hodgePolygon01)
          && isHolds (newtonAboveHodge supersingularNewton hodgePolygon01)
          && not (gapStrict (gapReport ordinaryNewton hodgePolygon01))
          && gapStrict (gapReport supersingularNewton hodgePolygon01)
          && gapTotal (gapReport supersingularNewton hodgePolygon01) == 1 / 2
      ),
    Check
      "a raised Hodge polygon is refuted with a negative breakpoint gap and an empty polygon is inconclusive"
      (raisedRefuted && isInconclusive (newtonAboveHodge [] hodgePolygon01))
  ]
  where
    coefficients = eulerCoefficients (eulerFactors mutant) 40
    zetaVerdict = certifyEuler coefficients zetaOracle
    inconclusiveVerdict = certifyEuler (P.takeWhile (\(n, _) -> n <= 10) coefficients) zetaOracle
    refutedVerdict = certifyEuler (P.map corruptEntry coefficients) zetaOracle
    corruptEntry (n, value) = if n == 4 then (n, value + 1) else (n, value)
    localFactors = [[1, -2, 5], [1, 3, 2]] :: [[Rational]]
    agreeLocal q =
      let sums = newtonPowerSums q depth
          logForm = expSeries [sums P.!! (k - 1) / fromIntegral k | k <- [1 .. depth]] depth
       in logForm == inverseSeries q depth
    depth = 6
    raisedRefuted = case newtonAboveHodge supersingularNewton (hodgePolygon [0, 2]) of
      Refuted report -> P.minimum (P.map snd (gapBreaks report)) < 0
      _ -> False

main :: IO ()
main = do
  args <- getArgs
  mutant <- case args of
    [] -> pure Exact
    ["--mutant", "euler"] -> pure EulerCorrupt
    ["--mutant", "conflate"] -> pure ConflateInconclusive
    _ -> hPutStrLn stderr "usage: example-frobenius [--mutant euler | --mutant conflate]" >> exitFailure
  let results = checks mutant
  mapM_ (\(Check name ok) -> putStrLn ((if ok then "PASS " else "FAIL ") <> name)) results
  putStrLn ("curves in Hasse sweep: " <> show (length sweepCurves))
  if P.all (\(Check _ ok) -> ok) results
    then putStrLn "frobenius witnesses passed"
    else hPutStrLn stderr "frobenius witnesses failed" >> exitFailure
