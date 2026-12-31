module Main (main) where

import Data.Char (isSpace)
import Data.List (stripPrefix)
import System.Directory (doesFileExist)
import System.Environment (getArgs, lookupEnv)
import System.Exit (ExitCode (..), exitFailure)
import System.Process (readProcessWithExitCode)

data Expect = Success | Failure
  deriving (Eq, Show)

data Oracle = Oracle
  { executable :: String,
    arguments :: [String],
    expectation :: Expect
  }

oracle :: String -> String -> Expect -> Oracle
oracle name argLine expect = Oracle name (words argLine) expect

oracles :: [Oracle]
oracles =
  [ oracle "example-tensor-geometry" "" Success,
    oracle "example-tensor-geometry" "--mutant unshifted" Failure,
    oracle "example-interpolation" "" Success,
    oracle "example-interpolation" "--mutant constant-basis" Failure,
    oracle "example-planar-geometry" "" Success,
    oracle "example-planar-geometry" "--mutant naive-overflow" Failure,
    oracle "example-two-error" "" Success,
    oracle "example-two-error" "--mutant free-denominators" Failure,
    oracle "example-arithmetic-transfer" "" Success,
    oracle "example-arithmetic-transfer" "--mutant floor-multiple" Failure,
    oracle "example-arithmetic-transfer" "--mutant entry-rounding" Failure,
    oracle "example-slice-rank" "" Success,
    oracle "example-slice-rank" "--mutant naive-wiring" Failure,
    oracle "example-slice-rank" "--mutant free-denominators" Failure,
    oracle "example-slice-rank" "--mutant trace-grid" Failure,
    oracle "example-applications" "" Success,
    oracle "example-applications" "--mutant free-inspection" Failure,
    oracle "example-applications" "--mutant erased-position" Failure,
    oracle "example-applications" "--mutant log-overhead" Failure,
    oracle "example-value" "" Success,
    oracle "example-value" "--mutant pooled-digits" Failure,
    oracle "example-value" "--mutant free-copies" Failure,
    oracle "example-value" "--mutant reduced-labels" Failure,
    oracle "example-filtration" "" Success,
    oracle "example-filtration" "--mutant uncapped-order" Failure,
    oracle "example-filtration" "--mutant free-orbit" Failure,
    oracle "example-filtration" "--mutant short-grid" Failure,
    oracle "example-pressure" "" Success,
    oracle "example-pressure" "--mutant free-targets" Failure,
    oracle "example-tensor-functionals" "" Success,
    oracle "example-tensor-functionals" "--mutant uniform" Failure,
    oracle "example-tensor-functionals" "--mutant vertex" Failure,
    oracle "example-adelic" "" Success,
    oracle "example-adelic" "--mutant mod-rank" Failure,
    oracle "example-adelic" "--mutant linear-gamma" Failure,
    oracle "example-abc" "" Success,
    oracle "example-abc" "--mutant multiplicities" Failure,
    oracle "example-exponential-ring" "" Success,
    oracle "example-exponential-ring" "--mutant addition" Failure,
    oracle "example-asymptotic-restriction" "" Success,
    oracle "example-asymptotic-restriction" "--mutant sample-as-proof" Failure,
    oracle "example-frobenius" "" Success,
    oracle "example-frobenius" "--mutant euler" Failure,
    oracle "example-frobenius" "--mutant conflate" Failure,
    oracle "example-beal" "" Success,
    oracle "example-beal" "--mutant gcd" Failure,
    oracle "example-spectral-height" "" Success,
    oracle "example-spectral-height" "--mutant contact" Failure,
    oracle "example-euclidean-crossing" "" Success,
    oracle "example-euclidean-crossing" "--mutant noreverse" Failure,
    oracle "example-fourier-exponent" "" Success,
    oracle "example-fourier-exponent" "--mutant butterfly" Failure,
    oracle "example-matrix-exponent" "" Success,
    oracle "example-matrix-exponent" "--mutant euclidean" Failure,
    oracle "example-tape-multiplication" "" Success,
    oracle "example-tape-multiplication" "--mutant carry" Failure,
    oracle "example-kleene-recursion" "" Success,
    oracle "example-kleene-recursion" "--mutant external" Failure,
    oracle "example-succinct-cook-levin" "" Success,
    oracle "example-succinct-cook-levin" "--mutant unsorted" Failure
  ]

trim :: String -> String
trim = reverse . dropWhile isSpace . reverse . dropWhile isSpace

builddirFlags :: [String] -> Maybe String -> [String]
builddirFlags args envBuilddir = case (flagFromArgs args, envBuilddir) of
  (Just dir, _) -> ["--builddir=" <> dir]
  (Nothing, Just dir) -> ["--builddir=" <> dir]
  (Nothing, Nothing) -> []
  where
    flagFromArgs [] = Nothing
    flagFromArgs (a : rest)
      | a == "--builddir" = case rest of
          d : _ -> Just d
          [] -> Nothing
      | Just d <- stripPrefix "--builddir=" a = Just d
      | otherwise = flagFromArgs rest

resolveBin :: [String] -> String -> IO (Either String FilePath)
resolveBin listBinFlags exe = do
  (code, out, err) <- readProcessWithExitCode "cabal" (["list-bin"] <> listBinFlags <> [exe]) ""
  path <- case lines out of
    (p : _) -> pure (trim p)
    [] -> pure ""
  if code /= ExitSuccess || null path
    then pure (Left ("cabal list-bin failed (exit " <> show code <> "): " <> trim (err <> " " <> out)))
    else do
      exists <- doesFileExist path
      if exists then pure (Right path) else pure (Left ("resolved path does not exist: " <> path))

data Outcome = Behaved | Contradicted | MissingBinary String
  deriving (Eq, Show)

runOracle :: [(String, Either String FilePath)] -> Oracle -> IO Outcome
runOracle cache o = do
  let exe = executable o
      args = arguments o
      label = unwords (exe : args)
  resolution <- case lookup exe cache of
    Just r -> pure r
    Nothing -> pure (Left "executable not in resolved set")
  case resolution of
    Left reason -> do
      putStrLn ("MISSING " <> label <> " · " <> reason)
      pure (MissingBinary reason)
    Right path -> do
      (code, out, err) <- readProcessWithExitCode path args ""
      let ok = case (expectation o, code) of
            (Success, ExitSuccess) -> True
            (Failure, ExitFailure _) -> True
            _ -> False
          codeNum = case code of
            ExitSuccess -> 0 :: Int
            ExitFailure n -> n
      putStrLn ((if ok then "PASS " else "FAIL ") <> label <> " · exit " <> show codeNum <> " · expected " <> show (expectation o))
      if ok
        then pure Behaved
        else do
          putStr (unlines ["  output: " <> line | line <- lines out])
          putStr (unlines ["  stderr: " <> line | line <- lines err])
          pure Contradicted

main :: IO ()
main = do
  cliArgs <- getArgs
  envBuilddir <- lookupEnv "CABAL_BUILDDIR"
  let listBinFlags = builddirFlags cliArgs envBuilddir
  exePaths <- mapM (\exe -> (exe,) <$> resolveBin listBinFlags exe) uniqueExeNames
  results <- mapM (runOracle exePaths) oracles
  let missingCount = length [() | MissingBinary _ <- results]
      contradictedCount = length [() | Contradicted <- results]
  if missingCount == 0 && contradictedCount == 0
    then putStrLn ("🟢 " <> show (length oracles) <> " oracle commands behaved as expected")
    else do
      putStrLn
        ( "🔴 "
            <> show missingCount
            <> " oracle commands unresolved (missing binaries, a build/builddir issue — not contradictions), "
            <> show contradictedCount
            <> " oracle commands contradicted their expectation"
        )
      exitFailure
  where
    uniqueExeNames = foldl insertUnique [] (fmap executable oracles)
    insertUnique acc x = if x `elem` acc then acc else acc <> [x]
