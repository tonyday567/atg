# atg

Arithmetic tensor geometry over `NumHask.Array`, with exact library witnesses and executable examples. The library includes `ATG.CertStep`, a certified-step layer built on `circuits` (`Step`, `sharedBy`, `Knot`), so `circuits` is a library dependency; most examples use NumHask and `atg` directly.

## The one idea

ATG is an executable certificate calculus. A spectral point is a valuation `ζ` from tensors to an ordered semiring with four laws:

- multiplicative on tensor product: `ζ(A ⊗ B) = ζ(A) ζ(B)`;
- subadditive on direct sum: `ζ(A ⊕ B) ≤ ζ(A) + ζ(B)`;
- monotone under restriction: `A ↝ B` implies `ζ(A) ≥ ζ(B)`;
- normalised on unit and zero.

This direct-sum law is deliberately weak. A classical Strassen point satisfies the stronger additive law `ζ(A ⊕ B) = ζ(A) + ζ(B)` and `ζ(⟨r⟩) = r`. Restriction monotonicity, multiplicativity and unit normalisation suffice for one-sided asymptotic-rank obstructions; the additive subclass is needed for the semiring-homomorphism and full-spectrum duality statements. Matrix rank on Kronecker products and block-diagonal direct sums is a concrete classical example. Archimedean and p-adic absolute values are examples of the weaker scalar interface with supplied restriction witnesses; they do not become tensor spectral points without a separate tensor norm and restriction theorem.

The core modules follow the path from observation to certificate:

- `ATG.Cut` chooses a flattening or Boolean-lattice observation.
- `ATG.Spectral` evaluates valuations, checks named law witnesses and turns a strict value reversal into a restriction obstruction.
- `ATG.Verdict` separates a verified certificate (`Holds`), a counterexample (`Refuted`) and an unsettled finite check (`Inconclusive`).
- `ATG.Price` records the logarithmic shadow of a multiplicative value and prices placed wire networks.
- `ATG.CertStep` carries an exact log-price ledger through circuit transitions.

A `LawWitness` family is a finite set of executable tests, not a proof that a valuation obeys a universal law. Likewise, `priceSup` is the maximum over the points supplied by the caller. It is not a computation over the whole spectrum and does not by itself establish Strassen's full-spectrum formulas `Q̃(a) = min ζ(a)` and `R̃(a) = max ζ(a)`. An empty supplied family has no finite supremum.

`Price` stores log-base-two units: `Price b` represents a multiplicative value whose logarithm is `b`, rather than storing that value itself. Tensor composition adds bits and its unit is `Price 0`; joining alternatives takes the larger exponent. In `ATG.CertStep`, `invariantAt` tests equality under an invertible local basis change at a fixed cut, whereas `observeDelta` returns the before/after observation pair without imposing equality. A non-invertible restriction may lower the value; its expected monotonicity is `ζ(out) ≤ ζ(in)`, not invariance. Moving a value between cuts is also an observation change, not automatically a refutation.

## Examples

- `example-tensor-geometry` evaluates finite shared-index tensors, planar costs, local restrictions and exact cut ranks, including the little Coppersmith–Winograd comparison from *Arithmetic tensor geometry*.
- `example-interpolation` evaluates and multiplies exact sparse polynomials, recovers product coefficients from samples at 0, 1 and -1, and uses the same Lagrange maps to reconstruct the binary addition tensor.
- `example-planar-geometry` evaluates overflow-safe spectral smooth maxima, entropy-optimal weights, transport and copying bounds, detour gains and the optimal normalized heavy-wire triangle placements.
- `example-two-error` validates exact dyadic and divisible decompositions, constructs Chapter 8's rank-one identity impostor, and checks the modulo-two and numerical cut-rank bounds.
- `example-arithmetic-transfer` covers Chapters 9–11: finite planar capacity, modular thresholds and grids, exact signed-permutation averages, quadratic traces, transfer decompositions and uniform-certificate budgets.
- `example-slice-rank` evaluates Chapter 12's finite arithmetic slice-rank bound, exact conjugate transfer and encoded diagonal counterexample, including the book's `d = 2^40` finite estimate.
- `example-applications` covers Chapters 14–15's explicit inspection, repeated-block, parity and hidden-position tensors, exact local restrictions, shared-label gains, abc margins and toy parameter contradictions.
- `example-value` covers Chapter 16's sparse value tensors, exact rational and prime-field label ranks, masked-digit gains, normalized excess and degree-pressure bounds.
- `example-filtration` covers Chapter 17's vanishing-order means and truncations, fixed-line bounds, exact line and hyperbola orbit factors, and bidegree evaluation-grid ranks.
- `example-pressure` illustrates pressure over cuts (BSD Definition 8.40) on a finite cut lattice: target penalties suppressing a cut, the convex piecewise-linear curve with optimiser ranks 0..3, zero-target truncation, rank-one tensor shift and a non-additive supermodular neutral degree.
- `example-tensor-functionals` evaluates quantum functionals on exact published moment polytopes and fixed-support Strassen approximations for W, GHZ and Coppersmith–Winograd tensors against frozen SciPy oracles.
- `example-adelic` checks rational product-formula values, primitive tensor heights, Smith-factor comparison, local advantages and placewise-choice budgets against independent Python `Decimal` expectations, including both finite and infinite `diag(1,p^m)` measurements.
- `example-abc` checks coprime sums, exact radicals and logarithmic qualities against independent Python `Decimal` expectations, and retains the effective theorem's six-level threshold symbolically.
- `example-exponential-ring` checks canonical free exponential-ring laws, keeps Terza's two quotient relations nonzero freely, and verifies both under their complex interpretation.
- `example-asymptotic-restriction` screens quantum-function inequalities in both directions, certifying the GHZ/W obstruction and T10/T11 incomparability while reporting an unobstructed finite sample as inconclusive.
- `example-frobenius` checks exact Euler truncations, genus-one purity certificates and Newton–Hodge comparisons with three-way verdicts (`ATG.Laurent`, `ATG.Weil`, `ATG.NewtonHodge`).
- `example-beal` reproduces the bounded perfect-power search in Lemma 2.1 of *Beal's conjecture and primes of order three*. The default uses an independently checked small bound; `--full` runs the published bound below 2^57.
- `example-spectral-height` evaluates the same paper's two frequency profiles, exact scalar contacts, archimedean kernels and logarithmic height-offset identities through `ATG.Measurement`.
- `example-euclidean-crossing` checks direct-sum cut ranks and an exact integer crossing identity from *Euclidean geometry in the asymptotic spectrum of tensors*, with separate asymptotic price calculations.
- `example-fourier-exponent` compares an exact radix-two Walsh circuit with direct matrix evaluation and computes rectangle character-table prices.
- `example-matrix-exponent` constructs the two-by-two matrix multiplication tensor and evaluates the tripod ratio nine-fourths.
- `example-tape-multiplication` multiplies through local tape transitions and exercises exact address interchange, with transition and visited-cell counts.
- `example-kleene-recursion` fixes a self-reading controller and checks its exact `Z(u) = I + F(u)` tensor identity.
- `example-succinct-cook-levin` compares direct NRAM accepting paths with verified execution traces, using bitonic address-time sorting for memory consistency.

The `input/` fixtures and `oracle/` generators provide independent expectations for the abc, adelic and tensor-functional examples. Each example retains its named failing mutants.

## Verification

```bash
cabal build all
cabal run atg-axioma -- all
cabal run atg-examples-axioma
fare gate . --docspec
```

The library runner checks the exact `ATG` witnesses. The examples runner resolves all 24 executables with `cabal list-bin` (honouring `--builddir` or `CABAL_BUILDDIR`), runs 60 passing and intentionally failing commands, and exits non-zero if any result contradicts its expectation or if binaries cannot be resolved — reported separately as `MISSING` rather than as oracle contradictions.
