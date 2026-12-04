# Internal DLA on mated-CRT maps

[![CI](https://github.com/nitromannitol/IDLA-Mated-CRT/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/nitromannitol/IDLA-Mated-CRT/actions/workflows/build.yml)
[![Comparator audit](https://github.com/nitromannitol/IDLA-Mated-CRT/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/IDLA-Mated-CRT/actions/workflows/comparator.yml)

A Lean 4 formalization of the paper

> Ahmed Bou-Rabee and Ewain Gwynne,
> [*Internal DLA on mated-CRT maps*](https://arxiv.org/abs/2211.04891),
> arXiv:2211.04891.

In internal DLA, each particle walks until it first leaves the occupied set and settles there.
On mated-CRT maps, the paper proves that the cluster converges to a Liouville quantum gravity harmonic ball. It proves the same limit for the divisible sandpile.
Lean proves both convergence theorems assuming [three results about the mating-of-trees coupling and space-filling SLE](#what-is-assumed).
Every numbered result of the paper is stated in Lean.

## The paper

Fix `γ ∈ (0, 2)`. Let `(L_t, R_t)_{t ∈ ℝ}` be a two-sided planar Brownian motion from the origin
with correlation `−cos(πγ²/4)`. For `ε > 0`, the *mated-CRT map* `𝒢^ε` has vertex set `εℤ`. Two
vertices `a < b` are joined by an edge if, for `X = L` or `X = R`,

```text
(inf over [a−ε, a] of X) ∨ (inf over [b−ε, b] of X)  ≤  inf over [a, b−ε] of X.
```

This graph has a planar embedding by *space-filling SLE*. Take a `γ`-quantum cone, a random
distribution `h` that is a variant of the Gaussian free field. Its *LQG measure* is
`μ_h(dz) = e^{γh(z)} dz`. Let `η` be an independent whole-plane space-filling SLE with
`κ = 16/γ²`, parametrized so that `μ_h(η([a, b])) = b − a`. The vertex `a` becomes the cell
`η([a−ε, a])`, and two cells are adjacent if they meet in a non-trivial arc.

A *harmonic ball* for `μ_h` is a domain `Λ` with `∫_Λ f dμ_h = μ_h(Λ) f(0)` for every `f`
harmonic near the closure of `Λ`. A companion paper (Bou-Rabee and Gwynne, arXiv:2208.11795)
constructs a unique growing family `{Λ_t}` of harmonic balls with `μ_h(Λ_t) = t`.

Two growth processes run on `𝒢^ε`, started at the origin:

- *Internal DLA.* Random walkers leave the origin one at a time. Each walks until it reaches an
  unoccupied vertex and occupies it. `A_ε(m)` is the set occupied after `m` walkers.
- *Divisible sandpile.* Mass `m` sits at the origin. A vertex with mass above one topples its
  excess equally to its neighbours. `D_ε(m)` is the set of vertices that carry mass at the end.

Write `Ā` for the union of the cells of a vertex set `A`, and `B⁺_δ(Λ)`, `B⁻_δ(Λ)` for the outer
and inner `δ`-neighbourhoods of `Λ`.

- **Theorem 1.4.** For each `δ, t > 0`, with probability tending to `1` as `ε → 0`,
  `B⁻_δ(Λ_t) ⊆ Ā_ε(⌊t/ε⌋) ⊆ B⁺_δ(Λ_t)`.
- **Theorem 1.6.** The same holds with the divisible sandpile `D̄_ε(t/ε)` in place of internal DLA.

The proof treats the deterministic divisible sandpile first, through a discrete obstacle problem,
and transfers the result to internal DLA. It uses the convergence of random walk on the mated-CRT
map to Liouville Brownian motion.

## The main theorems in Lean

Both theorems are proved in
[`MatedCRT/FirstPass/Derived/CanonicalCountedFormsCouplingJordan.lean`](MatedCRT/FirstPass/Derived/CanonicalCountedFormsCouplingJordan.lean).

| Paper | Lean declaration |
| --- | --- |
| Theorem 1.4 | `MatedCRT.FirstPass.Derived.closed_1_4_quantumConeScaling_coneDimension_canonical_of_coupling_jordan_pastFuture` |
| Theorem 1.6 | `MatedCRT.FirstPass.Derived.closed_1_6_quantumConeScaling_coneDimension_canonical_of_coupling_jordan_pastFuture` |

The names keep `jordan` from an earlier form of the second hypothesis; the hypothesis is now the interior interval
input `hI` (see [What is assumed](#what-is-assumed)).
`closed_1_4_and_1_6_canonical_of_couplingBundle` (`MatedCRT/FirstPass/Derived/CanonicalOfCouplingBundle.lean`) is a
legacy conditional form outside these two theorems: it still assumes the Jordan frontier of the windows of one coupling
per `γ`, and neither main theorem uses it.

Each has the shape

```lean
theorem closed_1_4_..._pastFuture (ν : ℝ → Measure SLEPathCode)
    (hcpl : ...) (hI : WindowInteriorIntervalInput (ProbeMi.canonicalSLEModel ν))
    (hDMS : DMSIntrinsicPastFutureIndependenceLaw ν) :
    ConvergenceOfIDLAStmt (ProbeMi.canonicalSLEModel ν)
```

and likewise with `ConvergenceOfDivSandpileStmt`. The three hypotheses are the inputs listed in
[What is assumed](#what-is-assumed).

How to read the statements:

- `ConvergenceOfIDLAStmt` and `ConvergenceOfDivSandpileStmt` are in
  [`MatedCRT/Draft/Section1.lean`](MatedCRT/Draft/Section1.lean). They take a model `𝒮` of
  space-filling SLE. They quantify over `0 < γ < 2` and over every environment valid for `𝒮` and
  `γ`. An environment is a probability space with the quantum cone field, its LQG measure, the
  space-filling curve parametrized by LQG area, its boundary-length Brownian pair and the LQG clock
  of planar Brownian motion. It is valid when these have the laws of the paper and form a
  mating-of-trees coupling.
- `ProbeMi.canonicalSLEModel ν` is the model in which the curve is read modulo increasing
  reparametrization and has the law `ν(κ)`. The first input pins `ν(16/γ²)` to the law of the
  space-filling SLE of the mating-of-trees theory.
- The harmonic balls are any random family `Λ` that almost surely has the properties of
  Theorem 2.3. By uniqueness it is almost surely the family above.
- For internal DLA the probability is annealed: the outer measure of the joint law of the
  environment and the walkers.

## All numbered results

The table lists the numbered results of Sections 1 to 8 and Appendix A. Each row names one Lean
declaration that proves the result. Names are in the namespace `MatedCRT` unless stated. The
declarations ending in `_canonical` are in
[`MatedCRT/Assembly/CanonicalResults.lean`](MatedCRT/Assembly/CanonicalResults.lean) and
[`MatedCRT/Assembly/CanonicalWrappers.lean`](MatedCRT/Assembly/CanonicalWrappers.lean).

The Hypotheses column says what a declaration takes besides the model and the law family `ν`:

- `–`: nothing.
- `H`: a hypothesis `H : CanonicalHypotheses ν`, described at the end of
  [What is assumed](#what-is-assumed). The three inputs of Theorems 1.4 and 1.6 give it.
- `R`: the structure `ReferenceInputs 𝒮 ν`. At the canonical model, `referenceInputs_canonical`
  supplies it from `H`.
- `2.7`, `2.8`, `2.14`: that lemma. Lemmas 2.7 and 2.8 are proved in this repository.
- `†`: the scale invariance of the quantum cone, proved by
  `FirstPass.Derived.quantumConeScalingInput_derived`.
- `‡`: the validity of the rescaled environment (`ConeEnvironmentScalingStep`). It holds for every
  model with the closure inputs of space-filling SLE, through
  `coneEnvironmentScalingUnderSLE_of_scaling`.

Where the paper was corrected, the declaration proves the corrected form.

| Paper | Lean declaration | Hyp. | Content |
| --- | --- | --- | --- |
| Theorem 1.4 | `FirstPass.Derived.closed_1_4_…_pastFuture` | three inputs | IDLA converges to the harmonic ball. |
| Theorem 1.6 | `FirstPass.Derived.closed_1_6_…_pastFuture` | three inputs | The divisible sandpile converges to the harmonic ball. |
| Fact 2.2 | `lqgMeasurePropertiesStmt_of_scaling` | † | Properties of `μ_h`, among them that it is a non-atomic Radon measure and is local. |
| Theorem 2.3 | `coneHarmonicBallsStmt_holds` | – | The a.s. unique growing family of harmonic balls of the cone. |
| Lemma 2.4 | `coneHarmonicBallsUpToFixedTimeStmt_holds` | – | The balls up to the time `T` at which they leave `B_{1/2}`. |
| Lemma 2.5 | `coneScaleInvarianceUpToFixedTimeStmt_holds` | – | Scale invariance of the balls up to time `T`. |
| Lemma 2.6 | `coneScaleInvarianceStmt_holds` | – | Scale invariance of the family `{Λ_t}`. |
| Lemma 2.7 | `FirstPass.Derived.volumeGrowthStmt_holds` | – | Volume growth: `δ^{β⁻} ≤ μ_h(B_δ(z)) ≤ δ^{β⁺}`. |
| Lemma 2.8 | `FirstPass.Derived.cellSizeEstimateStmt_holds` | – | Diameters of the cells meeting `B_ρ`. |
| Lemma 2.9 | `countingMeasureConvergenceStmt_of_cellSize` | 2.8 | The counting measure of cells converges to `μ_h`. |
| Lemma 2.10 | `FirstPass.Derived.degreeMeasureConvergenceStmt_of_envScaling_derived` | ‡ | The degree-weighted measure converges to `6 μ_h`. |
| Theorem 2.11 | `ReferenceInputs.randomWalkToLBM` | R | The walk converges to Liouville Brownian motion. |
| Lemma 2.13 | `closed_2_13_cellRewire` | – | Maximum principle for finite nonempty sets. |
| Lemma 2.14 | `ReferenceInputs.greenKernelUpperBound` | R | Logarithmic upper bound for the Green kernel. |
| Lemma 2.15 | `greenFunctionCrudeBoundStmt_holds` | – | Crude bound `ε^{−ζ}` for the Green function. |
| Lemma 2.16 | `ReferenceInputs.greenKernelLowerBound` | R | Lower bound for the Green kernel. |
| Lemma 2.17 | `boundedExitTimeRV_of_steps` | 2.7 | Bound on the logarithmic potential of subdomains of `B_ρ`. |
| Lemma 2.18 | `FirstPass.Derived.exitTimeUpperBoundStmt_of_greenKernelUpper` | 2.14 | Upper bound for exit times. |
| Lemma 2.19 | `expectedExitTimeExplicitBound_canonical` | H | Explicit bound for the expected exit time. |
| Lemma 3.1 | `discretePotentialTightnessPointwise_canonical` | H | Tightness of discrete potentials (corrected, samplewise). |
| Lemma 3.2 | `ReferenceInputs.discreteHolderContinuityCorrected` | R | Hölder continuity of discrete harmonic functions (corrected). |
| Lemma 3.3 | `uniformConvergenceGreenKernel_canonical` | H | Uniform convergence of the Green kernel. |
| Lemma 3.4 | `integralConvergenceGreenFunction_canonical` | H | Convergence of integrals of the Green function. |
| Lemma 3.5 | `discreteDirichletProblemCorrected_canonical` | H | The discrete Dirichlet problem converges (corrected). |
| Lemma 3.6 | `correctedHarmonicConvergence_canonical` | H | Discrete harmonic functions converge (corrected). |
| Lemma 3.7 | `convergenceNormalizedExitTime_canonical` | H | The normalized expected exit time converges. |
| Theorem 4.1 | `convergenceDivisible_canonical` | H | The rescaled sandpile odometers converge. |
| Proposition 4.2 | `divSandpileLowerBound_canonical` | H | `B⁻_δ(Λ_t) ⊆ D̄_ε(t/ε)`. |
| Lemma 4.3 | `closed_4_3` | – | Basic properties of the discrete least supersolution. |
| Lemma 4.4 | `closed_4_4` | – | Bound on the discrete Laplacian (corrected). |
| Lemma 4.5 | `closed_4_5` | – | Conservation of mass (corrected). |
| Lemma 4.6 | `subsequentialConvergencePrepared_canonical` | H | Subsequential convergence of the odometers (prepared form). |
| Lemma 4.7 | `equibounded_canonical` | H | The odometers are equibounded. |
| Lemma 4.8 | `subsequentialPropertiesCorrected_canonical` | H | Properties of subsequential limits (corrected). |
| Proposition 5.1 | `idlaLowerBound_canonical` | H | `B⁻_δ(Λ_t) ⊆ Ā_ε(⌊t/ε⌋)`. |
| Lemma 5.2 | `generalIDLALowerBound_canonical` | H | General IDLA lower bound (after Lawler–Bramson–Griffeath). |
| Lemma 5.3 | `meanValueInequality_canonical` | H | Mean value inequality for the discrete cluster. |
| Lemma 5.4 | `lLowerBound_canonical` | H | Lower bound for sums of Green function ratios over the discrete cluster. |
| Proposition 6.1 | `idlaUpperBound_canonical` | H | `Ā_ε(⌊t/ε⌋) ⊆ B⁺_δ(Λ_t)`. |
| Lemma 6.3 | `AbelianIDLA.abelianIDLA` | – | The abelian property of IDLA. |
| Lemma 6.4 | `goodAnnulusPrevalence_holds` | – | Good annuli are prevalent. |
| Lemma 6.5 | `annulusHit_holds` | – | Probability bound for the annulus event `E_r(z; C)`. |
| Lemma 6.6 | `annulusIterate` | – | Iteration over annuli (Gwynne–Miller). |
| Lemma 6.7 | `faithfulConstantOrderLowerBound_canonical` | H | Constant-order lower bound (form with a logarithmic loss). |
| Lemma 6.8 | `faithfulConstantOrderLowerBoundDiv_canonical` | H | The same for the divisible sandpile. |
| Lemma 6.9 | `faithfulChanceOfBeingAbsorbed_canonical` | H | Chance of being absorbed (form with a logarithmic loss). |
| Lemma 6.10 | `iterativeBound_canonical` | H | Iterative bound. |
| Proposition 7.1 | `divSandpileUpperBound_canonical` | H | `D̄_ε(t/ε) ⊆ B⁺_δ(Λ_t)`. |
| Lemma 7.2 | `massBoundOdometerAboveScale_canonical` | H | Mass bound for the odometer above the cell scale (corrected). |
| Lemma 7.3 | `closed_7_3` | – | Odometer bound in terms of exit probability. |
| Lemma 7.4 | `crudeUpperBound_canonical` | – | Crude upper bound for the odometer (Levine–Peres). |
| Proposition 8.1 | `idlaConstrainedConvergence_canonical` | H | Constrained convergence of IDLA and the sandpile. |
| Lemma A.1 | `discreteDivergenceTheorem` | – | Discrete divergence theorem. |
| Lemma A.2 | `discreteBasicPropertiesGeneral` | – | Basic properties, general graphs. |
| Lemma A.3 | `discreteLaplacianBoundGeneral` | – | Laplacian bound, general graphs. |
| Lemma A.4 | `discreteConservationOfMassGeneral` | – | Conservation of mass, general graphs. |

## What is assumed

Theorems 1.4 and 1.6 take three hypotheses. Each is a result of the mating-of-trees theory. None
is proved here. They enter as hypotheses of the theorems, not as axioms.

- **A mating-of-trees coupling.** For every `γ ∈ (0, 2)` there is a probability space. It carries a
  `γ`-quantum cone and an independent whole-plane space-filling SLE with `κ = 16/γ²`, parametrized
  by quantum area. The boundary-length pair of the cone and the curve is a correlated two-sided
  Brownian motion. The law of the curve, parametrized by Lebesgue area, is `ν(16/γ²)`.
  Source: Duplantier–Miller–Sheffield, *Liouville quantum gravity as a mating of trees*,
  arXiv:1409.7055, Theorem 1.9; the curve is that of Miller–Sheffield, *Imaginary geometry IV*,
  Theorem 1.16. Lean: the record `IsMatingOfTreesCoupling` of Lattice-Probability, hypothesis `hcpl`.
- **Interior interval input of the windows.** On each of the two half-lines, almost surely the
  window `(∓3, ∓2, ∓1)` of the space-filling curve has an open conformal chart marked at two
  interior visits. The mesh code of that window is a measurable function of the curve-decorated
  quantum surface of that half-line.
  Source: Duplantier–Miller–Sheffield, arXiv:1409.7055, Theorem 1.9 and (1.9), pp. 26–27, for the
  cuts of the quantum cone and of the wedges along the curve at a fixed time, with Miller–Sheffield,
  *Imaginary geometry IV*, arXiv:1302.4738, Theorem 1.11, for the flow lines with both forces `−γ²/2`;
  the chart is the Riemann map of the interior component of the window containing `η(∓2)`, sending
  `0` to `η(∓2)`, whose inverse sends the first rational interior visit other than `η(∓2)` to the
  positive real axis.
  Lean: `WindowInteriorIntervalInput`
  ([`MatedCRT/FirstPass/Derived/WindowInteriorIntervalInput.lean`](MatedCRT/FirstPass/Derived/WindowInteriorIntervalInput.lean)),
  hypothesis `hI`.
- **Stationarity and past–future independence.** In every coupling as above, the quantum cone
  decorated by the curve has the same law after recentring at any time `t`. The parts traced
  before time `0` and after time `0`, taken as curve-decorated wedges, are independent.
  Source: Duplantier–Miller–Sheffield, Theorem 1.9, pp. 26–27, with (1.9) for the stationarity;
  the wedges are the intrinsic curve-decorated surfaces of Gwynne–Miller, arXiv:1701.05174,
  Definition 2.1, (2.6) and Section 2.3.3. Lean: `DMSIntrinsicPastFutureIndependenceLaw ν`
  ([`MatedCRT/External/DMSIntrinsicPastFutureIndependenceLaw.lean`](MatedCRT/External/DMSIntrinsicPastFutureIndependenceLaw.lean)),
  hypothesis `hDMS`.

The results in the table marked `H` take `CanonicalHypotheses ν`
(`MatedCRT/Assembly/Canonical.lean`). It has three fields. The first is the coupling. The second is
the comparison, in Lévy–Prokhorov distance, of the stopped walk and the stopped space-filling SLE,
from the proof of Theorem 3.4, case 1, of Gwynne–Miller–Sheffield, arXiv:1705.11161. The third is
the local speed recovery of Berestycki–Gwynne, arXiv:2003.10320, Lemma 7.18 in the form of Lemmas 7.20–7.22:
two independent observations of the joint limit that each determine the time-change constant
(`BG20LocalSpeedRecoveryInput`).

Theorems 1.4 and 1.6 in the table do not take the last two fields. The declarations
`convergenceOfIDLA_canonical` and `convergenceOfDivSandpile_canonical` state the two theorems at the
canonical model. Their hypothesis is `CanonicalHypotheses ν`.

The three inputs `hcpl`, `hI` and `hDMS` above also build `CanonicalHypotheses ν`. This is the theorem
`FirstPass.Derived.canonicalHypotheses_of_coupling_jordan_pastFuture`. Its second field comes from
`FirstPass.Derived.tutteLP_canonical_of_coupling` and its third, the local speed recovery, from
`FirstPass.Derived.bg20LocalSpeedRecoveryInput_canonical_of_interval`. So every numbered result in
the table holds from the same three inputs as Theorems 1.4 and 1.6.

## Corrections

The Lean statements follow a corrected version of the paper,
[`paper/idla_mated_crt-corrected.tex`](paper/idla_mated_crt-corrected.tex). The arXiv source is
[`paper/idla_mated_crt.tex`](paper/idla_mated_crt.tex). The corrected version has 35 corrections,
C1 to C35. Most are marked in the source by a comment `% CORRECTION [Cn]`.
[`docs/campaign/CORRECTIONS.md`](docs/campaign/CORRECTIONS.md) lists each with the printed text,
the corrected text and the reason. Examples:

- C1: the limit constant is `λ₀ = 2/m₀`, not `m₀`.
- C2: the maximum principle (Lemma 2.13) holds for nonempty finite sets, not for connected sets.
- C6: the quoted Lemma 3.2 (Theorem 3.9 of Gwynne–Miller–Sheffield) is stated with an interior floor
  and a boundary exponent that depends on the Hölder exponent.

## Scope

- **Other forms of Theorems 1.4 and 1.6.** For an arbitrary model, the two theorems are also
  proved in [`MatedCRT/Assembly/Main.lean`](MatedCRT/Assembly/Main.lean), as
  `convergenceOfIDLA_conditional` and `convergenceOfDivSandpile_conditional`. They take the 39 fields
  of `MainHypotheses 𝒮` as hypotheses, which is more than the main theorems above.
- **Probabilities.** "With probability tending to one" for an event of the environment alone uses
  the outer measure of its complement; lower bounds use the inner measure. See
  [`MatedCRT/Draft/Section1.lean`](MatedCRT/Draft/Section1.lean).
- **Not formalized.** The remarks, the open problems and the figures of the paper.

## Checking the proofs

- **No `sorry`.** No file under `MatedCRT/` contains the word. The comparator challenge file
  [`MatedCRTAudit/MainTheorems/Challenge.lean`](MatedCRTAudit/MainTheorems/Challenge.lean) has two
  intentional `sorry`s at the statements.
- **Standard axioms only.** Six modules under [`MatedCRT/Audit/`](MatedCRT/Audit/)
  print the axioms of the main theorems, of the numbered results and of their ingredients:
  294 reports in all. `CanonicalAxioms.lean` covers the two main theorems. CI fails on any report other than `propext`,
  `Classical.choice` and `Quot.sound`, and on a wrong number of reports.
- **Independent check.** The comparator pair
  [`MatedCRTAudit/MainTheorems/`](MatedCRTAudit/MainTheorems/) restates Theorems 1.4 and 1.6 at the
  canonical model. Its hypotheses are the three fields of `CanonicalHypotheses`: `hcpl`, `hTutteLP` and
  `hLoc`, the local speed recovery of Berestycki–Gwynne, arXiv:2003.10320, Lemma 7.18 in the form of
  Lemmas 7.20–7.22 (two independent observations of the joint limit that each determine the time-change
  constant). They are not the three inputs above; the three inputs give these fields, as described in
  [What is assumed](#what-is-assumed).
  The challenge imports the statement and definition modules, so it is not a
  mathlib-only restatement. [leanprover/comparator](https://github.com/leanprover/comparator)
  checks that the statements of challenge and solution agree and that only the three standard
  axioms are used. It also replays the proofs with the Lean kernel and the independent kernel
  nanoda.
- **Continuous integration.** The **CI** workflow ([`build.yml`](.github/workflows/build.yml))
  builds the library in up to five consecutive jobs
  ([`build-stage.yml`](.github/workflows/build-stage.yml)). It fails on any error or incomplete
  proof, and it runs the axiom audit. It runs on pushes to `main` that change more than
  documentation, `paper/`, `docs/` or `archive/`, and on manual dispatch. The **Comparator audit**
  workflow ([`comparator.yml`](.github/workflows/comparator.yml)) runs the comparator after each
  successful CI run on `main`.

## Building

1. Install [elan](https://github.com/leanprover/elan). The toolchain `leanprover/lean4:v4.35.0-rc2`
   is pinned in [`lean-toolchain`](lean-toolchain).
2. Clone [Harmonic-Balls-LQG](https://github.com/nitromannitol/Harmonic-Balls-LQG) next to this
   repository, in `../Harmonic-Balls-LQG`. [`lakefile.lean`](lakefile.lean) requires it from that
   path. CI builds against the head of its `main` branch.
3. Run `lake exe cache get` for the prebuilt Mathlib, then `lake build`.

Lake fetches the other dependencies, which are pinned in [`lakefile.lean`](lakefile.lean) and
[`lake-manifest.json`](lake-manifest.json): Mathlib at `065356127b1dc0016f66b7283ce0ce2c4055aa55`
and [Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) at
`4813e841be22ce80bb1ad2d24ba606a63eb98b8a`. To print the axioms of the main theorems, run
`lake env lean MatedCRT/Audit/CanonicalAxioms.lean`. To build the comparator pair, run
`lake build MatedCRTAudit`.

## Repository layout

```text
MatedCRT.lean              root module
MatedCRT/Defs/             the setting, the map, the quantum cone, random walks, sandpiles
MatedCRT/Draft/            the statements of the numbered results and corrected forms of several of them
                           (more corrected forms are in Steps/)
MatedCRT/Steps/, Proofs/   reductions of each result to its ingredients, and their proofs, by section
MatedCRT/External/         results quoted from the literature, among them the third input
MatedCRT/Proposed/         quoted statements, one module per reference
MatedCRT/FirstPass/        Closure/ and Derived/: proofs of the results and of the main theorems
MatedCRT/Assembly/         the results at the canonical model, CanonicalHypotheses, MainHypotheses
MatedCRT/Audit/            the axiom reports, and Lean records relating Draft statements to their corrected
                           forms, including refutations of Draft forms
MatedCRTAudit/             the comparator pair, outside the default build
paper/, docs/              the corrected paper and arXiv source; notes on the corrections and proofs
archive/                   files that are not built
```

## How this was built

The Lean code was written with AI assistance, under the direction of Ahmed Bou-Rabee. Every proof
is checked by the Lean kernel.

## Authors and citation

The Lean formalization is by Ahmed Bou-Rabee. The mathematics is due to the authors of the paper, A. Bou-Rabee and E. Gwynne.

Cite the paper: A. Bou-Rabee and E. Gwynne, *Internal DLA on mated-CRT maps*, arXiv:2211.04891.

## License

Copyright 2026 Ahmed Bou-Rabee. Licensed under the Apache License, Version 2.0; see [LICENSE](LICENSE).

## Acknowledgements

The mated-CRT map, its random walk, Green function and harmonic-extension definitions, and several cited results are taken from
Leonardo Bonanno's [`lean-formalizations`](https://github.com/leobon12/lean-formalizations) (formalization of Gwynne–Miller–Sheffield,
*Harmonic functions on mated-CRT maps*, and related papers), through the copies in the `lean-v4.35` line of
[Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) (the folders listed in its [NOTICE](https://github.com/nitromannitol/Lattice-Probability/blob/4813e841be22ce80bb1ad2d24ba606a63eb98b8a/NOTICE)), which name their source modules.
The harmonic-balls definitions come from [Harmonic-Balls-LQG](https://github.com/nitromannitol/Harmonic-Balls-LQG).
Files adapted from Leonardo Bonanno's `lean-formalizations` name their source in a header. Among them are four files
of the proof of the envelope bounds of Sheffield and Wang: `MatedCRT/FirstPass/Derived/SheffieldWangConstants.lean`,
`SheffieldWangConstantsPos.lean`, `SheffieldWangDoob.lean` and `SheffieldWangPathLaw.lean`.
