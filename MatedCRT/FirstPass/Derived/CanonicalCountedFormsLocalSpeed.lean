import MatedCRT.FirstPass.Derived.CanonicalCountedFormsEnvelopePolygonal
import MatedCRT.FirstPass.Derived.CanonicalCountedFormsOfCouplingClock
import MatedCRT.FirstPass.Derived.HN9OfLocalSpeedRecovery
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawFinal
import MatedCRT.FirstPass.Derived.ZeroConePolygonalConfigurationHolds

/-!
# Theorems 1.4 and 1.6 at the canonical model through the local speed recovery

The counted forms `closed_1_4_quantumConeScaling_coneDimension_…_tutteLP_chartField` and their `1_6` versions
(`CanonicalCountedFormsOfCoupling.lean`, `CanonicalCountedFormsOfCouplingClock.lean`) use `BG20ChartFieldInput` only to
obtain the premise `hN9`. The same `hN9` follows from `BG20LocalSpeedRecoveryInput`
(`hN9_of_bg20LocalSpeedRecovery`), and the forms below take that input in place of the chart field input.

`hTutteLP` is a theorem at the canonical model from the couplings (`tutteLP_canonical_of_coupling`): the proof of
Theorem 3.4, case 1, of Gwynne–Miller–Sheffield (arXiv:1705.11161), with Theorem 3.10 of arXiv:1807.07515, the cone
points of planar Brownian motion, the triple points of the Peanosphere curves, the equivalence of the laws of the area
measures of the two quantum cones on a bounded annulus, the reconstruction of the cone configuration, and the polygonal
cell configuration of the walk of the zero-cone cells (the law clause of Gwynne–Miller–Sheffield, Lemma A.4).

## Main statements

* `tutteLP_canonical_of_coupling`: the premise `hTutteLP` from `hcpl`.
* `closed_1_4_quantumConeScaling_coneDimension_markovLimit_noHN5_noHN8_tutteLP_localSpeed`,
  `closed_1_6_quantumConeScaling_coneDimension_markovLimit_noHN5_noHN8_tutteLP_localSpeed`: the counted forms for an
  arbitrary model from `h1 h2 hTutteLP h10 hLoc`.
* `closed_1_4_quantumConeScaling_coneDimension_markovLimit_canonical_of_coupling_tutteLP_localSpeed`,
  `closed_1_6_quantumConeScaling_coneDimension_markovLimit_canonical_of_coupling_tutteLP_localSpeed`: the counted forms
  at the canonical model from `hcpl hlocHigh hTutteLP hLoc`.
* `closed_1_4_quantumConeScaling_coneDimension_canonical_of_coupling_tutteLP_localSpeed`,
  `closed_1_6_quantumConeScaling_coneDimension_canonical_of_coupling_tutteLP_localSpeed`: the counted forms at the
  canonical model from `hcpl hTutteLP hLoc`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set MarkovProcess
open _root_.HarmonicBalls _root_.LQGMetric _root_.MatedCRTHarmonic _root_.MatedCRTHarmonic.MatedCRT
open scoped NNReal ENNReal BoundedContinuousFunction

open MatedCRT.GMS310Transfer

namespace MatedCRT.FirstPass.Derived

/-- **The Tutte-type estimate `hTutteLP` at the canonical model from the couplings.**
`tutteLP_canonical_of_theorem310_quenchedZeroCone` (Gwynne–Miller–Sheffield, arXiv:1705.11161, proof of Theorem 3.4,
case 1) with Theorem 3.10 of arXiv:1807.07515 (`gmsTheorem310`), the polygonal cell configuration of the walk of the
zero-cone cells from the law clause of Lemma A.4 (`zeroConeUniformRootLemmaA4Law_holds`), the cone points of planar
Brownian motion (`planarBMNoTwoSidedConePoints`, Le Gall), the triple points of the Peanosphere curves
(`correlatedBMPeanosphereTriplePointsNoContinuum_holds`), the equivalence of the laws of the area measures of the two
quantum cones on a bounded annulus (`coneAnnulusAreaLawEquivalence`) and the reconstruction of the cone configuration
(`coneConfigReconstruction_of_peanosphereTriplePoints`). The only premise is `hcpl`. -/
theorem tutteLP_canonical_of_coupling
    (ν : ℝ → Measure SLEPathCode)
    (hcpl : ∀ γ : ℝ, 0 < γ → γ < 2 →
      ∃ (P : Measure ℝ) (X X₀ hIG₀ : ℝ → Field) (B B' B₀ B₀' : ℝ≥0 → ℝ → ℝ) (U : ℝ → ℝ)
        (ηL η η₀ : ℝ → C(ℝ, ℂ)) (bm : ℝ → Path2),
        IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm ∧
        P.map (fun ω => slePathCode (ηL ω)) = ν (16 / γ ^ 2)) :
    ∀ γ : ℝ, 0 < γ → γ < 2 → ∃ 𝒮₀ : SpaceFillingSLEModel, HasNormalizedSLELaw 𝒮₀ ν ∧
      ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (S₀ : MatedCRTEnv Ω₀), S₀.IsValid 𝒮₀ γ ∧
      ∃ η₀ : Ω₀ → C(ℝ, ℂ), Measurable η₀ ∧ (∀ᵐ ω ∂S₀.P, ⇑(η₀ ω) = S₀.η ω) ∧
      ∀ R ρ : ℝ, 0 < ρ → ρ < R → ∀ κ : ℝ, 0 < κ → ∀ θ : ℝ, 0 < θ →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          S₀.P.map (fun ω => (η₀ ω, S₀.mult (1 / (n : ℝ)) ω))
            (uniformStartSelectedLPData (1 / (n : ℝ)) ρ R κ)ᶜ ≤ ENNReal.ofReal θ := by
  have hT := PeanosphereTriplePoints.correlatedBMPeanosphereTriplePointsNoContinuum_holds
  exact tutteLP_canonical_of_theorem310_quenchedZeroCone ν hcpl gmsTheorem310
    (fun γ hγ {_ _ _ _ _ _ _ _ _ _ _ _ _} D =>
      ZeroConePolygonal.zeroConePolygonalConfiguration_of_lemmaA4Law D hγ
        (zeroConeUniformRootLemmaA4Law_holds γ hγ))
    (correlatedBMNoCommonLocalMin planarBMNoTwoSidedConePoints) hT
    (fun γ _ => coneAnnulusAreaLawEquivalence γ)
    (fun γ _ => coneConfigReconstruction_of_peanosphereTriplePoints hT γ)

/-- **Theorem 1.4 from `h1 h2 hTutteLP h10 hLoc`.** The counted form
`closed_1_4_quantumConeScaling_coneDimension_markovLimit_noHN5_noHN8` with `hN4` supplied by
`gms21UniformStartInput_of_selectedLP_reference` from `h1`, `h2` and `hTutteLP`, and `hN9` by `hN9_of_bg20LocalSpeedRecovery`
from `BG20LocalSpeedRecoveryInput`. Same conclusion. -/
theorem closed_1_4_quantumConeScaling_coneDimension_markovLimit_noHN5_noHN8_tutteLP_localSpeed
    {𝒮 : SpaceFillingSLEModel} (ν : ℝ → Measure SLEPathCode)
    (h1 : HasNormalizedSLELaw 𝒮 ν) (h2 : SLEModelClosureInput 𝒮)
    (hTutteLP : ∀ γ : ℝ, 0 < γ → γ < 2 → ∃ 𝒮₀ : SpaceFillingSLEModel, HasNormalizedSLELaw 𝒮₀ ν ∧
      ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (S₀ : MatedCRTEnv Ω₀), S₀.IsValid 𝒮₀ γ ∧
      ∃ η₀ : Ω₀ → C(ℝ, ℂ), Measurable η₀ ∧ (∀ᵐ ω ∂S₀.P, ⇑(η₀ ω) = S₀.η ω) ∧
      ∀ R ρ : ℝ, 0 < ρ → ρ < R → ∀ κ : ℝ, 0 < κ → ∀ θ : ℝ, 0 < θ →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          S₀.P.map (fun ω => (η₀ ω, S₀.mult (1 / (n : ℝ)) ω))
            (uniformStartSelectedLPData (1 / (n : ℝ)) ρ R κ)ᶜ ≤ ENNReal.ofReal θ)
    (h10 : HasReferenceEnvironments 𝒮) (hLoc : BG20LocalSpeedRecoveryInput 𝒮) :
    ConvergenceOfIDLAStmt 𝒮 :=
  closed_1_4_quantumConeScaling_coneDimension_markovLimit_noHN5_noHN8 ν h1 h2
    (gms21UniformStartInput_of_selectedLP_reference h1 h2 hTutteLP) h10 (hN9_of_bg20LocalSpeedRecovery hLoc)

/-- **Theorem 1.6 from `h1 h2 hTutteLP h10 hLoc`.** The counted form
`closed_1_6_quantumConeScaling_coneDimension_markovLimit_noHN5_noHN8` with `hN4` supplied by
`gms21UniformStartInput_of_selectedLP_reference` from `h1`, `h2` and `hTutteLP`, and `hN9` by `hN9_of_bg20LocalSpeedRecovery`
from `BG20LocalSpeedRecoveryInput`. Same conclusion. -/
theorem closed_1_6_quantumConeScaling_coneDimension_markovLimit_noHN5_noHN8_tutteLP_localSpeed
    {𝒮 : SpaceFillingSLEModel} (ν : ℝ → Measure SLEPathCode)
    (h1 : HasNormalizedSLELaw 𝒮 ν) (h2 : SLEModelClosureInput 𝒮)
    (hTutteLP : ∀ γ : ℝ, 0 < γ → γ < 2 → ∃ 𝒮₀ : SpaceFillingSLEModel, HasNormalizedSLELaw 𝒮₀ ν ∧
      ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (S₀ : MatedCRTEnv Ω₀), S₀.IsValid 𝒮₀ γ ∧
      ∃ η₀ : Ω₀ → C(ℝ, ℂ), Measurable η₀ ∧ (∀ᵐ ω ∂S₀.P, ⇑(η₀ ω) = S₀.η ω) ∧
      ∀ R ρ : ℝ, 0 < ρ → ρ < R → ∀ κ : ℝ, 0 < κ → ∀ θ : ℝ, 0 < θ →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          S₀.P.map (fun ω => (η₀ ω, S₀.mult (1 / (n : ℝ)) ω))
            (uniformStartSelectedLPData (1 / (n : ℝ)) ρ R κ)ᶜ ≤ ENNReal.ofReal θ)
    (h10 : HasReferenceEnvironments 𝒮) (hLoc : BG20LocalSpeedRecoveryInput 𝒮) :
    ConvergenceOfDivSandpileStmt 𝒮 :=
  closed_1_6_quantumConeScaling_coneDimension_markovLimit_noHN5_noHN8 ν h1 h2
    (gms21UniformStartInput_of_selectedLP_reference h1 h2 hTutteLP) h10 (hN9_of_bg20LocalSpeedRecovery hLoc)

/-- **Theorem 1.4 at the canonical space-filling SLE model, from mating-of-trees couplings, `hTutteLP` and
`BG20LocalSpeedRecoveryInput`.** The counted form `closed_1_4_quantumConeScaling_coneDimension_markovLimit_noHN5_noHN8` at
`ProbeMi.canonicalSLEModel ν`, with
* `h1`, `h2` from the couplings (`hasNormalizedSLELaw_canonicalSLEModel_of_coupling`,
  `sleModelClosureInput_canonicalSLEModel_of_coupling`);
* `h10` from the couplings, `hfix` (`Sec1.wholePlane_fixedStart_uniformCauchy_of_localLimit`) and `hfixsm`
  (`Sec1.wholePlane_fixedStart_strictMono_of_oneStart`), these from the two Gaussian clock statements:
  the one-start event is `gaussianClock_oneStart` for every `γ ∈ (0, 2)`, the locally uniform limit is
  `gaussianClock_localLimit`, proved for `γ² < 2` and taken from `hlocHigh` for `√2 ≤ γ < 2`;
* `hN4` from `h1`, `h2` and `hTutteLP` (`gms21UniformStartInput_of_selectedLP_reference`);
* `hN9` from `BG20LocalSpeedRecoveryInput` (`hN9_of_bg20LocalSpeedRecovery`).
Remaining premises: `hcpl` (couplings on `ℝ` with code law `ν (16/γ²)`), `hlocHigh` (the locally uniform limit of
the dyadic Liouville clocks for `√2 ≤ γ < 2`), `hTutteLP` and `hLoc`. -/
theorem closed_1_4_quantumConeScaling_coneDimension_markovLimit_canonical_of_coupling_tutteLP_localSpeed
    (ν : ℝ → Measure SLEPathCode)
    (hcpl : ∀ γ : ℝ, 0 < γ → γ < 2 →
      ∃ (P : Measure ℝ) (X X₀ hIG₀ : ℝ → Field) (B B' B₀ B₀' : ℝ≥0 → ℝ → ℝ) (U : ℝ → ℝ)
        (ηL η η₀ : ℝ → C(ℝ, ℂ)) (bm : ℝ → Path2),
        IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm ∧
        P.map (fun ω => slePathCode (ηL ω)) = ν (16 / γ ^ 2))
    (hlocHigh : ∀ γ : ℝ, 0 < γ → 2 ≤ γ ^ 2 → γ < 2 →
        ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {hC : Ω → (ℂ → ℝ) → ℝ}
          {hcirc : Ω → ℝ → ℂ → ℝ}, LatticeProb.Gauss.IsWholePlaneGFF P hC hcirc → ∀ x : ℂ,
          ∀ᵐ q ∂(P.prod (planarBrownianMotion x)),
            ∃ F : ℝ≥0 → ℝ, Continuous F ∧ (∀ t, 0 ≤ F t) ∧ Monotone F ∧
              ∀ T : ℝ≥0, ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ t : ℝ≥0, t ≤ T →
                |(∫ s in (0 : ℝ)..(t : ℝ), HarmonicBalls.dyadicScale (n + 1) ^ (γ ^ 2 / 2) * Real.exp (γ *
                  LatticeProb.Gauss.fieldCircleAverage 0 (hcirc q.1) (HarmonicBalls.dyadicScale (n + 1))
                    (q.2 s.toNNReal))) - F t| < η)
    (hTutteLP : ∀ γ : ℝ, 0 < γ → γ < 2 → ∃ 𝒮₀ : SpaceFillingSLEModel, HasNormalizedSLELaw 𝒮₀ ν ∧
      ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (S₀ : MatedCRTEnv Ω₀), S₀.IsValid 𝒮₀ γ ∧
      ∃ η₀ : Ω₀ → C(ℝ, ℂ), Measurable η₀ ∧ (∀ᵐ ω ∂S₀.P, ⇑(η₀ ω) = S₀.η ω) ∧
      ∀ R ρ : ℝ, 0 < ρ → ρ < R → ∀ κ : ℝ, 0 < κ → ∀ θ : ℝ, 0 < θ →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          S₀.P.map (fun ω => (η₀ ω, S₀.mult (1 / (n : ℝ)) ω))
            (uniformStartSelectedLPData (1 / (n : ℝ)) ρ R κ)ᶜ ≤ ENNReal.ofReal θ)
    (hLoc : BG20LocalSpeedRecoveryInput (ProbeMi.canonicalSLEModel ν)) :
    ConvergenceOfIDLAStmt (ProbeMi.canonicalSLEModel ν) :=
  closed_1_4_quantumConeScaling_coneDimension_markovLimit_noHN5_noHN8_canonical_of_coupling_localLimit_oneStart ν hcpl
    (gaussianClock_localLimit hlocHigh) gaussianClock_oneStart
    (gms21UniformStartInput_of_selectedLP_reference (hasNormalizedSLELaw_canonicalSLEModel_of_coupling hcpl)
      (sleModelClosureInput_canonicalSLEModel_of_coupling hcpl) hTutteLP)
    (hN9_of_bg20LocalSpeedRecovery hLoc)

/-- **Theorem 1.6 at the canonical space-filling SLE model, from mating-of-trees couplings, `hTutteLP` and
`BG20LocalSpeedRecoveryInput`.** The counted form `closed_1_6_quantumConeScaling_coneDimension_markovLimit_noHN5_noHN8` at
`ProbeMi.canonicalSLEModel ν`, with
* `h1`, `h2` from the couplings (`hasNormalizedSLELaw_canonicalSLEModel_of_coupling`,
  `sleModelClosureInput_canonicalSLEModel_of_coupling`);
* `h10` from the couplings, `hfix` (`Sec1.wholePlane_fixedStart_uniformCauchy_of_localLimit`) and `hfixsm`
  (`Sec1.wholePlane_fixedStart_strictMono_of_oneStart`), these from the two Gaussian clock statements:
  the one-start event is `gaussianClock_oneStart` for every `γ ∈ (0, 2)`, the locally uniform limit is
  `gaussianClock_localLimit`, proved for `γ² < 2` and taken from `hlocHigh` for `√2 ≤ γ < 2`;
* `hN4` from `h1`, `h2` and `hTutteLP` (`gms21UniformStartInput_of_selectedLP_reference`);
* `hN9` from `BG20LocalSpeedRecoveryInput` (`hN9_of_bg20LocalSpeedRecovery`).
Remaining premises: `hcpl` (couplings on `ℝ` with code law `ν (16/γ²)`), `hlocHigh` (the locally uniform limit of
the dyadic Liouville clocks for `√2 ≤ γ < 2`), `hTutteLP` and `hLoc`. -/
theorem closed_1_6_quantumConeScaling_coneDimension_markovLimit_canonical_of_coupling_tutteLP_localSpeed
    (ν : ℝ → Measure SLEPathCode)
    (hcpl : ∀ γ : ℝ, 0 < γ → γ < 2 →
      ∃ (P : Measure ℝ) (X X₀ hIG₀ : ℝ → Field) (B B' B₀ B₀' : ℝ≥0 → ℝ → ℝ) (U : ℝ → ℝ)
        (ηL η η₀ : ℝ → C(ℝ, ℂ)) (bm : ℝ → Path2),
        IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm ∧
        P.map (fun ω => slePathCode (ηL ω)) = ν (16 / γ ^ 2))
    (hlocHigh : ∀ γ : ℝ, 0 < γ → 2 ≤ γ ^ 2 → γ < 2 →
        ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {hC : Ω → (ℂ → ℝ) → ℝ}
          {hcirc : Ω → ℝ → ℂ → ℝ}, LatticeProb.Gauss.IsWholePlaneGFF P hC hcirc → ∀ x : ℂ,
          ∀ᵐ q ∂(P.prod (planarBrownianMotion x)),
            ∃ F : ℝ≥0 → ℝ, Continuous F ∧ (∀ t, 0 ≤ F t) ∧ Monotone F ∧
              ∀ T : ℝ≥0, ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ t : ℝ≥0, t ≤ T →
                |(∫ s in (0 : ℝ)..(t : ℝ), HarmonicBalls.dyadicScale (n + 1) ^ (γ ^ 2 / 2) * Real.exp (γ *
                  LatticeProb.Gauss.fieldCircleAverage 0 (hcirc q.1) (HarmonicBalls.dyadicScale (n + 1))
                    (q.2 s.toNNReal))) - F t| < η)
    (hTutteLP : ∀ γ : ℝ, 0 < γ → γ < 2 → ∃ 𝒮₀ : SpaceFillingSLEModel, HasNormalizedSLELaw 𝒮₀ ν ∧
      ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (S₀ : MatedCRTEnv Ω₀), S₀.IsValid 𝒮₀ γ ∧
      ∃ η₀ : Ω₀ → C(ℝ, ℂ), Measurable η₀ ∧ (∀ᵐ ω ∂S₀.P, ⇑(η₀ ω) = S₀.η ω) ∧
      ∀ R ρ : ℝ, 0 < ρ → ρ < R → ∀ κ : ℝ, 0 < κ → ∀ θ : ℝ, 0 < θ →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          S₀.P.map (fun ω => (η₀ ω, S₀.mult (1 / (n : ℝ)) ω))
            (uniformStartSelectedLPData (1 / (n : ℝ)) ρ R κ)ᶜ ≤ ENNReal.ofReal θ)
    (hLoc : BG20LocalSpeedRecoveryInput (ProbeMi.canonicalSLEModel ν)) :
    ConvergenceOfDivSandpileStmt (ProbeMi.canonicalSLEModel ν) :=
  closed_1_6_quantumConeScaling_coneDimension_markovLimit_noHN5_noHN8_canonical_of_coupling_localLimit_oneStart ν hcpl
    (gaussianClock_localLimit hlocHigh) gaussianClock_oneStart
    (gms21UniformStartInput_of_selectedLP_reference (hasNormalizedSLELaw_canonicalSLEModel_of_coupling hcpl)
      (sleModelClosureInput_canonicalSLEModel_of_coupling hcpl) hTutteLP)
    (hN9_of_bg20LocalSpeedRecovery hLoc)

/-- **Theorem 1.4 at the canonical space-filling SLE model, from mating-of-trees couplings, `hTutteLP` and
`BG20LocalSpeedRecoveryInput`.** The form
`closed_1_4_quantumConeScaling_coneDimension_markovLimit_canonical_of_coupling_tutteLP_localSpeed` with its premise
`hlocHigh` (the locally uniform limit of the dyadic Liouville clocks for `√2 ≤ γ < 2`) supplied by
`HarmonicBalls.forall_ae_exists_locally_uniform_limit_clock_zero_of_two_le_sq`. Remaining premises: `hcpl`
(couplings on `ℝ` with code law `ν (16/γ²)`), `hTutteLP` and `hLoc`. -/
theorem closed_1_4_quantumConeScaling_coneDimension_canonical_of_coupling_tutteLP_localSpeed
    (ν : ℝ → Measure SLEPathCode)
    (hcpl : ∀ γ : ℝ, 0 < γ → γ < 2 →
      ∃ (P : Measure ℝ) (X X₀ hIG₀ : ℝ → Field) (B B' B₀ B₀' : ℝ≥0 → ℝ → ℝ) (U : ℝ → ℝ)
        (ηL η η₀ : ℝ → C(ℝ, ℂ)) (bm : ℝ → Path2),
        IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm ∧
        P.map (fun ω => slePathCode (ηL ω)) = ν (16 / γ ^ 2))
    (hTutteLP : ∀ γ : ℝ, 0 < γ → γ < 2 → ∃ 𝒮₀ : SpaceFillingSLEModel, HasNormalizedSLELaw 𝒮₀ ν ∧
      ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (S₀ : MatedCRTEnv Ω₀), S₀.IsValid 𝒮₀ γ ∧
      ∃ η₀ : Ω₀ → C(ℝ, ℂ), Measurable η₀ ∧ (∀ᵐ ω ∂S₀.P, ⇑(η₀ ω) = S₀.η ω) ∧
      ∀ R ρ : ℝ, 0 < ρ → ρ < R → ∀ κ : ℝ, 0 < κ → ∀ θ : ℝ, 0 < θ →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          S₀.P.map (fun ω => (η₀ ω, S₀.mult (1 / (n : ℝ)) ω))
            (uniformStartSelectedLPData (1 / (n : ℝ)) ρ R κ)ᶜ ≤ ENNReal.ofReal θ)
    (hLoc : BG20LocalSpeedRecoveryInput (ProbeMi.canonicalSLEModel ν)) :
    ConvergenceOfIDLAStmt (ProbeMi.canonicalSLEModel ν) :=
  closed_1_4_quantumConeScaling_coneDimension_markovLimit_canonical_of_coupling_tutteLP_localSpeed ν hcpl
    HarmonicBalls.forall_ae_exists_locally_uniform_limit_clock_zero_of_two_le_sq hTutteLP hLoc

/-- **Theorem 1.6 at the canonical space-filling SLE model, from mating-of-trees couplings, `hTutteLP` and
`BG20LocalSpeedRecoveryInput`.** The form
`closed_1_6_quantumConeScaling_coneDimension_markovLimit_canonical_of_coupling_tutteLP_localSpeed` with its premise
`hlocHigh` (the locally uniform limit of the dyadic Liouville clocks for `√2 ≤ γ < 2`) supplied by
`HarmonicBalls.forall_ae_exists_locally_uniform_limit_clock_zero_of_two_le_sq`. Remaining premises: `hcpl`
(couplings on `ℝ` with code law `ν (16/γ²)`), `hTutteLP` and `hLoc`. -/
theorem closed_1_6_quantumConeScaling_coneDimension_canonical_of_coupling_tutteLP_localSpeed
    (ν : ℝ → Measure SLEPathCode)
    (hcpl : ∀ γ : ℝ, 0 < γ → γ < 2 →
      ∃ (P : Measure ℝ) (X X₀ hIG₀ : ℝ → Field) (B B' B₀ B₀' : ℝ≥0 → ℝ → ℝ) (U : ℝ → ℝ)
        (ηL η η₀ : ℝ → C(ℝ, ℂ)) (bm : ℝ → Path2),
        IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm ∧
        P.map (fun ω => slePathCode (ηL ω)) = ν (16 / γ ^ 2))
    (hTutteLP : ∀ γ : ℝ, 0 < γ → γ < 2 → ∃ 𝒮₀ : SpaceFillingSLEModel, HasNormalizedSLELaw 𝒮₀ ν ∧
      ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (S₀ : MatedCRTEnv Ω₀), S₀.IsValid 𝒮₀ γ ∧
      ∃ η₀ : Ω₀ → C(ℝ, ℂ), Measurable η₀ ∧ (∀ᵐ ω ∂S₀.P, ⇑(η₀ ω) = S₀.η ω) ∧
      ∀ R ρ : ℝ, 0 < ρ → ρ < R → ∀ κ : ℝ, 0 < κ → ∀ θ : ℝ, 0 < θ →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          S₀.P.map (fun ω => (η₀ ω, S₀.mult (1 / (n : ℝ)) ω))
            (uniformStartSelectedLPData (1 / (n : ℝ)) ρ R κ)ᶜ ≤ ENNReal.ofReal θ)
    (hLoc : BG20LocalSpeedRecoveryInput (ProbeMi.canonicalSLEModel ν)) :
    ConvergenceOfDivSandpileStmt (ProbeMi.canonicalSLEModel ν) :=
  closed_1_6_quantumConeScaling_coneDimension_markovLimit_canonical_of_coupling_tutteLP_localSpeed ν hcpl
    HarmonicBalls.forall_ae_exists_locally_uniform_limit_clock_zero_of_two_le_sq hTutteLP hLoc

end MatedCRT.FirstPass.Derived
