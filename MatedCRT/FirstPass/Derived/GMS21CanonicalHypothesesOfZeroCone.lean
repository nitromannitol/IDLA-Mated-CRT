import MatedCRT.FirstPass.Derived.GMS21CanonicalTutteLP
import MatedCRT.Assembly.Canonical

/-!
# `CanonicalHypotheses` from the couplings, the zero cone and the local speed recovery

`canonicalHypotheses_of_zeroConeAnnulusLPForm_localConfig` gives `CanonicalHypotheses ν`
(`MatedCRT/Assembly/Canonical.lean`) from the couplings, the form on annuli of Lemma 3.5 for the zero cone, Lemma 3.3 and
the local speed recovery `BG20LocalSpeedRecoveryInput`; its premise `tutteLP` is
`tutteLP_canonical_of_zeroConeAnnulusLPForm_localConfig` (`MatedCRT/FirstPass/Derived/GMS21CanonicalTutteLP.lean`).

## Main statements

* `canonicalHypotheses_of_zeroConeAnnulusLPForm_localConfig`, `convergenceOfIDLA_canonical_of_zeroCone`,
  `convergenceOfDivSandpile_canonical_of_zeroCone`: `CanonicalHypotheses ν` and Theorems 1.4 and 1.6 at the canonical
  model from the couplings, the forms of Lemmas 3.5 and 3.3 and the local speed recovery `BG20LocalSpeedRecoveryInput`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric HarmonicBalls MarkovProcess
open scoped ENNReal NNReal

namespace MatedCRT

open ReflectedGMS.GMS MatedCRTHarmonic MatedCRTHarmonic.MatedCRT MatedCRTHarmonic.GMS4b

/-- **`CanonicalHypotheses ν` from the couplings, the zero cone and the local speed recovery.** The premise `tutteLP` is
`tutteLP_canonical_of_zeroConeAnnulusLPForm_localConfig`. -/
theorem canonicalHypotheses_of_zeroConeAnnulusLPForm_localConfig (ν : ℝ → Measure SLEPathCode)
    (hcpl : ∀ γ : ℝ, 0 < γ → γ < 2 →
      ∃ (P : Measure ℝ) (X X₀ hIG₀ : ℝ → Field) (B B' B₀ B₀' : ℝ≥0 → ℝ → ℝ) (U : ℝ → ℝ)
        (ηL η η₀ : ℝ → C(ℝ, ℂ)) (bm : ℝ → Path2),
        IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm ∧
        P.map (fun ω => slePathCode (ηL ω)) = ν (16 / γ ^ 2))
    (hZ : ∀ (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) {P : Measure ℝ} {X X₀ hIG₀ : ℝ → Field}
      {B B' B₀ B₀' : ℝ≥0 → ℝ → ℝ} {U : ℝ → ℝ} {ηL η η₀ : ℝ → C(ℝ, ℂ)} {bm : ℝ → Path2}
      (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm), ZeroConeAnnulusLPForm D hγ)
    (h33 : ∀ (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) {P : Measure ℝ} {X X₀ hIG₀ : ℝ → Field}
      {B B' B₀ B₀' : ℝ≥0 → ℝ → ℝ} {U : ℝ → ℝ} {ηL η η₀ : ℝ → C(ℝ, ℂ)} {bm : ℝ → Path2}
      (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm), CouplingLocalConfigUMAC D hγ)
    (hLoc : BG20LocalSpeedRecoveryInput (ProbeMi.canonicalSLEModel ν)) :
    CanonicalHypotheses ν :=
  ⟨hcpl, tutteLP_canonical_of_zeroConeAnnulusLPForm_localConfig ν hcpl hZ h33, hLoc⟩

/-- **Theorem 1.4** (convergence of IDLA) at the canonical model from the couplings, the form on annuli of Lemma 3.5
for the zero cone, Lemma 3.3 and the local speed recovery of Berestycki–Gwynne. -/
theorem convergenceOfIDLA_canonical_of_zeroCone (ν : ℝ → Measure SLEPathCode)
    (hcpl : ∀ γ : ℝ, 0 < γ → γ < 2 →
      ∃ (P : Measure ℝ) (X X₀ hIG₀ : ℝ → Field) (B B' B₀ B₀' : ℝ≥0 → ℝ → ℝ) (U : ℝ → ℝ)
        (ηL η η₀ : ℝ → C(ℝ, ℂ)) (bm : ℝ → Path2),
        IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm ∧
        P.map (fun ω => slePathCode (ηL ω)) = ν (16 / γ ^ 2))
    (hZ : ∀ (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) {P : Measure ℝ} {X X₀ hIG₀ : ℝ → Field}
      {B B' B₀ B₀' : ℝ≥0 → ℝ → ℝ} {U : ℝ → ℝ} {ηL η η₀ : ℝ → C(ℝ, ℂ)} {bm : ℝ → Path2}
      (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm), ZeroConeAnnulusLPForm D hγ)
    (h33 : ∀ (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) {P : Measure ℝ} {X X₀ hIG₀ : ℝ → Field}
      {B B' B₀ B₀' : ℝ≥0 → ℝ → ℝ} {U : ℝ → ℝ} {ηL η η₀ : ℝ → C(ℝ, ℂ)} {bm : ℝ → Path2}
      (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm), CouplingLocalConfigUMAC D hγ)
    (hLoc : BG20LocalSpeedRecoveryInput (ProbeMi.canonicalSLEModel ν)) :
    ConvergenceOfIDLAStmt (ProbeMi.canonicalSLEModel ν) :=
  convergenceOfIDLA_canonical ν (canonicalHypotheses_of_zeroConeAnnulusLPForm_localConfig ν hcpl hZ h33 hLoc)

/-- **Theorem 1.6** (convergence of the divisible sandpile) at the canonical model from the couplings, the form on
annuli of Lemma 3.5 for the zero cone, Lemma 3.3 and the local speed recovery of Berestycki–Gwynne. -/
theorem convergenceOfDivSandpile_canonical_of_zeroCone (ν : ℝ → Measure SLEPathCode)
    (hcpl : ∀ γ : ℝ, 0 < γ → γ < 2 →
      ∃ (P : Measure ℝ) (X X₀ hIG₀ : ℝ → Field) (B B' B₀ B₀' : ℝ≥0 → ℝ → ℝ) (U : ℝ → ℝ)
        (ηL η η₀ : ℝ → C(ℝ, ℂ)) (bm : ℝ → Path2),
        IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm ∧
        P.map (fun ω => slePathCode (ηL ω)) = ν (16 / γ ^ 2))
    (hZ : ∀ (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) {P : Measure ℝ} {X X₀ hIG₀ : ℝ → Field}
      {B B' B₀ B₀' : ℝ≥0 → ℝ → ℝ} {U : ℝ → ℝ} {ηL η η₀ : ℝ → C(ℝ, ℂ)} {bm : ℝ → Path2}
      (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm), ZeroConeAnnulusLPForm D hγ)
    (h33 : ∀ (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) {P : Measure ℝ} {X X₀ hIG₀ : ℝ → Field}
      {B B' B₀ B₀' : ℝ≥0 → ℝ → ℝ} {U : ℝ → ℝ} {ηL η η₀ : ℝ → C(ℝ, ℂ)} {bm : ℝ → Path2}
      (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm), CouplingLocalConfigUMAC D hγ)
    (hLoc : BG20LocalSpeedRecoveryInput (ProbeMi.canonicalSLEModel ν)) :
    ConvergenceOfDivSandpileStmt (ProbeMi.canonicalSLEModel ν) :=
  convergenceOfDivSandpile_canonical ν
    (canonicalHypotheses_of_zeroConeAnnulusLPForm_localConfig ν hcpl hZ h33 hLoc)

end MatedCRT
