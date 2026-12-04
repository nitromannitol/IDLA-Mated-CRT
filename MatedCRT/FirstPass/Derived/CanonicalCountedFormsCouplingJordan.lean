import MatedCRT.FirstPass.Derived.CanonicalCountedFormsLocalSpeed
import MatedCRT.FirstPass.Derived.InteriorIntervalCanonicalBridge

/-!
# Theorems 1.4 and 1.6 at the canonical model from the couplings, the interior interval input and the independence law

The forms `closed_1_4_quantumConeScaling_coneDimension_canonical_of_coupling_tutteLP_localSpeed` and
`closed_1_6_quantumConeScaling_coneDimension_canonical_of_coupling_tutteLP_localSpeed`
(`CanonicalCountedFormsLocalSpeed.lean`) with their premises `hTutteLP` and `hLoc` proved:

* `hTutteLP` from the couplings, by `tutteLP_canonical_of_coupling` (Gwynne–Miller–Sheffield, arXiv:1705.11161, proof of
  Theorem 3.4, case 1, with the polygonal cell configuration of the zero-cone cells from the law clause of Lemma A.4);
* `hLoc : BG20LocalSpeedRecoveryInput (ProbeMi.canonicalSLEModel ν)` by
  `bg20LocalSpeedRecoveryInput_canonical_of_interval` (`InteriorIntervalCanonicalBridge.lean`), from `hcpl`, `hI` and
  `hDMS`.

Remaining premises, all of package P1:
* `hcpl`: the mating-of-trees coupling (Duplantier–Miller–Sheffield, arXiv:1409.7055, Theorem 1.9);
* `hI`: the interior interval input of the two half-lines, `WindowInteriorIntervalInput (ProbeMi.canonicalSLEModel ν)`:
  on each half-line, almost surely the window `(∓3, ∓2, ∓1)` has an open conformal chart marked at two interior visits,
  and its mesh code is a measurable function of the curve-decorated quantum surface of that half;
* `hDMS`: the past/future independence law of Duplantier–Miller–Sheffield, Theorem 1.9,
  `DMSIntrinsicPastFutureIndependenceLaw ν`.

## Main statements

* `closed_1_4_quantumConeScaling_coneDimension_canonical_of_coupling_jordan_pastFuture`: Theorem 1.4.
* `closed_1_6_quantumConeScaling_coneDimension_canonical_of_coupling_jordan_pastFuture`: Theorem 1.6.
-/

set_option autoImplicit false

open MeasureTheory Set
open _root_.MatedCRTHarmonic _root_.MatedCRTHarmonic.MatedCRT
open scoped NNReal

open MatedCRT.GMS310Transfer

namespace MatedCRT.FirstPass.Derived

/-- **Theorem 1.4 at the canonical space-filling SLE model** from `hcpl`, `hI` and `hDMS`. -/
theorem closed_1_4_quantumConeScaling_coneDimension_canonical_of_coupling_jordan_pastFuture
    (ν : ℝ → Measure SLEPathCode)
    (hcpl : ∀ γ : ℝ, 0 < γ → γ < 2 →
      ∃ (P : Measure ℝ) (X X₀ hIG₀ : ℝ → Field) (B B' B₀ B₀' : ℝ≥0 → ℝ → ℝ) (U : ℝ → ℝ)
        (ηL η η₀ : ℝ → C(ℝ, ℂ)) (bm : ℝ → Path2),
        IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm ∧
        P.map (fun ω => slePathCode (ηL ω)) = ν (16 / γ ^ 2))
    (hI : WindowInteriorIntervalInput (ProbeMi.canonicalSLEModel ν))
    (hDMS : DMSIntrinsicPastFutureIndependenceLaw ν) :
    ConvergenceOfIDLAStmt (ProbeMi.canonicalSLEModel ν) :=
  closed_1_4_quantumConeScaling_coneDimension_canonical_of_coupling_tutteLP_localSpeed ν hcpl
    (tutteLP_canonical_of_coupling ν hcpl) (bg20LocalSpeedRecoveryInput_canonical_of_interval ν hcpl hI hDMS)

/-- **Theorem 1.6 at the canonical space-filling SLE model** from `hcpl`, `hI` and `hDMS`. -/
theorem closed_1_6_quantumConeScaling_coneDimension_canonical_of_coupling_jordan_pastFuture
    (ν : ℝ → Measure SLEPathCode)
    (hcpl : ∀ γ : ℝ, 0 < γ → γ < 2 →
      ∃ (P : Measure ℝ) (X X₀ hIG₀ : ℝ → Field) (B B' B₀ B₀' : ℝ≥0 → ℝ → ℝ) (U : ℝ → ℝ)
        (ηL η η₀ : ℝ → C(ℝ, ℂ)) (bm : ℝ → Path2),
        IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm ∧
        P.map (fun ω => slePathCode (ηL ω)) = ν (16 / γ ^ 2))
    (hI : WindowInteriorIntervalInput (ProbeMi.canonicalSLEModel ν))
    (hDMS : DMSIntrinsicPastFutureIndependenceLaw ν) :
    ConvergenceOfDivSandpileStmt (ProbeMi.canonicalSLEModel ν) :=
  closed_1_6_quantumConeScaling_coneDimension_canonical_of_coupling_tutteLP_localSpeed ν hcpl
    (tutteLP_canonical_of_coupling ν hcpl) (bg20LocalSpeedRecoveryInput_canonical_of_interval ν hcpl hI hDMS)

end MatedCRT.FirstPass.Derived
