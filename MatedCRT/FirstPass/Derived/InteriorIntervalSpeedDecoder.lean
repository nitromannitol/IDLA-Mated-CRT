import MatedCRT.FirstPass.Derived.ExitTimeScaling
import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Decoding speed from an interior lifetime law

The mean lifetime scales inversely with the speed. Given the Green scalar
identification, the same measurable quotient recovers each admissible speed.
-/

set_option autoImplicit false

open MeasureTheory MarkovProcess
open scoped ENNReal NNReal

namespace MatedCRT

/-- The mean exit time under a time-scaled path law is divided by the speed. -/
theorem lintegral_exitTime_map_timeScalePath {U : Set ℂ} (hU : IsOpen U)
    (P : Measure (ContinuousPath ℂ)) {c : ℝ≥0} (hc : c ≠ 0) :
    (∫⁻ f, ContinuousPath.exitTime U f ∂(P.map (timeScalePath c))) =
      (∫⁻ f, ContinuousPath.exitTime U f ∂P) / (c : ℝ≥0∞) := by
  have hm := ContinuousPath.measurable_exitTime U hU
  rw [lintegral_map hm (measurable_timeScalePath c)]
  simp only [exitTime_timeScalePath U hc, div_eq_mul_inv]
  exact lintegral_mul_const _ hm

/-- The real speed decoder in the units of the annealed median. -/
noncomputable def interiorExitSpeed (median : ℝ≥0) (A : ℝ≥0∞) (Q : Measure ℝ≥0∞) : ℝ := by
  classical
  let d := (median : ℝ≥0∞) * ∫⁻ t, t ∂Q
  exact if 0 < d ∧ d < ⊤ then A.toReal / d.toReal else 0

/-- The speed decoder is a measurable function of the observed scalar and lifetime law. -/
theorem measurable_interiorExitSpeed (median : ℝ≥0) :
    Measurable fun p : ℝ≥0∞ × Measure ℝ≥0∞ => interiorExitSpeed median p.1 p.2 := by
  classical
  let d : ℝ≥0∞ × Measure ℝ≥0∞ → ℝ≥0∞ := fun p =>
    (median : ℝ≥0∞) * ∫⁻ t, t ∂p.2
  have hm : Measurable d :=
    measurable_const.mul ((Measure.measurable_lintegral measurable_id).comp measurable_snd)
  exact Measurable.ite ((measurableSet_lt measurable_const hm).inter
    (measurableSet_lt hm measurable_const)) (measurable_fst.ennreal_toReal.div hm.ennreal_toReal)
    measurable_const

/-- A positive finite Green scalar and its matching mean lifetime determine any
admissible positive speed. -/
theorem interiorExitSpeed_eq_of_mean {median c : ℝ≥0} {A : ℝ≥0∞} {Q : Measure ℝ≥0∞}
    (hm : 0 < median) (hc : 0 < c) (hA : 0 < A) (hAtop : A < ⊤)
    (hmean : (∫⁻ t, t ∂Q) = A / ((c : ℝ≥0∞) * (median : ℝ≥0∞))) :
    interiorExitSpeed median A Q = (c : ℝ) := by
  classical
  have hm' : (median : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm.ne'
  have hc' : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  have htop : (c : ℝ≥0∞) * (median : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top
  have hp : 0 < A / ((c : ℝ≥0∞) * (median : ℝ≥0∞)) := ENNReal.div_pos hA.ne' htop
  have hf : A / ((c : ℝ≥0∞) * (median : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.div_ne_top hAtop.ne (mul_ne_zero hc' hm')
  have hp' : 0 < (median : ℝ≥0∞) * (A / ((c : ℝ≥0∞) * (median : ℝ≥0∞))) :=
    pos_iff_ne_zero.mpr (mul_ne_zero hm' hp.ne')
  have hf' : (median : ℝ≥0∞) * (A / ((c : ℝ≥0∞) * (median : ℝ≥0∞))) < ⊤ :=
    lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.coe_ne_top hf)
  simp only [interiorExitSpeed, hmean, hp', hf', and_self, ite_true, ENNReal.toReal_mul,
    ENNReal.toReal_div, ENNReal.coe_toReal]
  have hAr : 0 < A.toReal := ENNReal.toReal_pos hA.ne' hAtop.ne
  have hmr : 0 < (median : ℝ) := by exact_mod_cast hm
  have hcr : 0 < (c : ℝ) := by exact_mod_cast hc
  field_simp

end MatedCRT
