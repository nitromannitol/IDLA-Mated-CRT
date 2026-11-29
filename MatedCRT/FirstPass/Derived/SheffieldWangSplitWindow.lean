import MatedCRT.FirstPass.Derived.SheffieldWangSplitModel

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The window as a real random variable: mean, second moment and independence

For a whole-plane Gaussian free field with radial pairings and a fixed centre `z` and scale `ε`, the real variable
`winReal = (envWindow ...).toReal` is measurable (a.e. equal to a measurable model), has mean `1 / envConst`,
a second moment bounded by `envSqBound` (independently of `ε` and `z`), and is independent of the recentred circle
averages outside its disc.

* `aemeasurable_winReal`, `integral_winReal`, `integral_winReal_sq_le`: measurability, mean and second moment.
* `indep_winReal_outside`: independence from the outside observables.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function Real Metric
open scoped Topology NNReal ENNReal Interval
open LQGDimension.ExistAsm

set_option linter.unusedSectionVars false
open MatedCRT.LQGMeasureChart

namespace MatedCRT
namespace SheffieldWang

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {hC : Ω → (ℂ → ℝ) → ℝ}
  {Hc : Ω → ℝ → ℂ → ℝ} {γ : ℝ} {f : ℂ → ℝ} {N : ℕ}

theorem aemeasurable_envWindow (hf : IsMollifier f) (hGFF : LatticeProb.Gauss.IsWholePlaneGFF P hC Hc)
    (hrad : RadialPairing f hC Hc P) (hN : 1 ≤ N) (b : Bool) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    AEMeasurable (fun ω => envWindow γ f (hC ω) (Hc ω) N b ε z) P := by
  have h := ae_envWindow_eq_winModel (γ := γ) hf hGFF hrad hN b hε (H := Hc)
    (Filter.Eventually.of_forall fun _ _ _ => rfl)
  have hm : Measurable fun ω => winModel γ f N b Hc ε z ω := by
    have hc : Measurable fun ω => coordH Hc ε z ω := by
      refine Measurable.of_eval fun d => ?_
      exact (hGFF.measurable_circle _ z (mul_pos hε (Real.exp_pos _))).sub (hGFF.measurable_circle ε z hε)
    exact ((measurable_windowFun γ f N b).comp hc).const_mul _
  exact hm.aemeasurable.congr (h.mono fun ω hω => (hω z).symm)

theorem ae_envWindow_lt_top (hf : IsMollifier f) (hGFF : LatticeProb.Gauss.IsWholePlaneGFF P hC Hc)
    (hrad : RadialPairing f hC Hc P) (hN : 1 ≤ N) (b : Bool) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    ∀ᵐ ω ∂P, envWindow γ f (hC ω) (Hc ω) N b ε z < ⊤ := by
  have h := lintegral_envWindow_eq (γ := γ) hf hGFF hrad hN b hε z
  exact ae_lt_top' (aemeasurable_envWindow hf hGFF hrad hN b hε z) (by rw [h]; exact ENNReal.ofReal_ne_top)

theorem aemeasurable_winReal (hf : IsMollifier f) (hGFF : LatticeProb.Gauss.IsWholePlaneGFF P hC Hc)
    (hrad : RadialPairing f hC Hc P) (hN : 1 ≤ N) (b : Bool) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    AEMeasurable (fun ω => (envWindow γ f (hC ω) (Hc ω) N b ε z).toReal) P :=
  (aemeasurable_envWindow hf hGFF hrad hN b hε z).ennreal_toReal

/-- The mean of the real window is `1 / envConst`. -/
theorem integral_winReal (hf : IsMollifier f) (hGFF : LatticeProb.Gauss.IsWholePlaneGFF P hC Hc)
    (hrad : RadialPairing f hC Hc P) (hN : 1 ≤ N) (b : Bool) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    ∫ ω, (envWindow γ f (hC ω) (Hc ω) N b ε z).toReal ∂P = (envConst γ f N b)⁻¹ := by
  rw [integral_toReal (aemeasurable_envWindow hf hGFF hrad hN b hε z) (ae_envWindow_lt_top hf hGFF hrad hN b hε z),
    lintegral_envWindow_eq hf hGFF hrad hN b hε z, ENNReal.toReal_ofReal]
  exact inv_nonneg.2 (envConst_pos_of_isMollifier hf N b).le

theorem integrable_winReal (hf : IsMollifier f) (hGFF : LatticeProb.Gauss.IsWholePlaneGFF P hC Hc)
    (hrad : RadialPairing f hC Hc P) (hN : 1 ≤ N) (b : Bool) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    Integrable (fun ω => (envWindow γ f (hC ω) (Hc ω) N b ε z).toReal) P := by
  refine ⟨(aemeasurable_winReal hf hGFF hrad hN b hε z).aestronglyMeasurable, ?_⟩
  have h := lintegral_envWindow_eq (γ := γ) hf hGFF hrad hN b hε z
  refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) (h ▸ ENNReal.ofReal_lt_top)
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

/-- The real window is square integrable, with a bound independent of the scale and the centre. -/
theorem integrable_winReal_sq (hf : IsMollifier f) (hGFF : LatticeProb.Gauss.IsWholePlaneGFF P hC Hc)
    (hrad : RadialPairing f hC Hc P) (hN : 1 ≤ N) (b : Bool) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    Integrable (fun ω => ((envWindow γ f (hC ω) (Hc ω) N b ε z).toReal) ^ 2) P := by
  refine ⟨((aemeasurable_winReal hf hGFF hrad hN b hε z).pow_const 2).aestronglyMeasurable, ?_⟩
  have h := lintegral_envWindow_sq_le (γ := γ) hf hGFF hrad hN b hε z
  have hfin : envSqBound γ f N < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) (lt_of_le_of_lt h hfin)
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow ENNReal.toReal_nonneg]
  exact pow_le_pow_left' ENNReal.ofReal_toReal_le 2

theorem integral_winReal_sq_le (hf : IsMollifier f) (hGFF : LatticeProb.Gauss.IsWholePlaneGFF P hC Hc)
    (hrad : RadialPairing f hC Hc P) (hN : 1 ≤ N) (b : Bool) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    ∫ ω, ((envWindow γ f (hC ω) (Hc ω) N b ε z).toReal) ^ 2 ∂P ≤ (envSqBound γ f N).toReal := by
  have hi := integrable_winReal_sq (γ := γ) hf hGFF hrad hN b hε z
  have hfin : envSqBound γ f N < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => sq_nonneg _) hi.aestronglyMeasurable]
  refine ENNReal.toReal_mono hfin.ne (le_trans (le_of_eq ?_) (lintegral_envWindow_sq_le (γ := γ) hf hGFF hrad hN b hε z))
  refine lintegral_congr_ae ?_
  filter_upwards [ae_envWindow_lt_top (γ := γ) hf hGFF hrad hN b hε z] with ω hω
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hω.ne]

/-- **Independence of the real window from the outside observables** (the Markov property). -/
theorem indep_winReal_outside {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (hf : IsMollifier f)
    (hGFF : LatticeProb.Gauss.IsWholePlaneGFF P hC Hc) (hrad : RadialPairing f hC Hc P) (hN : 1 ≤ N)
    (b : Bool) {ε : ℝ} (hε : 0 < ε) (z : ℂ) {R : ℝ} (hz : ‖z‖ + ε ≤ R) (O : Set (ℝ × ℂ))
    (hO : ∀ p ∈ O, 0 < p.1 ∧ ‖p.2‖ + p.1 ≤ R ∧ ε + p.1 ≤ ‖z - p.2‖) :
    IndepFun (fun ω => (envWindow γ f (hC ω) (Hc ω) N b ε z).toReal)
      (fun ω => (Hc ω ε z - Hc ω R 0, fun p : O => Hc ω p.1.1 p.1.2 - Hc ω R 0)) P := by
  have h := indepEnvWindowOutside_holds γ hγ0 hγ2 f hf Ω P inferInstance hC Hc hGFF hrad N hN b ε hε z R hz O hO
  exact h.comp ENNReal.measurable_toReal measurable_id

end SheffieldWang
end MatedCRT
