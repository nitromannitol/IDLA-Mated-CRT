import MatedCRT.FirstPass.Derived.SheffieldWangSplitThinInt

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Thick points: the first moment of the integrand

With `A_z = h_ε(z) − h_R(0)`, `L = log (R / ε)`, `c = envConst γ f N b` and the event `A_z ≥ α L` of thick points, the
thick integrand is `e^{γ A_z} 1{A_z ≥ α L} (c W_z + 1)`, where `W_z` is the window at `z`. The window is independent of
`A_z`, and `E[c W_z] = 1`, so its mean is `2 E[e^{γ A_z}; A_z ≥ α L] ≤ 2 e^{L (γ²/2 − (α − γ)²/2)}` (for `γ ≤ α`).

* `integrable_thickT`, `integral_thickT_le`: integrability and the mean bound.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function Real Metric
open scoped Topology NNReal ENNReal Interval
open LQGDimension.ExistAsm
open MatedCRT.LQGMeasureChart

set_option linter.unusedSectionVars false

namespace MatedCRT
namespace SheffieldWang

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {hC : Ω → (ℂ → ℝ) → ℝ}
  {Hc : Ω → ℝ → ℂ → ℝ} {γ : ℝ} {f : ℂ → ℝ} {N : ℕ}

/-- The thick integrand at `z`. -/
def thickT {Ω : Type} (γ α ε R : ℝ) (f : ℂ → ℝ) (N : ℕ) (b : Bool) (hC : Ω → (ℂ → ℝ) → ℝ)
    (Hc : Ω → ℝ → ℂ → ℝ) (z : ℂ) (ω : Ω) : ℝ :=
  thickF γ (α * Real.log (R / ε)) (Hc ω ε z - Hc ω R 0) *
    (envConst γ f N b * (envWindow γ f (hC ω) (Hc ω) N b ε z).toReal + 1)

/-- **The thick integrand is integrable, with mean at most `2 e^{L (γ²/2 − (α − γ)²/2)}`.** -/
theorem integrable_thickT (hγ0 : 0 < γ) (hγ2 : γ < 2) (hf : IsMollifier f)
    (hGFF : LatticeProb.Gauss.IsWholePlaneGFF P hC Hc) (hrad : RadialPairing f hC Hc P) (hN : 1 ≤ N) (b : Bool)
    {ε R : ℝ} (hε : 0 < ε) {z : ℂ} (hz : ‖z‖ + ε ≤ R) {α : ℝ} (hα : γ ≤ α) :
    Integrable (fun ω => thickT γ α ε R f N b hC Hc z ω) P ∧
      ∫ ω, thickT γ α ε R f N b hC Hc z ω ∂P ≤
        2 * Real.exp (Real.log (R / ε) * (γ ^ 2 / 2 - (α - γ) ^ 2 / 2)) := by
  have hR : 0 < R := by linarith [norm_nonneg z]
  have hεR : ε ≤ R := by linarith [norm_nonneg z]
  set c := envConst γ f N b with hc
  have hcpos : 0 < c := envConst_pos_of_isMollifier hf N b
  set W : Ω → ℝ := fun ω => (envWindow γ f (hC ω) (Hc ω) N b ε z).toReal with hW
  set A : Ω → ℝ := fun ω => Hc ω ε z - Hc ω R 0 with hA
  set a : ℝ := α * Real.log (R / ε) with ha
  have hWint : Integrable W P := integrable_winReal (γ := γ) hf hGFF hrad hN b hε z
  have hWmean : ∫ ω, W ω ∂P = c⁻¹ := integral_winReal (γ := γ) hf hGFF hrad hN b hε z
  have hind : IndepFun (fun ω => c * W ω + 1) (fun ω => thickF γ a (A ω)) P := by
    have h := indep_winReal_outside hγ0 hγ2 hf hGFF hrad hN b hε z hz (∅ : Set (ℝ × ℂ)) (by simp)
    exact h.comp (φ := fun x : ℝ => c * x + 1)
      (ψ := fun p : ℝ × ((∅ : Set (ℝ × ℂ)) → ℝ) => thickF γ a p.1) (by fun_prop)
      ((measurable_thickF γ a).comp measurable_fst)
  have hL : ((Real.log (R / ε)).toNNReal : ℝ) = Real.log (R / ε) :=
    Real.coe_toNNReal _ (Real.log_nonneg ((one_le_div hε).mpr hεR))
  have hYint' : Integrable (fun ω => (Set.Ici a).indicator (fun x => Real.exp (γ * x)) (A ω)) P := by
    have hI := (integrable_exp_mul_gaussianReal (μ := 0)
      (v := (Real.log (R / ε)).toNNReal) γ).indicator (measurableSet_Ici (a := a))
    have := (hGFF.hasLaw_recentred_circle hε hz).integrable_comp hI
    exact this
  have hYint : Integrable (fun ω => thickF γ a (A ω)) P :=
    Integrable.mono' hYint' ((measurable_thickF γ a).comp (measurable_recentred hGFF hε hR z)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (thickF_nonneg _ _ _)]; exact thickF_le_Ici γ a _)
  have hXint : Integrable (fun ω => c * W ω + 1) P := (hWint.const_mul c).add (integrable_const 1)
  have hXmean : ∫ ω, (c * W ω + 1) ∂P = 2 := by
    rw [integral_add (hWint.const_mul c) (integrable_const 1), integral_const_mul, hWmean]
    simp [hcpos.ne']
    norm_num
  have hYle : ∫ ω, thickF γ a (A ω) ∂P ≤ Real.exp (Real.log (R / ε) * (γ ^ 2 / 2 - (α - γ) ^ 2 / 2)) := by
    have hb := LatticeProb.GaussTail.integral_indicator_Ici_exp_mul_le_of_hasLaw
      (hGFF.hasLaw_recentred_circle hε hz) hα
    rw [hL] at hb
    refine le_trans (integral_mono hYint hYint' fun ω => thickF_le_Ici γ a _) ?_
    exact hb
  have hprod : (fun ω => thickT γ α ε R f N b hC Hc z ω) = fun ω => (c * W ω + 1) * thickF γ a (A ω) :=
    funext fun ω => by simp only [thickT, hA, hW, ha, hc]; ring
  refine ⟨?_, ?_⟩
  · rw [hprod]; exact hind.integrable_mul hXint hYint
  · rw [hprod, hind.integral_fun_mul_eq_mul_integral hXint.aestronglyMeasurable hYint.aestronglyMeasurable,
      hXmean]
    exact mul_le_mul_of_nonneg_left hYle (by norm_num)

end SheffieldWang
end MatedCRT
