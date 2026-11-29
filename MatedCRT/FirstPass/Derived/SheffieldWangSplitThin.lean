import MatedCRT.FirstPass.Derived.SheffieldWangSplitWindow
import LatticeProb.LQG.GaussianMultiplicativeChaos.GMCThinPart
import LatticeProb.LQG.GaussianMultiplicativeChaos.GMCThickPart

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Thin points: the second moment of the integrand

With `A_z = h_ε(z) − h_R(0)`, `L = log (R / ε)`, `c = envConst γ f N b` and the truncation `A_z ≤ α L`, the thin integrand is
`T_z = e^{γ A_z} 1{A_z ≤ α L} (c W_z − 1)`, where `W_z` is the window at `z`. The window is independent of `A_z`
(Markov property), so `E[T_z²] = E[e^{2γ A_z}; A_z ≤ α L] · E[(c W_z − 1)²]`, bounded by
`e^{L (2γ² − (2γ − α)²/2)} · c² K` where `K` bounds `E[W_z²]` and `E[c W_z] = 1`.

* `thinF`: the truncated exponential.
* `thinT`: the thin integrand.
* `integrable_thinT_sq`, `integral_thinT_sq_le`: square integrability and the second moment bound.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function Real Metric
open scoped Topology NNReal ENNReal Interval
open LQGDimension.ExistAsm
open MatedCRT.LQGMeasureChart

set_option linter.unusedSectionVars false

namespace MatedCRT
namespace SheffieldWang

/-- The truncated exponential `e^{γ x} 1{x ≤ a}`. -/
def thinF (γ a : ℝ) : ℝ → ℝ := (Set.Iic a).indicator fun x => Real.exp (γ * x)

/-- The truncated exponential `e^{γ x} 1{x > a}`. -/
def thickF (γ a : ℝ) : ℝ → ℝ := (Set.Ioi a).indicator fun x => Real.exp (γ * x)

theorem measurable_thinF (γ a : ℝ) : Measurable (thinF γ a) :=
  (by fun_prop : Measurable fun x : ℝ => Real.exp (γ * x)).indicator measurableSet_Iic

theorem measurable_thickF (γ a : ℝ) : Measurable (thickF γ a) :=
  (by fun_prop : Measurable fun x : ℝ => Real.exp (γ * x)).indicator measurableSet_Ioi

theorem thinF_nonneg (γ a x : ℝ) : 0 ≤ thinF γ a x :=
  Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) x

theorem thickF_nonneg (γ a x : ℝ) : 0 ≤ thickF γ a x :=
  Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) x

/-- The thin and thick parts add up to the exponential. -/
theorem thinF_add_thickF (γ a x : ℝ) : thinF γ a x + thickF γ a x = Real.exp (γ * x) := by
  unfold thinF thickF
  by_cases hx : x ≤ a
  · rw [Set.indicator_of_mem (show x ∈ Set.Iic a from hx),
      Set.indicator_of_notMem (show x ∉ Set.Ioi a from not_lt.2 hx), add_zero]
  · rw [Set.indicator_of_notMem (show x ∉ Set.Iic a from hx),
      Set.indicator_of_mem (show x ∈ Set.Ioi a from not_le.1 hx), zero_add]

theorem thickF_le_Ici (γ a x : ℝ) : thickF γ a x ≤ (Set.Ici a).indicator (fun x => Real.exp (γ * x)) x := by
  unfold thickF
  by_cases hx : a < x
  · rw [Set.indicator_of_mem (show x ∈ Set.Ioi a from hx), Set.indicator_of_mem (show x ∈ Set.Ici a from hx.le)]
  · rw [Set.indicator_of_notMem (show x ∉ Set.Ioi a from hx)]
    exact Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) x

theorem thinF_le {γ : ℝ} (hγ : 0 ≤ γ) (a x : ℝ) : thinF γ a x ≤ Real.exp (γ * a) := by
  unfold thinF
  by_cases hx : x ∈ Set.Iic a
  · rw [Set.indicator_of_mem hx]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hx hγ)
  · rw [Set.indicator_of_notMem hx]; exact (Real.exp_pos _).le

theorem thinF_sq (γ a x : ℝ) : thinF γ a x ^ 2 = (Set.Iic a).indicator (fun x => Real.exp (2 * γ * x)) x :=
  LatticeProb.GaussTail.indicator_exp_mul_sq _ γ x

/-- The thin integrand at `z`. -/
def thinT {Ω : Type} (γ α ε R : ℝ) (f : ℂ → ℝ) (N : ℕ) (b : Bool) (hC : Ω → (ℂ → ℝ) → ℝ)
    (Hc : Ω → ℝ → ℂ → ℝ) (z : ℂ) (ω : Ω) : ℝ :=
  thinF γ (α * Real.log (R / ε)) (Hc ω ε z - Hc ω R 0) *
    (envConst γ f N b * (envWindow γ f (hC ω) (Hc ω) N b ε z).toReal - 1)

/-- The bound of the second moment of the thin integrand. -/
def thinBound (γ α ε R : ℝ) (f : ℂ → ℝ) (N : ℕ) (b : Bool) : ℝ :=
  envConst γ f N b ^ 2 * (envSqBound γ f N).toReal *
    Real.exp (Real.log (R / ε) * (2 * γ ^ 2 - (2 * γ - α) ^ 2 / 2))

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {hC : Ω → (ℂ → ℝ) → ℝ}
  {Hc : Ω → ℝ → ℂ → ℝ} {γ : ℝ} {f : ℂ → ℝ} {N : ℕ}

theorem measurable_recentred (hGFF : LatticeProb.Gauss.IsWholePlaneGFF P hC Hc) {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R)
    (z : ℂ) : Measurable fun ω => Hc ω ε z - Hc ω R 0 :=
  (hGFF.measurable_circle ε z hε).sub (hGFF.measurable_circle R 0 hR)

/-- The thin integrand is square integrable, and its second moment is bounded. -/
theorem integrable_thinT_sq (hγ0 : 0 < γ) (hγ2 : γ < 2) (hf : IsMollifier f)
    (hGFF : LatticeProb.Gauss.IsWholePlaneGFF P hC Hc) (hrad : RadialPairing f hC Hc P) (hN : 1 ≤ N) (b : Bool)
    {ε R : ℝ} (hε : 0 < ε) {z : ℂ} (hz : ‖z‖ + ε ≤ R) {α : ℝ} (hα : α ≤ 2 * γ) :
    Integrable (fun ω => thinT γ α ε R f N b hC Hc z ω ^ 2) P ∧
      ∫ ω, thinT γ α ε R f N b hC Hc z ω ^ 2 ∂P ≤ thinBound γ α ε R f N b := by
  have hR : 0 < R := by linarith [norm_nonneg z]
  have hεR : ε ≤ R := by linarith [norm_nonneg z]
  set c := envConst γ f N b with hc
  have hcpos : 0 < c := envConst_pos_of_isMollifier hf N b
  set W : Ω → ℝ := fun ω => (envWindow γ f (hC ω) (Hc ω) N b ε z).toReal with hW
  set A : Ω → ℝ := fun ω => Hc ω ε z - Hc ω R 0 with hA
  set a : ℝ := α * Real.log (R / ε) with ha
  have hWm : AEMeasurable W P := aemeasurable_winReal hf hGFF hrad hN b hε z
  have hAm : Measurable A := measurable_recentred hGFF hε hR z
  have hWint : Integrable W P := integrable_winReal (γ := γ) hf hGFF hrad hN b hε z
  have hW2int : Integrable (fun ω => W ω ^ 2) P := integrable_winReal_sq (γ := γ) hf hGFF hrad hN b hε z
  have hWmean : ∫ ω, W ω ∂P = c⁻¹ := integral_winReal (γ := γ) hf hGFF hrad hN b hε z
  have hW2le : ∫ ω, W ω ^ 2 ∂P ≤ (envSqBound γ f N).toReal := integral_winReal_sq_le (γ := γ) hf hGFF hrad hN b hε z
  have hind : IndepFun (fun ω => (c * W ω - 1) ^ 2) (fun ω => thinF γ a (A ω) ^ 2) P := by
    have h := indep_winReal_outside hγ0 hγ2 hf hGFF hrad hN b hε z hz (∅ : Set (ℝ × ℂ)) (by simp)
    exact h.comp (φ := fun x : ℝ => (c * x - 1) ^ 2)
      (ψ := fun p : ℝ × ((∅ : Set (ℝ × ℂ)) → ℝ) => thinF γ a p.1 ^ 2) (by fun_prop)
      (((measurable_thinF γ a).comp measurable_fst).pow_const 2)
  have hexpand : (fun ω => (c * W ω - 1) ^ 2) = fun ω => c ^ 2 * W ω ^ 2 - 2 * c * W ω + 1 :=
    funext fun ω => by ring
  have hXint : Integrable (fun ω => (c * W ω - 1) ^ 2) P := by
    rw [hexpand]
    exact ((hW2int.const_mul _).sub (hWint.const_mul _)).add (integrable_const 1)
  have hYint : Integrable (fun ω => thinF γ a (A ω) ^ 2) P := by
    refine Integrable.mono' (integrable_const (Real.exp (γ * a) ^ 2))
      (((measurable_thinF γ a).comp hAm).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (thinF_nonneg _ _ _) (thinF_le hγ0.le a _) 2
  have hprod : (fun ω => thinT γ α ε R f N b hC Hc z ω ^ 2) =
      fun ω => (c * W ω - 1) ^ 2 * thinF γ a (A ω) ^ 2 := funext fun ω => by
    simp only [thinT, hA, hW, ha, hc]; ring
  have hXm : AEStronglyMeasurable (fun ω => (c * W ω - 1) ^ 2) P := hXint.aestronglyMeasurable
  have hYm : AEStronglyMeasurable (fun ω => thinF γ a (A ω) ^ 2) P := hYint.aestronglyMeasurable
  have hEX : ∫ ω, (c * W ω - 1) ^ 2 ∂P = c ^ 2 * ∫ ω, W ω ^ 2 ∂P - 1 := by
    have i1 : Integrable (fun ω => c ^ 2 * W ω ^ 2 - 2 * c * W ω) P :=
      (hW2int.const_mul (c ^ 2)).sub (hWint.const_mul (2 * c))
    rw [hexpand, integral_add (f := fun ω => c ^ 2 * W ω ^ 2 - 2 * c * W ω) (g := fun _ => (1 : ℝ)) i1
      (integrable_const 1),
      integral_sub (f := fun ω => c ^ 2 * W ω ^ 2) (g := fun ω => 2 * c * W ω) (hW2int.const_mul (c ^ 2))
      (hWint.const_mul (2 * c)), integral_const_mul, integral_const_mul, hWmean]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    field_simp
    ring
  have hEY : ∫ ω, thinF γ a (A ω) ^ 2 ∂P ≤
      Real.exp (Real.log (R / ε) * (2 * γ ^ 2 - (2 * γ - α) ^ 2 / 2)) := by
    have hL : ((Real.log (R / ε)).toNNReal : ℝ) = Real.log (R / ε) :=
      Real.coe_toNNReal _ (Real.log_nonneg ((one_le_div hε).mpr hεR))
    have hb := LatticeProb.GaussTail.integral_indicator_Iic_exp_mul_le_of_hasLaw
      (hGFF.hasLaw_recentred_circle hε hz) hα
    rw [hL] at hb
    calc ∫ ω, thinF γ a (A ω) ^ 2 ∂P
        = ∫ ω, (Set.Iic (α * Real.log (R / ε))).indicator (fun x => Real.exp (2 * γ * x))
            (Hc ω ε z - Hc ω R 0) ∂P := by
          refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
          exact thinF_sq γ a _
      _ ≤ _ := hb.trans (le_of_eq (by congr 1; ring))
  have hnn : 0 ≤ ∫ ω, (c * W ω - 1) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  refine ⟨?_, ?_⟩
  · rw [hprod]; exact hind.integrable_mul hXint hYint
  · rw [hprod, hind.integral_fun_mul_eq_mul_integral hXm hYm]
    unfold thinBound
    refine mul_le_mul ?_ hEY (integral_nonneg fun ω => sq_nonneg _) (by positivity)
    rw [hEX]
    have := mul_le_mul_of_nonneg_left hW2le (sq_nonneg c)
    linarith


/-- **Orthogonality of the thin integrands at distance `≥ 2ε`.** The window at `z` is independent of the outside
observables, among which are the truncated exponential at `z` and the whole thin integrand at `w`; and `E[c W_z − 1] = 0`. -/
theorem integral_thinT_mul_eq_zero (hγ0 : 0 < γ) (hγ2 : γ < 2) (hf : IsMollifier f)
    (hGFF : LatticeProb.Gauss.IsWholePlaneGFF P hC Hc) (hrad : RadialPairing f hC Hc P) (hN : 1 ≤ N) (b : Bool)
    {ε R : ℝ} (hε : 0 < ε) {z w : ℂ} (hz : ‖z‖ + ε ≤ R) (hw : ‖w‖ + ε ≤ R) (hzw : 2 * ε ≤ ‖z - w‖) (α : ℝ) :
    ∫ ω, thinT γ α ε R f N b hC Hc z ω * thinT γ α ε R f N b hC Hc w ω ∂P = 0 := by
  have hR : 0 < R := by linarith [norm_nonneg z]
  set c := envConst γ f N b with hc
  have hcpos : 0 < c := envConst_pos_of_isMollifier hf N b
  set a : ℝ := α * Real.log (R / ε) with ha
  set O : Set (ℝ × ℂ) := insert (ε, w) (Set.range fun d : ratTimes => (ε * Real.exp (-((d : ℝ≥0) : ℝ)), w)) with hO
  have hmem0 : (ε, w) ∈ O := Set.mem_insert _ _
  have hmemd : ∀ d : ratTimes, (ε * Real.exp (-((d : ℝ≥0) : ℝ)), w) ∈ O := fun d => Set.mem_insert_of_mem _ ⟨d, rfl⟩
  have hOprop : ∀ p ∈ O, 0 < p.1 ∧ ‖p.2‖ + p.1 ≤ R ∧ ε + p.1 ≤ ‖z - p.2‖ := by
    intro p hp
    have h1 : 0 < p.1 ∧ p.1 ≤ ε ∧ p.2 = w := by
      rcases hp with rfl | ⟨d, rfl⟩
      · exact ⟨hε, le_rfl, rfl⟩
      · exact ⟨mul_pos hε (Real.exp_pos _), mul_le_of_le_one_right hε.le (Real.exp_le_one_iff.2 (by simp)), rfl⟩
    obtain ⟨hp0, hp1, hp2⟩ := h1
    refine ⟨hp0, ?_, ?_⟩
    · rw [hp2]; linarith
    · rw [hp2]; linarith
  -- the thin integrand at `w` as a function of the outside observables
  set Φw : (O → ℝ) → ℝ≥0∞ := fun v => ENNReal.ofReal (Real.exp (γ ^ 2 / 2 * mollConst f)) *
    windowFun γ f N b (yx fun d : ratTimes => v ⟨(ε * Real.exp (-((d : ℝ≥0) : ℝ)), w), hmemd d⟩ - v ⟨(ε, w), hmem0⟩)
    with hΦw
  set Gw : (O → ℝ) → ℝ := fun v => thinF γ a (v ⟨(ε, w), hmem0⟩) * (c * (Φw v).toReal - 1) with hGw
  have hΦm : Measurable Φw := by
    refine Measurable.const_mul ((measurable_windowFun γ f N b).comp ?_) _
    exact Measurable.of_eval fun d => (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hGm : Measurable Gw :=
    ((measurable_thinF γ a).comp (measurable_pi_apply _)).mul
      ((measurable_const.mul (ENNReal.measurable_toReal.comp hΦm)).sub measurable_const)
  have hwae : ∀ᵐ ω ∂P, thinT γ α ε R f N b hC Hc w ω =
      Gw (fun p : O => Hc ω p.1.1 p.1.2 - Hc ω R 0) := by
    filter_upwards [ae_envWindow_eq_winModel (γ := γ) hf hGFF hrad hN b hε (H := Hc)
      (Filter.Eventually.of_forall fun _ _ _ => rfl)] with ω hω
    have hcoord : coordH Hc ε w ω = fun d : ratTimes =>
        (Hc ω (ε * Real.exp (-((d : ℝ≥0) : ℝ))) w - Hc ω R 0) - (Hc ω ε w - Hc ω R 0) := by
      funext d
      simp only [coordH]
      ring
    have e1 : envWindow γ f (hC ω) (Hc ω) N b ε w =
        Φw (fun p : O => Hc ω p.1.1 p.1.2 - Hc ω R 0) := by
      rw [hω w]
      unfold winModel
      rw [hcoord]
    show thinF γ a (Hc ω ε w - Hc ω R 0) * (c * (envWindow γ f (hC ω) (Hc ω) N b ε w).toReal - 1) =
      thinF γ a (Hc ω ε w - Hc ω R 0) * (c * (Φw (fun p : O => Hc ω p.1.1 p.1.2 - Hc ω R 0)).toReal - 1)
    rw [e1]
  set X : Ω → ℝ := fun ω => c * (envWindow γ f (hC ω) (Hc ω) N b ε z).toReal - 1 with hX
  set Ψ : ℝ × (O → ℝ) → ℝ := fun p => thinF γ a p.1 * Gw p.2 with hΨ
  have hΨm : Measurable Ψ := ((measurable_thinF γ a).comp measurable_fst).mul (hGm.comp measurable_snd)
  have hind : IndepFun X (fun ω => Ψ (Hc ω ε z - Hc ω R 0, fun p : O => Hc ω p.1.1 p.1.2 - Hc ω R 0)) P := by
    have h := indep_winReal_outside hγ0 hγ2 hf hGFF hrad hN b hε z hz O hOprop
    exact h.comp (φ := fun x : ℝ => c * x - 1) (ψ := Ψ) (by fun_prop) hΨm
  have hXmean : ∫ ω, X ω ∂P = 0 := by
    have h1 := integral_winReal (γ := γ) hf hGFF hrad hN b hε z
    have hint := integrable_winReal (γ := γ) hf hGFF hrad hN b hε z
    have h1' : ∫ ω, (envWindow γ f (hC ω) (Hc ω) N b ε z).toReal ∂P = c⁻¹ := h1
    simp only [hX]
    rw [integral_sub (hint.const_mul c) (integrable_const 1), integral_const_mul, h1']
    simp [hcpos.ne']
  have hXm : AEStronglyMeasurable X P :=
    ((aemeasurable_winReal hf hGFF hrad hN b hε z).const_mul c |>.sub_const 1).aestronglyMeasurable
  have hYm : AEStronglyMeasurable (fun ω => Ψ (Hc ω ε z - Hc ω R 0, fun p : O => Hc ω p.1.1 p.1.2 - Hc ω R 0)) P := by
    refine (hΨm.comp ?_).aestronglyMeasurable
    exact (measurable_recentred hGFF hε hR z).prodMk (Measurable.of_eval fun p =>
      (hGFF.measurable_circle _ _ (hOprop p p.2).1).sub (hGFF.measurable_circle R 0 hR))
  have hcongr : ∀ᵐ ω ∂P, thinT γ α ε R f N b hC Hc z ω * thinT γ α ε R f N b hC Hc w ω =
      X ω * Ψ (Hc ω ε z - Hc ω R 0, fun p : O => Hc ω p.1.1 p.1.2 - Hc ω R 0) := by
    filter_upwards [hwae] with ω hω
    rw [hω]
    simp only [thinT, hX, hΨ, ha, hc]
    ring
  rw [integral_congr_ae hcongr, hind.integral_fun_mul_eq_mul_integral hXm hYm, hXmean, zero_mul]

end SheffieldWang
end MatedCRT
