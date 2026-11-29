import MatedCRT.FirstPass.Derived.SheffieldWangConstantsPos
import MatedCRT.FirstPass.Derived.LQGMeasureChartSmooth
import LatticeProb.Gauss.GaussianClosure

/-!
# The mean of the exponential of the Brownian radial integral, and the constants for a mollifier

Source: S. Sheffield, M. Wang, *Field-measure correspondence in Liouville quantum gravity almost
surely commutes with all conformal maps simultaneously*, arXiv:1605.06171v2, pp. 10-11.

For `w(t) = f(e^{-t}) e^{-2t}` and the Wiener motion `B`, the variable `Y = ∫₀^∞ B_t w(t) dt` is a centred
Gaussian: it is the almost sure limit of the Riemann sums `∑ c_k B_{k/m}` (each a centred Gaussian) as the mesh
tends to `0` and the horizon to `∞`, and an almost sure limit of centred Gaussians is a centred Gaussian. Its
variance is `E Y² = ∬ min(s, t) w(s) w(t) ds dt` (Fubini, with the bound `E |H B_t| ≤ K (1 + t)`), which the
substitution `x = e^{-t}` turns into `-C / (4π²)`, where
`C = 4π² ∬_{[0,1]²} log (x ∨ y) f(x) f(y) x y dx dy` is the constant of Sheffield–Wang (2016), (3.4)
(`LQGMeasureChart.mollConst`). Hence `E exp(2πγ Y) = exp(-γ² C / 2)`.

* `exists_gaussian_of_ae_tendsto`: an almost sure limit of centred Gaussians is a centred Gaussian.
* `exists_gaussian_integral_Ioi`: `Y` is a centred Gaussian.
* `integral_mul_integral_swBM`: `E[H ∫₀^∞ B_t w(t) dt] = ∫₀^∞ E[H B_t] w(t) dt`.
* `exists_gaussian_variance_integral`: the variance of `Y` is `∬ min(s, t) w(s) w(t) ds dt`.
* `four_pi_sq_mul_double_integral`: `4π² ∬ min(s, t) w(s) w(t) ds dt = -C`.
* `envNum_eq_exp`: `envNum γ f = exp(-γ² C / 2)`.
* `envConst_pos_of_isMollifier`, `tendsto_envConst_of_isMollifier`, `envConst_eq_exp_div`: the constants
  for a mollifier.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function Real
open scoped Topology NNReal ENNReal Interval
open LQGDimension.ExistAsm

namespace MatedCRT
namespace SheffieldWang

section Gauss

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- An almost sure limit of centred Gaussian random variables, all almost everywhere measurable, is a centred
Gaussian. -/
theorem exists_gaussian_of_ae_tendsto [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hXm : ∀ n, AEMeasurable (X n) P) (hYm : AEMeasurable Y P)
    (hX : ∀ n, ∃ v : ℝ≥0, P.map (X n) = gaussianReal 0 v)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) :
    ∃ v : ℝ≥0, P.map Y = gaussianReal 0 v := by
  have hmk : ∀ n, X n =ᵐ[P] (hXm n).mk (X n) := fun n => (hXm n).ae_eq_mk
  have hmkY : Y =ᵐ[P] hYm.mk Y := hYm.ae_eq_mk
  have hall : ∀ᵐ ω ∂P, ∀ n, X n ω = (hXm n).mk (X n) ω := ae_all_iff.2 hmk
  obtain ⟨v, hv⟩ := LatticeProb.GaussianClosure.exists_map_eq_gaussianReal_of_tendsto_ae (P := P)
    (X := fun n => (hXm n).mk (X n)) (Y := hYm.mk Y) (fun n => (hXm n).measurable_mk) hYm.measurable_mk
    (fun n => by
      obtain ⟨v, hv⟩ := hX n
      exact ⟨v, by rw [Measure.map_congr (hmk n).symm]; exact hv⟩)
    (by
      filter_upwards [hae, hall, hmkY] with ω h1 h2 h3
      simpa only [← h2, ← h3] using h1)
  exact ⟨v, by rw [Measure.map_congr hmkY, hv]⟩

/-- A finite linear combination of values of a Brownian motion is a centred Gaussian. -/
theorem exists_gaussian_sum_brownian {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (c : ℕ → ℝ)
    (t : ℕ → ℝ≥0) (m : ℕ) :
    ∃ v : ℝ≥0, P.map (fun ω => ∑ k ∈ Finset.range m, c k * B (t k) ω) = gaussianReal 0 v := by
  have hG : IsGaussianProcess (fun k ω => c k • (B ∘ t) k ω) P :=
    (hB.isGaussianProcess.comp_right t).smul c
  have h := hG.hasGaussianLaw_fun_sum (I := Finset.range m)
  have hmean : ∫ ω, ∑ k ∈ Finset.range m, c k * B (t k) ω ∂P = 0 := by
    rw [integral_finsetSum _ (fun k _ => (hB.integrable_eval (t k)).const_mul (c k))]
    simp [integral_const_mul, hB.integral_eval]
  refine ⟨Var[fun ω => ∑ k ∈ Finset.range m, c k * B (t k) ω; P].toNNReal, ?_⟩
  have := h.map_eq_gaussianReal
  simp only [smul_eq_mul, Function.comp_apply] at this
  rw [this, hmean]

end Gauss

/-! ### Riemann sums of the Brownian motion against the radial weight -/

/-- The Brownian motion at the left end `⌊m t⌋ / m` of the grid cell of step `1 / m` containing `t`. -/
def stepBM (m : ℕ) (ω : ℕ → ℝ) (t : ℝ) : ℝ := swBMAt ((⌊(m : ℝ) * t⌋₊ : ℝ) / m) ω

theorem floor_eq_of_mem (m k : ℕ) (hm : 0 < m) {t : ℝ} (h1 : (k : ℝ) / m ≤ t)
    (h2 : t < ((k : ℝ) + 1) / m) : ⌊(m : ℝ) * t⌋₊ = k := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h0 : 0 ≤ (m : ℝ) * t :=
    mul_nonneg hm'.le (le_trans (by positivity) h1)
  rw [Nat.floor_eq_iff h0]
  rw [div_le_iff₀ hm'] at h1
  rw [lt_div_iff₀ hm'] at h2
  constructor <;> linarith

theorem stepBM_ae_eq (m k : ℕ) (hm : 0 < m) (ω : ℕ → ℝ) (w : ℝ → ℝ) :
    (fun t => stepBM m ω t * w t) =ᵐ[volume.restrict (Ι ((k : ℝ) / m) (((k : ℝ) + 1) / m))]
      (fun t => swBMAt ((k : ℝ) / m) ω * w t) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hab : (k : ℝ) / m ≤ ((k : ℝ) + 1) / m := by gcongr; linarith
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  have hne := (countable_singleton (((k : ℝ) + 1) / m)).ae_notMem (volume : Measure ℝ)
  filter_upwards [hne] with t hne ht
  rw [uIoc_of_le hab] at ht
  have h2 : t < ((k : ℝ) + 1) / m := lt_of_le_of_ne ht.2 (by simpa using hne)
  simp only [stepBM, floor_eq_of_mem m k hm ht.1.le h2]

theorem swBMAt_natDiv (k m : ℕ) (ω : ℕ → ℝ) :
    swBMAt ((k : ℝ) / m) ω = swBM ((k : ℝ≥0) / (m : ℝ≥0)) ω := by
  have : ((k : ℝ) / m) = (((k : ℝ≥0) / (m : ℝ≥0) : ℝ≥0) : ℝ) := by simp
  rw [this, swBMAt, Real.toNNReal_coe]

theorem integral_stepBM_eq_sum {f : ℂ → ℝ} (hfc : Continuous f) (m T : ℕ) (hm : 0 < m) (ω : ℕ → ℝ) :
    ∫ t in (0 : ℝ)..T, stepBM m ω t * envWeight f t =
      ∑ k ∈ Finset.range (m * T), (∫ s in ((k : ℝ) / m)..(((k : ℝ) + 1) / m), envWeight f s) *
        swBM ((k : ℝ≥0) / (m : ℝ≥0)) ω := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hw := continuous_envWeight hfc
  set a : ℕ → ℝ := fun k => (k : ℝ) / m with ha
  have ha1 : ∀ k : ℕ, a (k + 1) = ((k : ℝ) + 1) / m := fun k => by simp [ha]
  have hae : ∀ k : ℕ, (fun t => stepBM m ω t * envWeight f t) =ᵐ[volume.restrict (Ι (a k) (a (k + 1)))]
      (fun t => swBMAt ((k : ℝ) / m) ω * envWeight f t) := fun k => by
    rw [ha1]; exact stepBM_ae_eq m k hm ω (envWeight f)
  have hint : ∀ k < m * T, IntervalIntegrable (fun t => stepBM m ω t * envWeight f t) volume (a k) (a (k + 1)) :=
    fun k _ => ((continuous_const.mul hw).intervalIntegrable _ _).congr_ae (hae k).symm
  have hpiece : ∀ k : ℕ, ∫ t in a k..a (k + 1), stepBM m ω t * envWeight f t =
      (∫ s in a k..a (k + 1), envWeight f s) * swBM ((k : ℝ≥0) / (m : ℝ≥0)) ω := by
    intro k
    have h := hae k
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc] at h
    rw [intervalIntegral.integral_congr_ae h, intervalIntegral.integral_const_mul, swBMAt_natDiv, mul_comm]
  have h0 : a 0 = 0 := by simp [ha]
  have hn : a (m * T) = T := by simp [ha]; field_simp
  calc ∫ t in (0 : ℝ)..T, stepBM m ω t * envWeight f t
      = ∫ t in a 0..a (m * T), stepBM m ω t * envWeight f t := by rw [h0, hn]
    _ = ∑ k ∈ Finset.range (m * T), ∫ t in a k..a (k + 1), stepBM m ω t * envWeight f t :=
        (intervalIntegral.sum_integral_adjacent_intervals hint).symm
    _ = _ := Finset.sum_congr rfl fun k _ => by rw [hpiece k, ha1]

theorem tendsto_floor_div (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => (⌊(((n + 1 : ℕ) : ℝ)) * t⌋₊ : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 t) := by
  have hl : Tendsto (fun n : ℕ => t - 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds (fun n => ?_) (fun n => ?_)
  · have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have := Nat.lt_floor_add_one (((n + 1 : ℕ) : ℝ) * t)
    rw [le_div_iff₀ hn]
    push_cast at this hn ⊢
    have h3 : t * ((n : ℝ) + 1) - 1 ≤ ⌊((n : ℝ) + 1) * t⌋₊ := by nlinarith
    calc (t - 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = t * ((n : ℝ) + 1) - 1 := by field_simp
      _ ≤ _ := h3
  · have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hn]
    have := Nat.floor_le (mul_nonneg hn.le ht)
    linarith

theorem tendsto_integral_stepBM {f : ℂ → ℝ} (hfc : Continuous f) (hfk : HasCompactSupport f) (T : ℕ)
    (ω : ℕ → ℝ) (hc : Continuous fun t : ℝ => swBMAt t ω) :
    Tendsto (fun n : ℕ => ∫ t in (0 : ℝ)..T, stepBM (n + 1) ω t * envWeight f t) atTop
      (𝓝 (∫ t in (0 : ℝ)..T, swBMAt t ω * envWeight f t)) := by
  obtain ⟨F, hF⟩ := exists_abs_bound_of_hasCompactSupport hfc hfk
  have hw := continuous_envWeight hfc
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hc.continuousOn
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF 0)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, by positivity⟩)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M * F)
    (Eventually.of_forall fun n => ?_) ?_ intervalIntegrable_const ?_
  · have h1 : Measurable fun t : ℝ => (⌊(((n + 1 : ℕ) : ℝ)) * t⌋₊ : ℝ) / ((n + 1 : ℕ) : ℝ) := by fun_prop
    exact ((hc.measurable.comp h1).mul hw.measurable).aestronglyMeasurable
  · refine Eventually.of_forall fun n => Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le (by positivity)] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hmem : (⌊(((n + 1 : ℕ) : ℝ)) * t⌋₊ : ℝ) / ((n + 1 : ℕ) : ℝ) ∈ Icc (0 : ℝ) T := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hn]
      calc (⌊(((n + 1 : ℕ) : ℝ)) * t⌋₊ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * t := Nat.floor_le (by positivity)
        _ ≤ ((n + 1 : ℕ) : ℝ) * T := by gcongr; exact ht.2
        _ = _ := by ring
    rw [Real.norm_eq_abs, stepBM, abs_mul]
    have h1 : |swBMAt ((⌊(((n + 1 : ℕ) : ℝ)) * t⌋₊ : ℝ) / ((n + 1 : ℕ) : ℝ)) ω| ≤ M := by
      simpa using hM _ hmem
    have h2 : |envWeight f t| ≤ F :=
      (abs_envWeight_le hF t).trans (mul_le_of_le_one_right hF0 (Real.exp_le_one_iff.2 (by linarith)))
    exact mul_le_mul h1 h2 (abs_nonneg _) hM0
  · refine Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le (by positivity)] at ht
    exact (((hc.tendsto t).comp (tendsto_floor_div t ht.1.le)).mul_const _)

theorem aemeasurable_integral_swBM_weight {f : ℂ → ℝ} (hfc : Continuous f) (T : ℕ) :
    AEMeasurable (fun ω => ∫ t in (0 : ℝ)..T, swBMAt t ω * envWeight f t) stdP := by
  have hw := continuous_envWeight hfc
  have h0 := aemeasurable_swBMAt_shift 0
  have h1 : AEMeasurable (fun q : (ℕ → ℝ) × ℝ => swBMAt (q.2 + 0) q.1)
      (stdP.prod (volume.restrict (Ioc (0 : ℝ) T))) :=
    h0.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl))
  have h2 := (h1.mul (hw.measurable.comp measurable_snd).aemeasurable).aestronglyMeasurable.integral_prod_right'
  have h3 : (fun ω => ∫ t in (0 : ℝ)..T, swBMAt t ω * envWeight f t) =
      fun ω => ∫ t, (swBMAt (t + 0) ω * envWeight f t) ∂(volume.restrict (Ioc (0 : ℝ) T)) := by
    funext ω
    rw [intervalIntegral.integral_of_le (by positivity)]
    simp
  rw [h3]
  exact h2.aemeasurable

theorem exists_gaussian_integral_swBM_weight {f : ℂ → ℝ} (hfc : Continuous f) (hfk : HasCompactSupport f)
    (T : ℕ) :
    ∃ v : ℝ≥0, stdP.map (fun ω => ∫ t in (0 : ℝ)..T, swBMAt t ω * envWeight f t) = gaussianReal 0 v := by
  have hpre := isBrownianReal_swBM.toIsPreBrownianReal
  have hsum : ∀ n : ℕ, (fun ω => ∫ t in (0 : ℝ)..T, stepBM (n + 1) ω t * envWeight f t) =
      fun ω => ∑ k ∈ Finset.range ((n + 1) * T),
        (∫ s in ((k : ℝ) / ((n + 1 : ℕ) : ℝ))..(((k : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)), envWeight f s) *
          swBM ((k : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)) ω :=
    fun n => funext fun ω => integral_stepBM_eq_sum hfc (n + 1) T (Nat.succ_pos n) ω
  refine exists_gaussian_of_ae_tendsto
    (X := fun n ω => ∫ t in (0 : ℝ)..T, stepBM (n + 1) ω t * envWeight f t) (fun n => ?_)
    (aemeasurable_integral_swBM_weight hfc T) (fun n => ?_) ?_
  · rw [hsum n]
    exact Finset.aemeasurable_fun_sum _ fun k _ => (hpre.aemeasurable _).const_mul _
  · rw [hsum n]
    exact exists_gaussian_sum_brownian hpre
      (fun k => ∫ s in ((k : ℝ) / ((n + 1 : ℕ) : ℝ))..(((k : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)), envWeight f s)
      (fun k => (k : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)) ((n + 1) * T)
  · filter_upwards [continuous_swBMAt_ae] with ω hc
    exact tendsto_integral_stepBM hfc hfk T ω hc

theorem ae_integrableOn_swBM_weight {f : ℂ → ℝ} (hfc : Continuous f) (hfk : HasCompactSupport f) :
    ∀ᵐ ω ∂stdP, IntegrableOn (fun t => swBMAt t ω * envWeight f t) (Ioi (0 : ℝ)) := by
  obtain ⟨F, hF⟩ := exists_abs_bound_of_hasCompactSupport hfc hfk
  have hS : ({0} : Set ℝ).Countable := countable_singleton 0
  have hS0 : ∀ Δ ∈ ({0} : Set ℝ), 0 ≤ Δ ∧ Δ ≤ 0 := fun Δ h => by
    rw [mem_singleton_iff.1 h]; exact ⟨le_rfl, le_rfl⟩
  filter_upwards [continuous_swBMAt_ae, ae_envVMom_lt_top hfc hF 1 0 0 le_rfl hS hS0,
    ae_envVMom_lt_top hfc hF (-1) 0 0 le_rfl hS hS0] with ω hc h1 h2
  have := integrableOn_envPhi hfc 1 0 0 ω hc (mem_singleton 0) h1 h2
  refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp [envPhi]

theorem aemeasurable_integral_Ioi_swBM_weight {f : ℂ → ℝ} (hfc : Continuous f) :
    AEMeasurable (fun ω => ∫ t in Ioi (0 : ℝ), swBMAt t ω * envWeight f t) stdP := by
  have hw := continuous_envWeight hfc
  have h0 := aemeasurable_swBMAt_shift 0
  have h2 := (h0.mul (hw.measurable.comp measurable_snd).aemeasurable).aestronglyMeasurable.integral_prod_right'
  simpa only [add_zero, Pi.mul_apply, Function.comp_apply] using h2.aemeasurable

/-- `∫₀^∞ B_t f(e^{-t}) e^{-2t} dt` is a centred Gaussian. -/
theorem exists_gaussian_integral_Ioi {f : ℂ → ℝ} (hfc : Continuous f) (hfk : HasCompactSupport f) :
    ∃ v : ℝ≥0, stdP.map (fun ω => ∫ t in Ioi (0 : ℝ), swBMAt t ω * envWeight f t) = gaussianReal 0 v := by
  refine exists_gaussian_of_ae_tendsto (X := fun (T : ℕ) ω => ∫ t in (0 : ℝ)..T, swBMAt t ω * envWeight f t)
    (fun T => aemeasurable_integral_swBM_weight hfc T) (aemeasurable_integral_Ioi_swBM_weight hfc)
    (fun T => exists_gaussian_integral_swBM_weight hfc hfk T) ?_
  filter_upwards [ae_integrableOn_swBM_weight hfc hfk] with ω hω
  exact intervalIntegral_tendsto_integral_Ioi 0 hω tendsto_natCast_atTop_atTop

/-! ### Second moments -/

theorem integral_sq_gaussianReal (v : ℝ≥0) : ∫ x, x ^ 2 ∂gaussianReal 0 v = v := by
  have h := variance_eq_sub (μ := gaussianReal 0 v) (X := id) (memLp_id_gaussianReal 2)
  rw [variance_id_gaussianReal] at h
  simpa [integral_id_gaussianReal] using h.symm

theorem memLp_swBMAt (t : ℝ) : MemLp (swBMAt t) 2 stdP :=
  (isBrownianReal_swBM.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval t.toNNReal).memLp_two

theorem integral_swBMAt_sq {t : ℝ} (ht : 0 < t) : ∫ ω, swBMAt t ω ^ 2 ∂stdP = t := by
  have h := (isBrownianReal_swBM.toIsPreBrownianReal.hasLaw_eval t.toNNReal).integral_comp
    (f := fun x => x ^ 2) (by fun_prop)
  simp only [Function.comp_apply] at h
  rw [integral_sq_gaussianReal] at h
  have h2 : ∫ ω, swBMAt t ω ^ 2 ∂stdP = ∫ ω, swBM t.toNNReal ω ^ 2 ∂stdP := rfl
  rw [h2, h, Real.coe_toNNReal _ ht.le]

theorem integral_swBMAt_mul {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ∫ ω, swBMAt s ω * swBMAt t ω ∂stdP = min s t := by
  have hpre := isBrownianReal_swBM.toIsPreBrownianReal
  have h : cov[swBMAt s, swBMAt t; stdP] = ((min s.toNNReal t.toNNReal : ℝ≥0) : ℝ) :=
    hpre.covariance_eval s.toNNReal t.toNNReal
  rw [covariance_eq_sub (memLp_swBMAt s) (memLp_swBMAt t)] at h
  have h1 : ∫ ω, swBMAt s ω ∂stdP = 0 := hpre.integral_eval s.toNNReal
  have h2 : ∫ ω, swBMAt t ω ∂stdP = 0 := hpre.integral_eval t.toNNReal
  simp only [Pi.mul_apply] at h
  rw [h1, h2] at h
  have h3 : ((min s.toNNReal t.toNNReal : ℝ≥0) : ℝ) = min s t := by
    rw [NNReal.coe_min, Real.coe_toNNReal _ hs.le, Real.coe_toNNReal _ ht.le]
  rw [← h3]
  simpa using h

theorem lintegral_enorm_mul_le {A B : (ℕ → ℝ) → ℝ} (hA : MemLp A 2 stdP) (hB : MemLp B 2 stdP) :
    ∫⁻ ω, ‖A ω * B ω‖ₑ ∂stdP ≤
      ENNReal.ofReal ((∫ ω, A ω ^ 2 ∂stdP + ∫ ω, B ω ^ 2 ∂stdP) / 2) := by
  have hAB : Integrable (fun ω => A ω * B ω) stdP := hA.integrable_mul hB
  have hA2 : Integrable (fun ω => A ω ^ 2) stdP := hA.integrable_sq
  have hB2 : Integrable (fun ω => B ω ^ 2) stdP := hB.integrable_sq
  rw [← ofReal_integral_norm_eq_lintegral_enorm hAB]
  refine ENNReal.ofReal_le_ofReal ?_
  have : ∫ ω, ‖A ω * B ω‖ ∂stdP ≤ ∫ ω, (A ω ^ 2 + B ω ^ 2) / 2 ∂stdP :=
    integral_mono hAB.norm ((hA2.add hB2).div_const 2) fun ω => by
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [sq_nonneg (|A ω| - |B ω|), sq_abs (A ω), sq_abs (B ω)]
  rwa [integral_div, integral_add hA2 hB2] at this

/-- **Fubini for `E[H · ∫₀^∞ B_t w(t) dt]`**: if `H` is a.e. measurable and `E|H B_t| ≤ K (1 + t)`, then
`E[H ∫ B_t w(t) dt] = ∫ E[H B_t] w(t) dt`. -/
theorem integral_mul_integral_swBM {f : ℂ → ℝ} (hfc : Continuous f) (hfk : HasCompactSupport f)
    (H : (ℕ → ℝ) → ℝ) (hH : AEMeasurable H stdP) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ t : ℝ, 0 < t → ∫⁻ ω, ‖H ω * swBMAt t ω‖ₑ ∂stdP ≤ ENNReal.ofReal (K * (1 + t))) :
    ∫ ω, H ω * (∫ t in Ioi (0 : ℝ), swBMAt t ω * envWeight f t) ∂stdP =
      ∫ t in Ioi (0 : ℝ), (∫ ω, H ω * swBMAt t ω ∂stdP) * envWeight f t := by
  obtain ⟨F, hF⟩ := exists_abs_bound_of_hasCompactSupport hfc hfk
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF 0)
  have hw := continuous_envWeight hfc
  have h0 := aemeasurable_swBMAt_shift 0
  have h1 : AEMeasurable (fun q : (ℕ → ℝ) × ℝ => H q.1) (stdP.prod (volume.restrict (Ioi (0 : ℝ)))) :=
    hH.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hmeas : AEMeasurable (fun q : (ℕ → ℝ) × ℝ => H q.1 * swBMAt q.2 q.1 * envWeight f q.2)
      (stdP.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    simp only [add_zero] at h0
    exact (h1.mul h0).mul (hw.measurable.comp measurable_snd).aemeasurable
  have hint : Integrable (fun q : (ℕ → ℝ) × ℝ => H q.1 * swBMAt q.2 q.1 * envWeight f q.2)
      (stdP.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod_symm _ hmeas.enorm]
    have hpt : ∀ t ∈ Ioi (0 : ℝ), ∫⁻ ω, ‖H ω * swBMAt t ω * envWeight f t‖ₑ ∂stdP ≤
        ENNReal.ofReal (K * F * Real.exp (-t)) := by
      intro t ht
      have ht0 : 0 < t := ht
      simp only [enorm_mul]
      rw [lintegral_mul_const' _ _ (by simp)]
      calc (∫⁻ ω, ‖H ω‖ₑ * ‖swBMAt t ω‖ₑ ∂stdP) * ‖envWeight f t‖ₑ
          ≤ ENNReal.ofReal (K * (1 + t)) * ENNReal.ofReal (F * Real.exp (-2 * t)) := by
            refine mul_le_mul (by simpa only [enorm_mul] using hK t ht0) ?_ zero_le zero_le
            rw [Real.enorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal (abs_envWeight_le hF t)
        _ = ENNReal.ofReal (K * (1 + t) * (F * Real.exp (-2 * t))) :=
            (ENNReal.ofReal_mul (by positivity)).symm
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : (1 + t) * Real.exp (-2 * t) ≤ Real.exp (-t) := by
              have := Real.add_one_le_exp t
              have e : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
                rw [← Real.exp_add]; congr 1; ring
              have e2 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
              nlinarith [Real.exp_pos (-t)]
            nlinarith [mul_nonneg hK0 hF0]
    calc ∫⁻ t in Ioi (0 : ℝ), ∫⁻ ω, ‖H ω * swBMAt t ω * envWeight f t‖ₑ ∂stdP
        ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (K * F * Real.exp (-t)) :=
          setLIntegral_mono' measurableSet_Ioi hpt
      _ = ENNReal.ofReal (K * F) * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun t => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ < ⊤ := by
          rw [lintegral_ofReal_exp_neg_Ioi_zero, mul_one]
          exact ENNReal.ofReal_lt_top
  have hswap := integral_integral_swap (μ := stdP) (ν := volume.restrict (Ioi (0 : ℝ)))
    (f := fun ω t => H ω * swBMAt t ω * envWeight f t) hint
  calc ∫ ω, H ω * (∫ t in Ioi (0 : ℝ), swBMAt t ω * envWeight f t) ∂stdP
      = ∫ ω, (∫ t in Ioi (0 : ℝ), H ω * swBMAt t ω * envWeight f t) ∂stdP := by
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        simp only [mul_assoc]
        rw [integral_const_mul]
    _ = ∫ t in Ioi (0 : ℝ), ∫ ω, H ω * swBMAt t ω * envWeight f t ∂stdP := hswap
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        exact integral_mul_const _ _

/-- `E[B_s ∫₀^∞ B_t w(t) dt] = ∫₀^∞ min(s, t) w(t) dt`. -/
theorem integral_swBMAt_mul_integral {f : ℂ → ℝ} (hfc : Continuous f) (hfk : HasCompactSupport f) {s : ℝ}
    (hs : 0 < s) :
    ∫ ω, swBMAt s ω * (∫ t in Ioi (0 : ℝ), swBMAt t ω * envWeight f t) ∂stdP =
      ∫ t in Ioi (0 : ℝ), min s t * envWeight f t := by
  have hb : ∀ t : ℝ, 0 < t →
      ∫⁻ ω, ‖swBMAt s ω * swBMAt t ω‖ₑ ∂stdP ≤ ENNReal.ofReal ((1 + s) * (1 + t)) := by
    intro t ht
    refine (lintegral_enorm_mul_le (memLp_swBMAt s) (memLp_swBMAt t)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [integral_swBMAt_sq hs, integral_swBMAt_sq ht]
    nlinarith
  rw [integral_mul_integral_swBM hfc hfk (swBMAt s) (memLp_swBMAt s).aestronglyMeasurable.aemeasurable
    (1 + s) (by positivity) hb]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [integral_swBMAt_mul hs ht]

/-- The variance of `∫₀^∞ B_t w(t) dt`: it is a centred Gaussian whose variance is the double integral
`∫∫ min(s, t) w(s) w(t) ds dt`. -/
theorem exists_gaussian_variance_integral {f : ℂ → ℝ} (hfc : Continuous f) (hfk : HasCompactSupport f) :
    ∃ v : ℝ≥0, stdP.map (fun ω => ∫ t in Ioi (0 : ℝ), swBMAt t ω * envWeight f t) = gaussianReal 0 v ∧
      (v : ℝ) = ∫ t in Ioi (0 : ℝ), (∫ s in Ioi (0 : ℝ), min t s * envWeight f s) * envWeight f t := by
  obtain ⟨v, hv⟩ := exists_gaussian_integral_Ioi hfc hfk
  refine ⟨v, hv, ?_⟩
  set Y : (ℕ → ℝ) → ℝ := fun ω => ∫ t in Ioi (0 : ℝ), swBMAt t ω * envWeight f t with hY
  have hYm : AEMeasurable Y stdP := aemeasurable_integral_Ioi_swBM_weight hfc
  have hid : MemLp (id : ℝ → ℝ) 2 (stdP.map Y) := by
    rw [hv]; exact memLp_id_gaussianReal 2
  have hY2 : MemLp Y 2 stdP := (memLp_map_measure_iff hid.aestronglyMeasurable hYm).1 hid
  have hsq : ∫ ω, Y ω ^ 2 ∂stdP = v := by
    have := integral_map (μ := stdP) (φ := Y) (f := fun x : ℝ => x ^ 2) hYm
      (by fun_prop : Continuous fun x : ℝ => x ^ 2).aestronglyMeasurable
    rw [hv, integral_sq_gaussianReal] at this
    exact this.symm
  have hb : ∀ t : ℝ, 0 < t →
      ∫⁻ ω, ‖Y ω * swBMAt t ω‖ₑ ∂stdP ≤ ENNReal.ofReal (((v : ℝ) + 1) * (1 + t)) := by
    intro t ht
    refine (lintegral_enorm_mul_le hY2 (memLp_swBMAt t)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hsq, integral_swBMAt_sq ht]
    have := v.2
    nlinarith
  have hmain := integral_mul_integral_swBM hfc hfk Y hYm ((v : ℝ) + 1) (by positivity) hb
  have h1 : (v : ℝ) = ∫ ω, Y ω * Y ω ∂stdP := by
    rw [← hsq]; exact integral_congr_ae (Eventually.of_forall fun ω => sq (Y ω))
  rw [h1]
  refine hmain.trans (setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_)
  congr 1
  calc ∫ ω, Y ω * swBMAt t ω ∂stdP = ∫ ω, swBMAt t ω * Y ω ∂stdP :=
        integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
    _ = _ := integral_swBMAt_mul_integral hfc hfk ht

/-! ### The substitution `x = e^{-t}` -/

/-- `∫₀^∞ e^{-t} G(e^{-t}) dt = ∫₀^1 G(x) dx`. -/
theorem integral_Ioi_exp_neg_mul_comp (G : ℝ → ℝ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-t) * G (Real.exp (-t)) = ∫ x in (0 : ℝ)..1, G x := by
  have himg : (fun t : ℝ => Real.exp (-t)) '' Ioi 0 = Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨Real.exp_pos _, by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by simpa using ht)⟩
    · rintro ⟨hx0, hx1⟩
      refine ⟨-Real.log x, ?_, by simp [Real.exp_log hx0]⟩
      simpa using Real.log_neg hx0 hx1
  have h := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ)) measurableSet_Ioi
    (f := fun t : ℝ => Real.exp (-t)) (f' := fun t => -Real.exp (-t))
    (fun t _ => by
      convert (hasDerivAt_neg t).exp.hasDerivWithinAt (s := Ioi (0 : ℝ)) using 1
      ring)
    (fun a _ b _ hab => neg_injective (Real.exp_injective hab)) G
  rw [himg] at h
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, h]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp [abs_of_pos (Real.exp_pos _)]

/-- The substitution `x = e^{-t}` in a weighted integral against the radial weight. -/
theorem integral_Ioi_mul_envWeight (f : ℂ → ℝ) (φ : ℝ → ℝ) :
    ∫ t in Ioi (0 : ℝ), φ t * envWeight f t =
      ∫ x in (0 : ℝ)..1, φ (-Real.log x) * f (x : ℂ) * x := by
  rw [← integral_Ioi_exp_neg_mul_comp (fun x => φ (-Real.log x) * f (x : ℂ) * x)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [envWeight, Real.log_exp, neg_neg]
  have : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [this]
  ring

/-! ### The variance is `-C / (4π²)` -/

theorem min_neg_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    min (-Real.log x) (-Real.log y) = -Real.log (max x y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_right (neg_le_neg (Real.log_le_log hx h))]
  · rw [max_eq_left h, min_eq_left (neg_le_neg (Real.log_le_log hy h))]

/-- `4π² ∬ min(s, t) w(s) w(t) ds dt = -C`, `C` the constant of Sheffield–Wang (2016), (3.4). -/
theorem four_pi_sq_mul_double_integral (f : ℂ → ℝ) :
    4 * π ^ 2 * ∫ t in Ioi (0 : ℝ), (∫ s in Ioi (0 : ℝ), min t s * envWeight f s) * envWeight f t =
      -LQGMeasureChart.mollConst f := by
  rw [integral_Ioi_mul_envWeight f (fun t => ∫ s in Ioi (0 : ℝ), min t s * envWeight f s)]
  have h1 : ∀ x : ℝ, (∫ s in Ioi (0 : ℝ), min (-Real.log x) s * envWeight f s) =
      ∫ y in (0 : ℝ)..1, min (-Real.log x) (-Real.log y) * f (y : ℂ) * y :=
    fun x => integral_Ioi_mul_envWeight f (fun s => min (-Real.log x) s)
  simp only [h1]
  have h2 : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      (∫ y in (0 : ℝ)..1, min (-Real.log x) (-Real.log y) * f (y : ℂ) * y) * f (x : ℂ) * x =
        -(∫ y in (0 : ℝ)..1, Real.log (max x y) * f (x : ℂ) * f (y : ℂ) * x * y) := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    by_cases hx0 : x = 0
    · subst hx0; simp
    have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    have hin : ∫ y in (0 : ℝ)..1, min (-Real.log x) (-Real.log y) * f (y : ℂ) * y =
        ∫ y in (0 : ℝ)..1, -Real.log (max x y) * f (y : ℂ) * y := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le zero_le_one] at hy
      rcases eq_or_lt_of_le hy.1 with h | h
      · rw [← h]; simp
      · simp only [min_neg_log hxpos h]
    rw [hin, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y _ => ?_
    ring
  rw [intervalIntegral.integral_congr h2, intervalIntegral.integral_neg]
  unfold LQGMeasureChart.mollConst
  ring

/-! ### The mean of the exponential: `envNum γ f = e^{-γ² C / 2}` -/

/-- **The numerator constant of the envelope bounds**: for a continuous compactly supported `f`,
`E exp(2πγ ∫₀^∞ B_t f(e^{-t}) e^{-2t} dt) = exp(-γ² C / 2)`, `C` the constant of Sheffield–Wang (2016), (3.4). -/
theorem envNum_eq_exp {f : ℂ → ℝ} (hfc : Continuous f) (hfk : HasCompactSupport f) (γ : ℝ) :
    envNum γ f = ENNReal.ofReal (Real.exp (-(γ ^ 2 * LQGMeasureChart.mollConst f) / 2)) := by
  obtain ⟨v, hv, hvv⟩ := exists_gaussian_variance_integral hfc hfk
  have hv4 : 4 * π ^ 2 * (v : ℝ) = -LQGMeasureChart.mollConst f := by
    rw [hvv]; exact four_pi_sq_mul_double_integral f
  have hYm := aemeasurable_integral_Ioi_swBM_weight hfc (f := f)
  have hmgf : ∫ x, Real.exp (2 * π * γ * x) ∂gaussianReal 0 v = Real.exp (v * (2 * π * γ) ^ 2 / 2) := by
    have := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := v)) (2 * π * γ)
    simpa [mgf] using this
  have hmeas : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (2 * π * γ * x)) := by fun_prop
  calc envNum γ f
      = ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * π * γ * ∫ t in Ioi (0 : ℝ), swBMAt t ω * envWeight f t))
          ∂stdP := rfl
    _ = ∫⁻ x, ENNReal.ofReal (Real.exp (2 * π * γ * x)) ∂(stdP.map fun ω =>
          ∫ t in Ioi (0 : ℝ), swBMAt t ω * envWeight f t) :=
        (lintegral_map' hmeas.aemeasurable hYm).symm
    _ = ∫⁻ x, ENNReal.ofReal (Real.exp (2 * π * γ * x)) ∂gaussianReal 0 v := by rw [hv]
    _ = ENNReal.ofReal (∫ x, Real.exp (2 * π * γ * x) ∂gaussianReal 0 v) :=
        (ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal (2 * π * γ))
          (Eventually.of_forall fun x => (Real.exp_pos _).le)).symm
    _ = _ := by
        rw [hmgf]
        congr 2
        nlinarith [hv4]

/-- The envelope constant is the ratio of `exp(-γ² C / 2)` and the mean of the window functional. -/
theorem envConst_eq_exp_div {f : ℂ → ℝ} (hfc : Continuous f) (hfk : HasCompactSupport f) (γ : ℝ) (N : ℕ)
    (b : Bool) :
    envConst γ f N b = Real.exp (-(γ ^ 2 * LQGMeasureChart.mollConst f) / 2) / (envDen γ f N b).toReal := by
  rw [envConst, ENNReal.toReal_div, envNum_eq_exp hfc hfk, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- **Positivity of the envelope constants for a mollifier.** -/
theorem envConst_pos_of_isMollifier {γ : ℝ} {f : ℂ → ℝ} (hf : LQGMeasureChart.IsMollifier f) (N : ℕ)
    (b : Bool) : 0 < envConst γ f N b :=
  envConst_pos hf.contDiff.continuous hf.hasCompactSupport N b

/-- **The envelope constants of a mollifier tend to `1`** as the window shrinks. -/
theorem tendsto_envConst_of_isMollifier {γ : ℝ} {f : ℂ → ℝ} (hf : LQGMeasureChart.IsMollifier f)
    (b : Bool) : Tendsto (fun N : ℕ => envConst γ f N b) atTop (𝓝 1) :=
  tendsto_envConst hf.contDiff.continuous hf.hasCompactSupport b

end SheffieldWang
end MatedCRT
