import MatedCRT.FirstPass.Derived.SheffieldWangConstantsMoment

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Riemann sums of a path against the radial weight

For a path `y : ℝ → ℝ`, a continuous compactly supported `f` and `w(t) = f(e^{-t}) e^{-2t}`
(`envWeight`), the functional of Sheffield–Wang (2016), p. 10,
`radialInt γ f y Δ = 2πγ ∫₀^∞ (y(t + Δ) − γΔ/2) w(t) dt`
is the limit of explicit Riemann sums which only involve the values of `y` at the rational times
`k/m + Δ`: first the mesh `1/m` tends to `0` (`tendsto_radialApprox`), then the horizon `T` tends to `∞`
(`tendsto_radialApprox_horizon`). The second limit needs a good path: `y` continuous and
`y(u) e^{-2u}` integrable on `(0, ∞)`, which holds almost surely for Brownian motion.

* `rsum`, `integral_step_eq_rsum`: the integral of a step function is a Riemann sum.
* `tendsto_integral_step`: for continuous `g`, the step integrals converge.
* `GoodPath`, `integrableOn_path_shift`: shifts of good paths against the weight are integrable.
* `radialInt`, `radialApprox`: the functional and its Riemann sums.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function Real
open scoped Topology NNReal ENNReal Interval

namespace MatedCRT
namespace SheffieldWang

/-- The Riemann sum of `g` against the weight with mesh `1/m` and horizon `T`. -/
def rsum (f : ℂ → ℝ) (m T : ℕ) (g : ℝ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m * T),
    (∫ s in ((k : ℝ) / m)..(((k : ℝ) + 1) / m), envWeight f s) * g ((k : ℝ) / m)

theorem step_ae_eq (m k : ℕ) (hm : 0 < m) (g w : ℝ → ℝ) :
    (fun t => g ((⌊(m : ℝ) * t⌋₊ : ℝ) / m) * w t) =ᵐ[volume.restrict (Ι ((k : ℝ) / m) (((k : ℝ) + 1) / m))]
      (fun t => g ((k : ℝ) / m) * w t) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hab : (k : ℝ) / m ≤ ((k : ℝ) + 1) / m := by gcongr; linarith
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  have hne := (countable_singleton (((k : ℝ) + 1) / m)).ae_notMem (volume : Measure ℝ)
  filter_upwards [hne] with t hne ht
  rw [uIoc_of_le hab] at ht
  have h2 : t < ((k : ℝ) + 1) / m := lt_of_le_of_ne ht.2 (by simpa using hne)
  simp only [floor_eq_of_mem m k hm ht.1.le h2]

/-- The integral of the step function `g(⌊m t⌋/m)` against the weight is the Riemann sum. -/
theorem integral_step_eq_rsum {f : ℂ → ℝ} (hfc : Continuous f) (m T : ℕ) (hm : 0 < m) (g : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..T, g ((⌊(m : ℝ) * t⌋₊ : ℝ) / m) * envWeight f t = rsum f m T g := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hw := continuous_envWeight hfc
  set a : ℕ → ℝ := fun k => (k : ℝ) / m with ha
  have ha1 : ∀ k : ℕ, a (k + 1) = ((k : ℝ) + 1) / m := fun k => by simp [ha]
  have hae : ∀ k : ℕ, (fun t => g ((⌊(m : ℝ) * t⌋₊ : ℝ) / m) * envWeight f t) =ᵐ[volume.restrict (Ι (a k) (a (k + 1)))]
      (fun t => g ((k : ℝ) / m) * envWeight f t) := fun k => by
    rw [ha1]; exact step_ae_eq m k hm g (envWeight f)
  have hint : ∀ k < m * T, IntervalIntegrable (fun t => g ((⌊(m : ℝ) * t⌋₊ : ℝ) / m) * envWeight f t) volume
      (a k) (a (k + 1)) :=
    fun k _ => ((continuous_const.mul hw).intervalIntegrable _ _).congr_ae (hae k).symm
  have hpiece : ∀ k : ℕ, ∫ t in a k..a (k + 1), g ((⌊(m : ℝ) * t⌋₊ : ℝ) / m) * envWeight f t =
      (∫ s in a k..a (k + 1), envWeight f s) * g ((k : ℝ) / m) := by
    intro k
    have h := hae k
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc] at h
    rw [intervalIntegral.integral_congr_ae h, intervalIntegral.integral_const_mul, mul_comm]
  have h0 : a 0 = 0 := by simp [ha]
  have hn : a (m * T) = T := by simp [ha]; field_simp
  calc ∫ t in (0 : ℝ)..T, g ((⌊(m : ℝ) * t⌋₊ : ℝ) / m) * envWeight f t
      = ∫ t in a 0..a (m * T), g ((⌊(m : ℝ) * t⌋₊ : ℝ) / m) * envWeight f t := by rw [h0, hn]
    _ = ∑ k ∈ Finset.range (m * T), ∫ t in a k..a (k + 1), g ((⌊(m : ℝ) * t⌋₊ : ℝ) / m) * envWeight f t :=
        (intervalIntegral.sum_integral_adjacent_intervals hint).symm
    _ = _ := Finset.sum_congr rfl fun k _ => by rw [hpiece k, ha1]

/-- For continuous `g`, the step integrals `∫₀^T g(⌊m t⌋/m) w(t) dt` converge as the mesh tends to `0`. -/
theorem tendsto_integral_step {f : ℂ → ℝ} (hfc : Continuous f) (hfk : HasCompactSupport f) (T : ℕ)
    {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun n : ℕ => ∫ t in (0 : ℝ)..T, g ((⌊(((n + 1 : ℕ) : ℝ)) * t⌋₊ : ℝ) / ((n + 1 : ℕ) : ℝ)) *
      envWeight f t) atTop (𝓝 (∫ t in (0 : ℝ)..T, g t * envWeight f t)) := by
  obtain ⟨F, hF⟩ := exists_abs_bound_of_hasCompactSupport hfc hfk
  have hw := continuous_envWeight hfc
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hg.continuousOn
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF 0)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, by positivity⟩)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M * F)
    (Eventually.of_forall fun n => ?_) ?_ intervalIntegrable_const ?_
  · have h1 : Measurable fun t : ℝ => (⌊(((n + 1 : ℕ) : ℝ)) * t⌋₊ : ℝ) / ((n + 1 : ℕ) : ℝ) := by fun_prop
    exact ((hg.measurable.comp h1).mul hw.measurable).aestronglyMeasurable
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
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |g ((⌊(((n + 1 : ℕ) : ℝ)) * t⌋₊ : ℝ) / ((n + 1 : ℕ) : ℝ))| ≤ M := by
      simpa using hM _ hmem
    have h2 : |envWeight f t| ≤ F :=
      (abs_envWeight_le hF t).trans (mul_le_of_le_one_right hF0 (Real.exp_le_one_iff.2 (by linarith)))
    exact mul_le_mul h1 h2 (abs_nonneg _) hM0
  · refine Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le (by positivity)] at ht
    exact (((hg.tendsto t).comp (tendsto_floor_div t ht.1.le)).mul_const _)

/-- A path `y` is good if it is continuous and `y(u) e^{-2u}` is integrable on `(0, ∞)`. -/
def GoodPath (y : ℝ → ℝ) : Prop :=
  Continuous y ∧ IntegrableOn (fun u => y u * Real.exp (-2 * u)) (Ioi (0 : ℝ))

theorem integrableOn_envWeight {f : ℂ → ℝ} (hfc : Continuous f) (hfk : HasCompactSupport f) :
    IntegrableOn (envWeight f) (Ioi (0 : ℝ)) := by
  obtain ⟨F, hF⟩ := exists_abs_bound_of_hasCompactSupport hfc hfk
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 (b := 2) two_pos).const_mul F)
    (continuous_envWeight hfc).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs]
  exact abs_envWeight_le hF t

/-- Shifts of a good path against the weight are integrable. -/
theorem integrableOn_path_shift {f : ℂ → ℝ} (hfc : Continuous f) (hfk : HasCompactSupport f) {y : ℝ → ℝ}
    (hy : GoodPath y) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    IntegrableOn (fun t => y (t + Δ) * envWeight f t) (Ioi (0 : ℝ)) := by
  obtain ⟨F, hF⟩ := exists_abs_bound_of_hasCompactSupport hfc hfk
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF 0)
  have h1 : IntegrableOn (fun u => y u * Real.exp (-2 * u)) (Ioi Δ) := hy.2.mono_set (Ioi_subset_Ioi hΔ)
  have h2 : IntegrableOn (fun t => y (t + Δ) * Real.exp (-2 * (t + Δ))) (Ioi (0 : ℝ)) := by
    have := ((measurePreserving_add_right (volume : Measure ℝ) Δ).integrableOn_comp_preimage
      (MeasurableEquiv.addRight Δ).measurableEmbedding (f := fun u => y u * Real.exp (-2 * u))
      (s := Ioi Δ)).2 h1
    simpa [Function.comp_def, preimage_add_const_Ioi] using this
  have h3 := (h2.const_mul (Real.exp (2 * Δ))).norm.const_mul F
  refine Integrable.mono' h3 ((hy.1.comp (continuous_id.add continuous_const)).mul
    (continuous_envWeight hfc)).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have e : Real.exp (2 * Δ) * Real.exp (-2 * (t + Δ)) = Real.exp (-2 * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have : F * ‖Real.exp (2 * Δ) * (y (t + Δ) * Real.exp (-2 * (t + Δ)))‖ = F * (|y (t + Δ)| * Real.exp (-2 * t)) := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), ← e]
    ring
  rw [this]
  calc |y (t + Δ)| * |envWeight f t| ≤ |y (t + Δ)| * (F * Real.exp (-2 * t)) :=
        mul_le_mul_of_nonneg_left (abs_envWeight_le hF t) (abs_nonneg _)
    _ = _ := by ring

/-- The functional `2πγ ∫₀^∞ (y(t + Δ) − γΔ/2) w(t) dt` of a path. -/
def radialInt (γ : ℝ) (f : ℂ → ℝ) (y : ℝ → ℝ) (Δ : ℝ) : ℝ :=
  2 * π * γ * ∫ t in Ioi (0 : ℝ), (y (t + Δ) - γ * Δ / 2) * envWeight f t

/-- The Riemann sums of `radialInt`, which only involve the values of `y` at the times `k/m + Δ`. -/
def radialApprox (γ : ℝ) (f : ℂ → ℝ) (y : ℝ → ℝ) (Δ : ℝ) (m T : ℕ) : ℝ :=
  2 * π * γ * (rsum f m T (fun t => y (t + Δ)) - γ * Δ / 2 * ∫ t in (0 : ℝ)..T, envWeight f t)

/-- As the mesh tends to `0`, the Riemann sums converge to the integral over `[0, T]`. -/
theorem tendsto_radialApprox {f : ℂ → ℝ} (hfc : Continuous f) (hfk : HasCompactSupport f) {y : ℝ → ℝ}
    (hy : Continuous y) (γ Δ : ℝ) (T : ℕ) :
    Tendsto (fun n : ℕ => radialApprox γ f y Δ (n + 1) T) atTop
      (𝓝 (2 * π * γ * ∫ t in (0 : ℝ)..T, (y (t + Δ) - γ * Δ / 2) * envWeight f t)) := by
  have hw := continuous_envWeight hfc
  have hg : Continuous fun t => y (t + Δ) := hy.comp (continuous_id.add continuous_const)
  have h1 := tendsto_integral_step hfc hfk T hg
  have e : ∀ n : ℕ, radialApprox γ f y Δ (n + 1) T = 2 * π * γ *
      ((∫ t in (0 : ℝ)..T, (fun t => y (t + Δ)) ((⌊(((n + 1 : ℕ) : ℝ)) * t⌋₊ : ℝ) / ((n + 1 : ℕ) : ℝ)) *
        envWeight f t) - γ * Δ / 2 * ∫ t in (0 : ℝ)..T, envWeight f t) := by
    intro n
    unfold radialApprox
    rw [← integral_step_eq_rsum hfc (n + 1) T (Nat.succ_pos n) (fun t => y (t + Δ))]
  simp_rw [e]
  have h2 : ∫ t in (0 : ℝ)..T, (y (t + Δ) - γ * Δ / 2) * envWeight f t =
      (∫ t in (0 : ℝ)..T, y (t + Δ) * envWeight f t) - γ * Δ / 2 * ∫ t in (0 : ℝ)..T, envWeight f t := by
    simp_rw [sub_mul]
    have hi1 : IntervalIntegrable (fun t => y (t + Δ) * envWeight f t) volume 0 T :=
      (hg.mul hw).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t => γ * Δ / 2 * envWeight f t) volume 0 T :=
      (continuous_const.mul hw).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
  rw [h2]
  exact (h1.sub_const _).const_mul _

/-- As the horizon tends to `∞`, the integral over `[0, T]` converges to `radialInt`, for a good path. -/
theorem tendsto_radialApprox_horizon {f : ℂ → ℝ} (hfc : Continuous f) (hfk : HasCompactSupport f)
    {y : ℝ → ℝ} (hy : GoodPath y) (γ : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    Tendsto (fun T : ℕ => 2 * π * γ * ∫ t in (0 : ℝ)..T, (y (t + Δ) - γ * Δ / 2) * envWeight f t) atTop
      (𝓝 (radialInt γ f y Δ)) := by
  have hint : IntegrableOn (fun t => (y (t + Δ) - γ * Δ / 2) * envWeight f t) (Ioi (0 : ℝ)) := by
    simp_rw [sub_mul]
    exact (integrableOn_path_shift hfc hfk hy hΔ).sub ((integrableOn_envWeight hfc hfk).const_mul _)
  exact (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_natCast_atTop_atTop).const_mul _

end SheffieldWang
end MatedCRT
