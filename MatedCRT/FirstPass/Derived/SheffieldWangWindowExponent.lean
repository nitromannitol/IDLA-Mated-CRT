import MatedCRT.FirstPass.Derived.SheffieldWangPathLaw
import MatedCRT.FirstPass.Derived.SheffieldWangWindowContinuity
import MatedCRT.FirstPass.Derived.SheffieldWangWindowMarkov

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The smooth exponent of the window in terms of the radial Brownian motion

For a mollifier `f`, the weight `w(t) = f(e^{-t}) e^{-2t}` has total mass `2π ∫₀^∞ w = 1` and vanishes on
`(-∞, 0]`. For a radial pairing, the exponent of the window at the scale `ε = ε₀ e^{-Δ}` is
`γ² C / 2 + radialInt γ f y Δ`, where `y(u) = h_{ε₀ e^{-u}}(z) − h_{ε₀}(z)` is the radial Brownian motion
(Sheffield–Wang (2016), p. 10-11, and Duplantier–Sheffield (2011), §3.1), and `radialInt` is continuous in `Δ`
for a good path.

* `two_pi_mul_integral_envWeight`: `2π ∫₀^∞ w = 1`.
* `smoothExponent_window_eq`: the exponent identity.
* `continuousOn_radialInt`: continuity of `Δ ↦ radialInt γ f y Δ` on `[0, ∞)` for a good path.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function Real Metric
open scoped Topology NNReal ENNReal Interval
open LQGDimension.ExistAsm
open MatedCRT.LQGMeasureChart

namespace MatedCRT
namespace SheffieldWang

theorem mollifier_eq_zero' {f : ℂ → ℝ} (hf : IsMollifier f) {v : ℂ} (hv : 1 ≤ ‖v‖) : f v = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun h => ?_
  have := hf.tsupport_subset h
  rw [mem_ball_zero_iff] at this
  linarith

theorem mollifier_eq_zero_real' {f : ℂ → ℝ} (hf : IsMollifier f) {t : ℝ} (ht : 1 ≤ t) : f t = 0 :=
  mollifier_eq_zero' hf (by rw [Complex.norm_real, Real.norm_eq_abs]; exact ht.trans (le_abs_self t))

/-- Polar coordinates: `2π ∫₀¹ f(r) r dr = ∫ f = 1` for a bump function. -/
theorem mollifier_mass' {f : ℂ → ℝ} (hf : IsMollifier f) :
    2 * Real.pi * ∫ t in (0 : ℝ)..1, f t * t = 1 := by
  have h1 := integral_fun_norm_addHaar (volume : Measure ℂ) (fun r : ℝ => f r)
  beta_reduce at h1
  have h0 : ∫ z : ℂ, f (‖z‖ : ℂ) = 1 := by
    rw [← hf.integral_eq_one]
    exact integral_congr_ae (ae_of_all _ fun z => hf.radial (‖z‖ : ℂ) z (by simp))
  have hball : (volume : Measure ℂ).real (ball 0 1) = Real.pi := by
    simp [Measure.real, Complex.volume_ball]
  have h2 : ∫ y in Ioi (0 : ℝ), y ^ (2 - 1) • f (y : ℂ) = ∫ t in (0 : ℝ)..1, f t * t := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self]
    · refine integral_congr_ae (ae_of_all _ fun y => ?_)
      show y ^ (2 - 1) • f (y : ℂ) = f y * y
      rw [smul_eq_mul, show (2 : ℕ) - 1 = 1 from rfl, pow_one, mul_comm]
    · intro y hy
      have hy1 : 1 ≤ y := not_lt.1 fun h => hy.2 ⟨hy.1, h.le⟩
      rw [mollifier_eq_zero_real' hf hy1, zero_mul]
  rw [h0, Complex.finrank_real_complex, hball, h2, nsmul_eq_mul, smul_eq_mul] at h1
  push_cast at h1
  linear_combination -h1

/-- The total mass of the weight: `2π ∫₀^∞ f(e^{-t}) e^{-2t} dt = 1`. -/
theorem two_pi_mul_integral_envWeight {f : ℂ → ℝ} (hf : IsMollifier f) :
    2 * Real.pi * ∫ t in Ioi (0 : ℝ), envWeight f t = 1 := by
  have h := integral_Ioi_mul_envWeight f (fun _ => 1)
  simp only [one_mul] at h
  rw [h]
  have := mollifier_mass' hf
  convert this using 3

theorem envWeight_eq_zero_of_nonpos {f : ℂ → ℝ} (hf : IsMollifier f) {t : ℝ} (ht : t ≤ 0) :
    envWeight f t = 0 := by
  have : f ((Real.exp (-t) : ℝ) : ℂ) = 0 :=
    mollifier_eq_zero_real' hf (Real.one_le_exp (by linarith))
  rw [envWeight, this, zero_mul]

/-- **The exponent of the window.** If the pairing at scale `ε` is the radial integral of the circle averages
`c(s)` about `z`, and `y(u) = c(ε₀ e^{-u}) − c(ε₀)` is a good path, then at the scale `ε = ε₀ e^{-Δ}`
`h̃_ε(z) − γ c(ε₀) − (γ²/2) log ε₀ = γ² C / 2 + radialInt γ f y Δ`. -/
theorem smoothExponent_window_eq {f : ℂ → ℝ} (hf : IsMollifier f) (G : (ℂ → ℝ) → ℝ) (c : ℝ → ℝ) (z : ℂ)
    (hrp : ∀ ε : ℝ, 0 < ε → G (fun x => mollScale f ε (z - x)) =
      2 * Real.pi * ∫ s in (0 : ℝ)..ε, c s * mollScale f ε (s : ℂ) * s)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {y : ℝ → ℝ} (hy : GoodPath y) (hyc : ∀ u : ℝ, 0 ≤ u → y u = c (ε₀ * Real.exp (-u)) - c ε₀)
    (γ : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    smoothExponent γ f G (ε₀ * Real.exp (-Δ)) z - (γ * c ε₀ + γ ^ 2 / 2 * Real.log ε₀) =
      γ ^ 2 / 2 * mollConst f + radialInt γ f y Δ := by
  have hfc : Continuous f := hf.contDiff.continuous
  have hfk : HasCompactSupport f := hf.hasCompactSupport
  have hε : 0 < ε₀ * Real.exp (-Δ) := mul_pos hε₀ (Real.exp_pos _)
  have hM := two_pi_mul_integral_envWeight hf
  have hJint := integrableOn_path_shift hfc hfk hy hΔ
  have hwint := integrableOn_envWeight hfc hfk
  -- the integral over `[0, 1]` in the variable `x = e^{-t}`
  have h1 : ∫ t in (0 : ℝ)..1, c (ε₀ * Real.exp (-Δ) * t) * f (t : ℂ) * t =
      ∫ τ in Ioi (0 : ℝ), (y (τ + Δ) + c ε₀) * envWeight f τ := by
    rw [integral_Ioi_mul_envWeight f (fun τ => y (τ + Δ) + c ε₀)]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    rcases eq_or_lt_of_le hx.1 with h0 | hpos
    · rw [← h0]; simp
    · have hu : 0 ≤ -Real.log x + Δ := by
        have := Real.log_nonpos hx.1 hx.2
        linarith
      rw [hyc _ hu]
      have : ε₀ * Real.exp (-(-Real.log x + Δ)) = ε₀ * Real.exp (-Δ) * x := by
        rw [neg_add, neg_neg, Real.exp_add, Real.exp_log hpos]; ring
      rw [this]; ring_nf
  have h2 : ∫ τ in Ioi (0 : ℝ), (y (τ + Δ) + c ε₀) * envWeight f τ =
      (∫ τ in Ioi (0 : ℝ), y (τ + Δ) * envWeight f τ) + c ε₀ * ∫ τ in Ioi (0 : ℝ), envWeight f τ := by
    simp_rw [add_mul]
    rw [integral_add hJint (hwint.const_mul _), integral_const_mul]
  have h3 : ∫ τ in Ioi (0 : ℝ), (y (τ + Δ) - γ * Δ / 2) * envWeight f τ =
      (∫ τ in Ioi (0 : ℝ), y (τ + Δ) * envWeight f τ) - γ * Δ / 2 * ∫ τ in Ioi (0 : ℝ), envWeight f τ := by
    simp_rw [sub_mul]
    rw [integral_sub hJint (hwint.const_mul _), integral_const_mul]
  have hlog : Real.log (ε₀ * Real.exp (-Δ)) = Real.log ε₀ - Δ := by
    rw [Real.log_mul hε₀.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  unfold smoothExponent radialInt
  rw [hrp _ hε, integral_mollScale_radial_eq f c hε, h1, h2, h3, hlog]
  linear_combination (γ * c ε₀ + γ ^ 2 * Δ / 2) * hM

/-- The shifted integral `∫₀^∞ y(τ + Δ) w(τ) dτ` of a mollifier weight, written with the shift on the weight. -/
theorem integral_path_shift_eq {f : ℂ → ℝ} (hf : IsMollifier f) (y : ℝ → ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∫ τ in Ioi (0 : ℝ), y (τ + Δ) * envWeight f τ =
      ∫ u in Ioi (0 : ℝ), y u * envWeight f (u - Δ) := by
  have h1 : ∫ τ in Ioi (0 : ℝ), y (τ + Δ) * envWeight f τ = ∫ u in Ioi Δ, y u * envWeight f (u - Δ) := by
    have := (measurePreserving_add_right (volume : Measure ℝ) Δ).setIntegral_preimage_emb
      (MeasurableEquiv.addRight Δ).measurableEmbedding (fun u => y u * envWeight f (u - Δ)) (Ioi Δ)
    simpa [preimage_add_const_Ioi] using this
  rw [h1]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Ioi_subset_Ioi hΔ) ?_ |>.symm
  intro u hu
  have : u - Δ ≤ 0 := by
    have : u ≤ Δ := not_lt.1 fun h => hu.2 h
    linarith
  rw [envWeight_eq_zero_of_nonpos hf this, mul_zero]

/-- **Continuity in the shift.** For a good path, `Δ ↦ radialInt γ f y Δ` is continuous on `[0, ∞)`. -/
theorem continuousOn_radialInt {f : ℂ → ℝ} (hf : IsMollifier f) {y : ℝ → ℝ} (hy : GoodPath y) (γ : ℝ) :
    ContinuousOn (radialInt γ f y) (Ici (0 : ℝ)) := by
  have hfc : Continuous f := hf.contDiff.continuous
  have hfk : HasCompactSupport f := hf.hasCompactSupport
  obtain ⟨F, hF⟩ := exists_abs_bound_of_hasCompactSupport hfc hfk
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF 0)
  have hw := continuous_envWeight hfc
  have hM := two_pi_mul_integral_envWeight hf
  have hwint := integrableOn_envWeight hfc hfk
  set J : ℝ → ℝ := fun Δ => ∫ u in Ioi (0 : ℝ), y u * envWeight f (u - Δ) with hJ
  have hJc : ContinuousOn J (Ici (0 : ℝ)) := by
    intro Δ₀ hΔ₀
    refine continuousWithinAt_of_dominated (bound := fun u => F * Real.exp (2 * (Δ₀ + 1)) *
      ‖y u * Real.exp (-2 * u)‖) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun Δ => ((hy.1.mul (hw.comp (continuous_id.sub continuous_const))).aestronglyMeasurable)
    · have : Icc (0 : ℝ) (Δ₀ + 1) ∈ 𝓝[Ici (0 : ℝ)] Δ₀ :=
        mem_nhdsWithin.2 ⟨Iio (Δ₀ + 1), isOpen_Iio, by simp, fun x hx => ⟨hx.2, le_of_lt hx.1⟩⟩
      filter_upwards [this] with Δ hΔ
      refine Eventually.of_forall fun u => ?_
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |envWeight f (u - Δ)| ≤ F * Real.exp (-2 * (u - Δ)) := abs_envWeight_le hF _
      have h2 : Real.exp (-2 * (u - Δ)) ≤ Real.exp (2 * (Δ₀ + 1)) * Real.exp (-2 * u) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith [hΔ.2])
      calc |y u| * |envWeight f (u - Δ)| ≤ |y u| * (F * Real.exp (-2 * (u - Δ))) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ ≤ |y u| * (F * (Real.exp (2 * (Δ₀ + 1)) * Real.exp (-2 * u))) := by gcongr
        _ = F * Real.exp (2 * (Δ₀ + 1)) * ‖y u * Real.exp (-2 * u)‖ := by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]; ring
    · exact (hy.2.norm.const_mul _)
    · refine Eventually.of_forall fun u => ?_
      exact ((continuous_const.mul (hw.comp (continuous_const.sub continuous_id))).continuousWithinAt)
  have heq : ∀ Δ ∈ Ici (0 : ℝ), radialInt γ f y Δ = 2 * Real.pi * γ * J Δ - γ ^ 2 * Δ / 2 := by
    intro Δ hΔ
    have hΔ' : 0 ≤ Δ := hΔ
    have hJint := integrableOn_path_shift hfc hfk hy hΔ'
    unfold radialInt
    have h3 : ∫ τ in Ioi (0 : ℝ), (y (τ + Δ) - γ * Δ / 2) * envWeight f τ =
        (∫ τ in Ioi (0 : ℝ), y (τ + Δ) * envWeight f τ) - γ * Δ / 2 * ∫ τ in Ioi (0 : ℝ), envWeight f τ := by
      simp_rw [sub_mul]
      rw [integral_sub hJint (hwint.const_mul _), integral_const_mul]
    rw [h3, hJ, integral_path_shift_eq hf y hΔ']
    simp only
    linear_combination (-(γ ^ 2 * Δ / 2)) * hM
  refine ContinuousOn.congr ?_ heq
  exact (continuousOn_const.mul hJc).sub (by fun_prop)

end SheffieldWang
end MatedCRT
