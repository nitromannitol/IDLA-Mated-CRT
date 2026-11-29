import MatedCRT.FirstPass.Derived.SheffieldWangWindowIndep

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The second moment of the window

For `γ > 0` the window `W_γ` of the smooth approximations satisfies `E[W_γ²] ≤ K`, with `K` independent of the
scale and of the centre. The exponent of the window for `γ` is `γ² C / 2 + radialInt γ f y Δ`, and
`2 radialInt γ f y Δ = radialInt (2γ) f y Δ + γ² Δ`; hence on the window `Δ ∈ [0, log 2 / N]` the square of the
window for `γ` is at most `e^{γ² log 2 / N − γ² C}` times the window for `2γ`, whose mean is
`1 / envConst (2γ) f N true` (the mean of the window does not use `γ < 2`).

* `radialInt_eq_of_good`, `two_mul_radialInt`: the exponent identities.
* `sform_sq_le`: the square of the supremum over the window.
* `lintegral_envWindow_sq_le`: the second moment bound.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function Real Metric
open scoped Topology NNReal ENNReal Interval
open LQGDimension.ExistAsm
open MatedCRT.LQGMeasureChart

namespace MatedCRT
namespace SheffieldWang

theorem sq_iSup {ι : Sort*} (a : ι → ℝ≥0∞) : (⨆ i, a i) ^ 2 = ⨆ i, a i ^ 2 :=
  Monotone.map_iSup_of_continuousAt (f := fun x : ℝ≥0∞ => x ^ 2) (ENNReal.continuous_pow 2).continuousAt
    (fun x y h => pow_le_pow_left' h 2) (by simp)

/-- The functional `radialInt` of a good path, in terms of the shifted integral. -/
theorem radialInt_eq_of_good {f : ℂ → ℝ} (hf : IsMollifier f) {y : ℝ → ℝ} (hy : GoodPath y) (γ : ℝ) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) :
    radialInt γ f y Δ = 2 * Real.pi * γ * (∫ t in Ioi (0 : ℝ), y (t + Δ) * envWeight f t) -
      γ ^ 2 * Δ / 2 := by
  have hfc : Continuous f := hf.contDiff.continuous
  have hfk : HasCompactSupport f := hf.hasCompactSupport
  have hM := two_pi_mul_integral_envWeight hf
  have hJint := integrableOn_path_shift hfc hfk hy hΔ
  have hwint := integrableOn_envWeight hfc hfk
  have h3 : ∫ τ in Ioi (0 : ℝ), (y (τ + Δ) - γ * Δ / 2) * envWeight f τ =
      (∫ τ in Ioi (0 : ℝ), y (τ + Δ) * envWeight f τ) - γ * Δ / 2 * ∫ τ in Ioi (0 : ℝ), envWeight f τ := by
    simp_rw [sub_mul]
    rw [integral_sub hJint (hwint.const_mul _), integral_const_mul]
  unfold radialInt
  rw [h3]
  linear_combination (-(γ ^ 2 * Δ / 2)) * hM

theorem two_mul_radialInt {f : ℂ → ℝ} (hf : IsMollifier f) {y : ℝ → ℝ} (hy : GoodPath y) (γ : ℝ) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) :
    2 * radialInt γ f y Δ = radialInt (2 * γ) f y Δ + γ ^ 2 * Δ := by
  rw [radialInt_eq_of_good hf hy γ hΔ, radialInt_eq_of_good hf hy (2 * γ) hΔ]
  ring

/-- The square of the supremum over the rational window. -/
theorem sform_sq_le {f : ℂ → ℝ} (hf : IsMollifier f) {y : ℝ → ℝ} (hy : GoodPath y) (γ : ℝ) (N : ℕ) :
    (⨆ Δ ∈ envDeltaSet N, ENNReal.ofReal (Real.exp (radialInt γ f y Δ))) ^ 2 ≤
      ENNReal.ofReal (Real.exp (γ ^ 2 * (Real.log 2 / N))) *
        ⨆ Δ ∈ envDeltaSet N, ENNReal.ofReal (Real.exp (radialInt (2 * γ) f y Δ)) := by
  rw [← iSup_subtype'', sq_iSup]
  refine iSup_le fun Δ => ?_
  obtain ⟨Δ, hΔ⟩ := Δ
  have h2 : radialInt γ f y Δ * 2 = radialInt (2 * γ) f y Δ + γ ^ 2 * Δ := by
    rw [mul_comm]; exact two_mul_radialInt hf hy γ hΔ.1
  have hle : γ ^ 2 * Δ ≤ γ ^ 2 * (Real.log 2 / N) := mul_le_mul_of_nonneg_left hΔ.2.1 (sq_nonneg γ)
  calc ENNReal.ofReal (Real.exp (radialInt γ f y Δ)) ^ 2
      = ENNReal.ofReal (Real.exp (radialInt γ f y Δ * 2)) := by
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, mul_comm]; norm_num
    _ ≤ ENNReal.ofReal (Real.exp (γ ^ 2 * (Real.log 2 / N))) *
          ENNReal.ofReal (Real.exp (radialInt (2 * γ) f y Δ)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        rw [h2]; linarith
    _ ≤ _ := by
        gcongr
        exact le_iSup₂_of_le (f := fun Δ (_ : Δ ∈ envDeltaSet N) =>
          ENNReal.ofReal (Real.exp (radialInt (2 * γ) f y Δ))) Δ hΔ le_rfl

theorem envWindow_le_true (γ : ℝ) (f : ℂ → ℝ) (G : (ℂ → ℝ) → ℝ) (Hc : ℝ → ℂ → ℝ) (N : ℕ) (b : Bool)
    {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (z : ℂ) :
    envWindow γ f G Hc N b ε₀ z ≤ envWindow γ f G Hc N true ε₀ z := by
  have h1 : (2 : ℝ) ^ (-(1 : ℝ) / N) * ε₀ ≤ ε₀ :=
    mul_le_of_le_one_left hε₀ (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
      (div_nonpos_of_nonpos_of_nonneg (by simp) (Nat.cast_nonneg N)))
  cases b
  · unfold envWindow
    simp only [Bool.false_eq_true, ite_false, ite_true]
    exact iInf₂_le_of_le ε₀ ⟨h1, le_rfl⟩ (le_iSup₂_of_le ε₀ ⟨h1, le_rfl⟩ le_rfl)
  · exact le_rfl

/-- The bound of the second moment of the window. -/
def envSqBound (γ : ℝ) (f : ℂ → ℝ) (N : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (γ ^ 2 * (Real.log 2 / N) - γ ^ 2 * mollConst f)) *
    ENNReal.ofReal (envConst (2 * γ) f N true)⁻¹

/-- **The second moment of the window**, uniformly in the scale and the centre. -/
theorem lintegral_envWindow_sq_le {γ : ℝ} {f : ℂ → ℝ} (hf : IsMollifier f) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {hC : Ω → (ℂ → ℝ) → ℝ} {Hc : Ω → ℝ → ℂ → ℝ}
    (hGFF : LatticeProb.Gauss.IsWholePlaneGFF P hC Hc) (hrad : RadialPairing f hC Hc P) {N : ℕ} (hN : 1 ≤ N)
    (b : Bool) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (z : ℂ) :
    ∫⁻ ω, (envWindow γ f (hC ω) (Hc ω) N b ε₀ z) ^ 2 ∂P ≤ envSqBound γ f N := by
  have hB := hGFF.isPreBrownianReal_radialCircleProcess hε₀ z
  have hcont : ∀ᵐ ω ∂P, Continuous fun t : ℝ => LatticeProb.Gauss.radialCircleProcess Hc ε₀ z t.toNNReal ω :=
    (hGFF.ae_continuous_radialCircleProcess hε₀ z).mono fun ω h => h.comp continuous_real_toNNReal
  have hgood := ae_goodPath hB hcont
  have h1 := envWindow_ae_eq_sform (γ := γ) hf hGFF hrad hN true hε₀ z
  have h2 := envWindow_ae_eq_sform (γ := 2 * γ) hf hGFF hrad hN true hε₀ z
  set m := mollConst f with hm
  have hconst : ENNReal.ofReal (Real.exp (γ ^ 2 / 2 * m)) ^ 2 * ENNReal.ofReal (Real.exp (γ ^ 2 * (Real.log 2 / N))) =
      ENNReal.ofReal (Real.exp (γ ^ 2 * (Real.log 2 / N) - γ ^ 2 * m)) *
        ENNReal.ofReal (Real.exp ((2 * γ) ^ 2 / 2 * m)) := by
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hpt : ∀ᵐ ω ∂P, (envWindow γ f (hC ω) (Hc ω) N b ε₀ z) ^ 2 ≤
      ENNReal.ofReal (Real.exp (γ ^ 2 * (Real.log 2 / N) - γ ^ 2 * m)) *
        envWindow (2 * γ) f (hC ω) (Hc ω) N true ε₀ z := by
    filter_upwards [h1, h2, hgood] with ω e1 e2 hy
    calc (envWindow γ f (hC ω) (Hc ω) N b ε₀ z) ^ 2 ≤ (envWindow γ f (hC ω) (Hc ω) N true ε₀ z) ^ 2 :=
          pow_le_pow_left' (envWindow_le_true γ f _ _ N b hε₀.le z) 2
      _ = ENNReal.ofReal (Real.exp (γ ^ 2 / 2 * m)) ^ 2 * (⨆ Δ ∈ envDeltaSet N, ENNReal.ofReal (Real.exp (radialInt γ f
            (fun t : ℝ => LatticeProb.Gauss.radialCircleProcess Hc ε₀ z t.toNNReal ω) Δ))) ^ 2 := by
          rw [e1]; simp only [ite_true]; exact mul_pow _ _ _
      _ ≤ ENNReal.ofReal (Real.exp (γ ^ 2 / 2 * m)) ^ 2 *
          (ENNReal.ofReal (Real.exp (γ ^ 2 * (Real.log 2 / N))) *
            ⨆ Δ ∈ envDeltaSet N, ENNReal.ofReal (Real.exp (radialInt (2 * γ) f
              (fun t : ℝ => LatticeProb.Gauss.radialCircleProcess Hc ε₀ z t.toNNReal ω) Δ))) := by
          gcongr
          exact sform_sq_le hf hy γ N
      _ = ENNReal.ofReal (Real.exp (γ ^ 2 * (Real.log 2 / N) - γ ^ 2 * m)) *
          (ENNReal.ofReal (Real.exp ((2 * γ) ^ 2 / 2 * m)) *
            ⨆ Δ ∈ envDeltaSet N, ENNReal.ofReal (Real.exp (radialInt (2 * γ) f
              (fun t : ℝ => LatticeProb.Gauss.radialCircleProcess Hc ε₀ z t.toNNReal ω) Δ))) := by
          rw [← mul_assoc, ← mul_assoc, hconst]
      _ = _ := by rw [e2]; simp only [ite_true]
  calc ∫⁻ ω, (envWindow γ f (hC ω) (Hc ω) N b ε₀ z) ^ 2 ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (γ ^ 2 * (Real.log 2 / N) - γ ^ 2 * m)) *
          envWindow (2 * γ) f (hC ω) (Hc ω) N true ε₀ z ∂P := lintegral_mono_ae hpt
    _ = envSqBound γ f N := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_envWindow_eq hf hGFF hrad hN true hε₀ z]
        rfl

end SheffieldWang
end MatedCRT
