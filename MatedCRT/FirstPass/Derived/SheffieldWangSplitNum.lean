import MatedCRT.FirstPass.Derived.SheffieldWangSplitDensity

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The numerical part of the window split: exponents and geometric sums

For `0 < γ < 2` there is `δ ∈ (0, γ]` with `2 − γ² + (γ − δ)²/2 > 0`; with `α = γ + δ`, the thick exponent is `δ²/2 > 0` and the
thin exponent is `2 − γ² + (2γ − α)²/2 > 0`. Along the scales `2^{-k/N}` a power `ε_k^e`, `e > 0`, is geometric.

* `exists_exponent`: the choice of `δ`.
* `tsum_ofReal_scaleK_ne_top`: the sum of `K ε_k^e` is finite.
* `volume_real_ball_complex`: the area of a disc.
-/

noncomputable section

open MeasureTheory Filter Set Function Real Metric
open scoped Topology NNReal ENNReal

namespace MatedCRT
namespace SheffieldWang

theorem exists_exponent {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ γ ∧ 0 < 2 - γ ^ 2 + (γ - δ) ^ 2 / 2 := by
  have hpos : 0 < 2 - γ ^ 2 / 2 := by nlinarith
  refine ⟨min γ ((2 - γ ^ 2 / 2) / (2 * γ)), lt_min hγ0 (by positivity), min_le_left _ _, ?_⟩
  set δ := min γ ((2 - γ ^ 2 / 2) / (2 * γ)) with hδ
  have h1 : δ ≤ (2 - γ ^ 2 / 2) / (2 * γ) := min_le_right _ _
  have h2 : γ * δ ≤ (2 - γ ^ 2 / 2) / 2 := by
    have := mul_le_mul_of_nonneg_left h1 hγ0.le
    calc γ * δ ≤ γ * ((2 - γ ^ 2 / 2) / (2 * γ)) := this
      _ = (2 - γ ^ 2 / 2) / 2 := by field_simp
  nlinarith [sq_nonneg δ]

/-- The sum of a power of the scale `2^{-k/N}` is finite. -/
theorem tsum_ofReal_scaleK_ne_top {N : ℕ} (hN : 1 ≤ N) {e : ℝ} (he : 0 < e) (K : ℝ) :
    ∑' k : ℕ, ENNReal.ofReal (K * Real.exp (e * Real.log (scaleK N k))) ≠ ⊤ := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set r : ℝ := Real.exp (-(e * Real.log 2 / N)) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    have : 0 < e * Real.log 2 / N := by have := Real.log_pos one_lt_two; positivity
    rw [hr, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have hterm : ∀ k : ℕ, Real.exp (e * Real.log (scaleK N k)) = r ^ k := fun k => by
    rw [scaleK, Real.log_rpow two_pos, hr, ← Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  have hs : Summable fun k : ℕ => K * r ^ k := (summable_geometric_of_lt_one hr0.le hr1).mul_left K
  by_cases hK : 0 ≤ K
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg hK (pow_nonneg hr0.le k)) hs]
    exact ENNReal.ofReal_ne_top
  · have : ∀ k : ℕ, ENNReal.ofReal (K * r ^ k) = 0 := fun k =>
      ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (not_le.1 hK).le (pow_nonneg hr0.le k))
    simp [this]

theorem volume_real_ball_complex {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure ℂ).real (ball (0 : ℂ) r) = Real.pi * r ^ 2 := by
  simp [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr]
  ring

theorem thick_closed (γ δ ε R : ℝ) (hε : 0 < ε) (hR : 0 < R) :
    ε ^ (γ ^ 2 / 2) * (2 * Real.exp (Real.log (R / ε) * (γ ^ 2 / 2 - (γ + δ - γ) ^ 2 / 2))) =
      2 * Real.exp (Real.log R * (γ ^ 2 / 2 - δ ^ 2 / 2)) * Real.exp (δ ^ 2 / 2 * Real.log ε) := by
  rw [Real.rpow_def_of_pos hε, Real.log_div hR.ne' hε.ne']
  have : ∀ a b c : ℝ, Real.exp a * (2 * Real.exp b) = 2 * Real.exp c * Real.exp (a + b - c) := fun a b c => by
    have h : Real.exp (a + b - c) * Real.exp c = Real.exp a * Real.exp b := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linear_combination (-2) * h
  rw [this _ _ (Real.log R * (γ ^ 2 / 2 - δ ^ 2 / 2))]
  congr 3
  ring

theorem thin_closed (γ δ ε R c2 C J : ℝ) (hε : 0 < ε) (hR : 0 < R) :
    (ε ^ (γ ^ 2 / 2)) ^ 2 * (c2 * Real.exp (Real.log (R / ε) * (2 * γ ^ 2 - (2 * γ - (γ + δ)) ^ 2 / 2)) *
      (C * (Real.pi * (2 * ε) ^ 2) * J)) =
      c2 * C * (4 * Real.pi) * J * Real.exp (Real.log R * (2 * γ ^ 2 - (γ - δ) ^ 2 / 2)) *
        Real.exp ((2 - γ ^ 2 + (γ - δ) ^ 2 / 2) * Real.log ε) := by
  have h1 : (ε ^ (γ ^ 2 / 2)) ^ 2 = Real.exp (γ ^ 2 * Real.log ε) := by
    rw [Real.rpow_def_of_pos hε, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h2 : ε ^ 2 = Real.exp (2 * Real.log ε) := by
    rw [← Real.exp_log (pow_pos hε 2), Real.log_pow]; push_cast; rfl
  have h3 : Real.exp (Real.log (R / ε) * (2 * γ ^ 2 - (2 * γ - (γ + δ)) ^ 2 / 2)) =
      Real.exp (Real.log R * (2 * γ ^ 2 - (γ - δ) ^ 2 / 2)) *
        Real.exp (-(Real.log ε) * (2 * γ ^ 2 - (γ - δ) ^ 2 / 2)) := by
    rw [← Real.exp_add, Real.log_div hR.ne' hε.ne']
    congr 1
    ring
  have h4 : Real.exp (γ ^ 2 * Real.log ε) * Real.exp (-(Real.log ε) * (2 * γ ^ 2 - (γ - δ) ^ 2 / 2)) *
      Real.exp (2 * Real.log ε) = Real.exp ((2 - γ ^ 2 + (γ - δ) ^ 2 / 2) * Real.log ε) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have h5 : (2 * ε) ^ 2 = 4 * ε ^ 2 := by ring
  rw [h1, h3, h5, h2]
  calc Real.exp (γ ^ 2 * Real.log ε) * (c2 * (Real.exp (Real.log R * (2 * γ ^ 2 - (γ - δ) ^ 2 / 2)) *
        Real.exp (-Real.log ε * (2 * γ ^ 2 - (γ - δ) ^ 2 / 2))) *
        (C * (Real.pi * (4 * Real.exp (2 * Real.log ε))) * J))
      = c2 * C * (4 * Real.pi) * J * Real.exp (Real.log R * (2 * γ ^ 2 - (γ - δ) ^ 2 / 2)) *
        (Real.exp (γ ^ 2 * Real.log ε) * Real.exp (-Real.log ε * (2 * γ ^ 2 - (γ - δ) ^ 2 / 2)) *
          Real.exp (2 * Real.log ε)) := by ring
    _ = _ := by rw [h4]

end SheffieldWang
end MatedCRT
