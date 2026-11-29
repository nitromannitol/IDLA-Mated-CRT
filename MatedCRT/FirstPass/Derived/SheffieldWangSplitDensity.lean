import MatedCRT.FirstPass.Derived.SheffieldWangWindowIndep
import LatticeProb.LQG.MeasureConstruction.LQGMeasure
import HarmonicBalls.Defs.LQG

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The densities of the envelopes and of the circle approximations at the scale `2^{-k/N}`

With `ε = 2^{-k/N}`, the density at `z` of the upper (`b = true`) or lower (otherwise) envelope of the smooth
approximations over the scales `[2^{-(k+1)/N}, 2^{-k/N}]` is `ε^{γ²/2} e^{γ h_ε(z)}` (the density of the circle
approximation `lqgApprox γ h ε`) times the window `envWindow γ f G h N b ε z`.

* `scaleK`: the scale `2^{-k/N}`.
* `envDensity_eq`: the factorization of the density of the envelope.
* `lqgApprox_density_eq`: the density of the circle approximation as an exponential.
* `lqgApprox_eq_harmonicBalls`: `LatticeProb.LQG.lqgApprox` is `HarmonicBalls.lqgApprox`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function Real Metric
open scoped Topology NNReal ENNReal Interval
open MatedCRT.LQGMeasureChart

namespace MatedCRT
namespace SheffieldWang

/-- The scale `2^{-k/N}`. -/
def scaleK (N k : ℕ) : ℝ := (2 : ℝ) ^ (-(k : ℝ) / N)

theorem scaleK_pos (N k : ℕ) : 0 < scaleK N k := Real.rpow_pos_of_pos two_pos _

theorem scaleK_le_one (N k : ℕ) : scaleK N k ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos one_le_two (div_nonpos_of_nonpos_of_nonneg (by simp) (Nat.cast_nonneg N))

theorem window_Icc_scaleK (N k : ℕ) :
    Icc ((2 : ℝ) ^ (-(1 : ℝ) / N) * scaleK N k) (scaleK N k) =
      Icc ((2 : ℝ) ^ (-((k : ℝ) + 1) / N)) ((2 : ℝ) ^ (-(k : ℝ) / N)) := by
  unfold scaleK
  rw [← Real.rpow_add two_pos]
  congr 2
  ring

/-- The density of the circle approximation. -/
theorem lqgApprox_density_eq (γ ε : ℝ) (hε : 0 < ε) (h : ℝ) :
    ENNReal.ofReal (ε ^ (γ ^ 2 / 2) * Real.exp (γ * h)) = ENNReal.ofReal (Real.exp (γ * h + γ ^ 2 / 2 * Real.log ε)) := by
  rw [Real.rpow_def_of_pos hε, ← Real.exp_add]
  congr 1
  rw [add_comm]; ring_nf

theorem lqgApprox_eq_harmonicBalls (γ : ℝ) (hε : ℝ → ℂ → ℝ) (ε : ℝ) :
    LatticeProb.LQG.lqgApprox γ hε ε = HarmonicBalls.lqgApprox γ hε ε := rfl

/-- **The density of the upper envelope** is the density of the circle approximation times the window. -/
theorem envSup_density_eq (γ : ℝ) (f : ℂ → ℝ) (G : (ℂ → ℝ) → ℝ) (Hc : ℝ → ℂ → ℝ) (N k : ℕ) (z : ℂ) :
    (⨆ ε ∈ Icc ((2 : ℝ) ^ (-((k : ℝ) + 1) / N)) ((2 : ℝ) ^ (-(k : ℝ) / N)),
        ENNReal.ofReal (Real.exp (smoothExponent γ f G ε z))) =
      ENNReal.ofReal (Real.exp (γ * Hc (scaleK N k) z + γ ^ 2 / 2 * Real.log (scaleK N k))) *
        envWindow γ f G Hc N true (scaleK N k) z := by
  unfold envWindow
  rw [window_Icc_scaleK]
  simp only [ite_true, ENNReal.mul_iSup]
  refine iSup_congr fun ε => iSup_congr fun hε => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

/-- **The density of the lower envelope** is the density of the circle approximation times the window. -/
theorem envInf_density_eq (γ : ℝ) (f : ℂ → ℝ) (G : (ℂ → ℝ) → ℝ) (Hc : ℝ → ℂ → ℝ) (N k : ℕ) (z : ℂ) :
    (⨅ ε ∈ Icc ((2 : ℝ) ^ (-((k : ℝ) + 1) / N)) ((2 : ℝ) ^ (-(k : ℝ) / N)),
        ENNReal.ofReal (Real.exp (smoothExponent γ f G ε z))) =
      ENNReal.ofReal (Real.exp (γ * Hc (scaleK N k) z + γ ^ 2 / 2 * Real.log (scaleK N k))) *
        envWindow γ f G Hc N false (scaleK N k) z := by
  unfold envWindow
  rw [window_Icc_scaleK]
  have hC0 : ENNReal.ofReal (Real.exp (γ * Hc (scaleK N k) z + γ ^ 2 / 2 * Real.log (scaleK N k))) ≠ 0 := by
    simp [Real.exp_pos]
  simp only [Bool.false_eq_true, ite_false, ENNReal.mul_iInf_of_ne hC0 ENNReal.ofReal_ne_top]
  refine iInf_congr fun ε => iInf_congr fun hε => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

end SheffieldWang
end MatedCRT
