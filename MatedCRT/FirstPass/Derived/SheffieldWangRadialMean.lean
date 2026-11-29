import MatedCRT.FirstPass.Derived.LQGMeasureChartPerturb
import LatticeProb.Bonanno.LQGMetric.Papers.DFGPS.L2_1Radial
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Topology.TietzeExtension

/-!
# The mean value property with a radial weight

A function `u` harmonic in a neighbourhood of a closed disc `B̄_ε(z)` has the mean value property against every
radial probability weight supported in the disc: `∫ u(x) f_ε(z - x) dx = u(z)` for a mollifier `f` (the weight is
`f_ε(w) = ε⁻² f(w / ε)`). It follows from the mean value property on circles by integrating in polar coordinates.

* `MatedCRT.LQGMeasureChart.integral_mul_mollScale_sub_of_harmonic`: the statement.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric
open scoped Real

namespace MatedCRT

namespace LQGMeasureChart

/-- **Mean value property with the weight `f_ε(z - ·)`**: if `u` is harmonic in a neighbourhood of every point of
a set containing `B̄_ε(z)`, then `∫ u(x) f_ε(z - x) dx = u(z)`. -/
theorem integral_mul_mollScale_sub_of_harmonic {f : ℂ → ℝ} (hf : IsMollifier f) {u : ℂ → ℝ} {U : Set ℂ}
    (hu : InnerProductSpace.HarmonicOnNhd u U) {z : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hzU : closedBall z ε ⊆ U) : ∫ x, u x * mollScale f ε (z - x) = u z := by
  have hcont : ContinuousOn u (closedBall z ε) := hu.continuousOn.mono hzU
  obtain ⟨m0, hm⟩ := ContinuousMap.exists_restrict_eq (isClosed_closedBall : IsClosed (closedBall z ε))
    (⟨(closedBall z ε).domRestrict u, hcont.domRestrict⟩ : C(closedBall z ε, ℝ))
  set m : ℂ → ℝ := ⇑m0 with hmdef
  have hmu : ∀ x ∈ closedBall z ε, m x = u x := fun x hx =>
    DFunLike.congr_fun hm ⟨x, hx⟩
  set φ : ℂ → ℝ := fun x => mollScale f ε (z - x) with hφ
  have hφd : ContDiff ℝ (⊤ : ℕ∞) φ :=
    contDiff_const.mul (hf.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hφc : HasCompactSupport φ := hasCompactSupport_mollScale_sub hf hε z
  let T : LQGMetric.TestC := ⟨φ, hφd, hφc, subset_univ _⟩
  have hT : ∀ x, T x = φ x := fun _ => rfl
  have hrad : ∀ w : ℂ, T w = T (z + ((‖w - z‖ : ℝ) : ℂ)) := by
    intro w
    rw [hT, hT]
    simp only [hφ, mollScale]
    congr 1
    refine hf.radial _ _ ?_
    simp [norm_sub_rev]
  have hsupp : ∀ x, ε ≤ ‖x - z‖ → φ x = 0 := by
    intro x hx
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have := tsupport_mollScale_sub_subset hf hε z h
    rw [mem_ball, dist_eq_norm] at this
    linarith
  have hsuppr : ∀ r : ℝ, ε ≤ r → T (z + (r : ℂ)) = 0 := by
    intro r hr
    rw [hT]
    refine hsupp _ ?_
    simpa [Complex.norm_real, abs_of_nonneg (hε.le.trans hr)] using hr
  have h1 := LQGMetric.DFGPS.integral_mul_eq_polar m0.continuous T z hrad
  have h2 := LQGMetric.DFGPS.integral_mul_eq_polar (m := fun _ => (1 : ℝ)) continuous_const T z hrad
  -- the left side
  have hL : ∫ y, T y * m y = ∫ x, u x * mollScale f ε (z - x) := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show φ y * m y = u y * φ y
    by_cases hy : ε ≤ ‖y - z‖
    · rw [hsupp y hy]; ring
    · rw [hmu y (by rw [mem_closedBall, dist_eq_norm]; linarith [not_le.1 hy]), mul_comm]
  have hL1 : ∫ y, T y * (fun _ => (1 : ℝ)) y = 1 := by
    simp only [mul_one, hT]
    exact integral_mollScale_sub hf hε z
  have key : ∫ r in Ioi (0 : ℝ), 2 * π * r * T (z + (r : ℂ)) * Real.circleAverage m z r =
      u z * ∫ r in Ioi (0 : ℝ), 2 * π * r * T (z + (r : ℂ)) *
        Real.circleAverage (fun _ => (1 : ℝ)) z r := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    by_cases hrε : ε ≤ r
    · rw [hsuppr r hrε]; ring
    · have hr0 : 0 < r := hr
      have hrε' : r < ε := not_le.1 hrε
      have hca : Real.circleAverage m z r = u z := by
        rw [Real.circleAverage_congr_sphere (f₂ := u)]
        · exact (hu.mono ((closedBall_subset_closedBall (by rw [abs_of_pos hr0]; exact hrε'.le)).trans
            hzU)).circleAverage_eq
        · intro x hx
          refine hmu x ?_
          rw [mem_sphere, abs_of_pos hr0] at hx
          rw [mem_closedBall]
          exact hx.le.trans hrε'.le
      rw [hca, Real.circleAverage_const]
      ring
  calc ∫ x, u x * mollScale f ε (z - x) = ∫ y, T y * m y := hL.symm
    _ = ∫ r in Ioi (0 : ℝ), 2 * π * r * T (z + (r : ℂ)) * Real.circleAverage m z r := h1
    _ = u z * ∫ r in Ioi (0 : ℝ), 2 * π * r * T (z + (r : ℂ)) *
        Real.circleAverage (fun _ => (1 : ℝ)) z r := key
    _ = u z * ∫ y, T y * (fun _ => (1 : ℝ)) y := by rw [h2]
    _ = u z := by rw [hL1, mul_one]

end LQGMeasureChart

end MatedCRT
