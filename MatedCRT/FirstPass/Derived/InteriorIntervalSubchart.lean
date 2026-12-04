import MatedCRT.FirstPass.Derived.ChartWindowExitGreen
import MatedCRT.FirstPass.Derived.OpenDiscMap

/-!
# Analytic subdisks of open window charts

An open conformal chart gives a closed-disk chart on each strictly smaller
concentric disk. Its inverse extends continuously to the plane, and its image
is a smooth bounded domain.
-/

set_option autoImplicit false

open Complex Metric Set
open _root_.HarmonicBalls

namespace MatedCRT

/-- Restriction to a strictly smaller disk, written as a unit-disk map. -/
theorem IsOpenDiscMap.isDiscMap_subdisk {U : Set ℂ} {φ : ℂ → ℂ}
    (h : IsOpenDiscMap U φ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    IsDiscMap (φ '' ball 0 r) (fun w => φ ((r : ℂ) * w)) := by
  let φr := fun w : ℂ => φ ((r : ℂ) * w)
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hnorm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hmaps : MapsTo (fun w : ℂ => (r : ℂ) * w) (closedBall 0 1) (ball 0 1) := by
    intro w hw
    rw [mem_closedBall_zero_iff] at hw
    rw [mem_ball_zero_iff, norm_mul, hnorm]
    exact (mul_le_mul_of_nonneg_left hw hr.le).trans_lt (by simpa using hr1)
  have hcd : ContinuousOn φr (closedBall 0 1) :=
    h.continuousOn.comp (continuous_const.mul continuous_id).continuousOn hmaps
  have hinj : InjOn φr (closedBall 0 1) := by
    intro x hx y hy heq
    exact mul_left_cancel₀ hrc (h.injOn (hmaps hx) (hmaps hy) heq)
  have hdiff : DifferentiableOn ℂ φr (ball 0 1) :=
    h.differentiableOn.comp (differentiable_id.const_mul (r : ℂ)).differentiableOn
      (hmaps.mono_left ball_subset_closedBall)
  have hV : φr '' ball 0 1 = φ '' ball 0 r := by
    change (φ ∘ ((r : ℂ) • ·)) '' ball (0 : ℂ) 1 = φ '' ball 0 r
    rw [Set.image_comp, Metric.smul_image_ball hrc, smul_zero, hnorm, mul_one]
  exact ⟨hcd, hinj, hdiff, hV, (frontier_image_ball hcd hinj hdiff).symm.trans (congrArg frontier hV)⟩

/-- A smaller concentric disk has an inverse chart agreeing with the scaled
open-chart inverse on the entire image of the smaller closed disk. -/
theorem IsOpenDiscMap.exists_inverseChart_subdisk {U : Set ℂ} {φ : ℂ → ℂ}
    (h : IsOpenDiscMap U φ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ ψ : C(ℂ, ℂ), IsInverseChart (φ '' ball 0 r) (φ 0) ψ ∧
      EqOn ψ (fun z => (r : ℂ)⁻¹ * Function.invFunOn φ (ball 0 1) z) (φ '' closedBall 0 r) := by
  obtain ⟨ψ, hψ, hψφ⟩ := (h.isDiscMap_subdisk hr hr1).exists_isInverseChart
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hnorm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  refine ⟨ψ, by simpa only [mul_zero] using hψ, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  have hw' : w ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans_lt hr1)
  change ψ (φ w) = (r : ℂ)⁻¹ * Function.invFunOn φ (ball 0 1) (φ w)
  rw [h.injOn.leftInvOn_invFunOn hw']
  have hs : (r : ℂ)⁻¹ * w ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_mul, norm_inv, hnorm, inv_mul_le_iff₀ hr, mul_one]
    exact mem_closedBall_zero_iff.mp hw
  simpa only [← mul_assoc, mul_inv_cancel₀ hrc, one_mul] using hψφ ((r : ℂ)⁻¹ * w) hs

/-- Images of strictly smaller concentric disks are smooth bounded open sets. -/
theorem IsOpenDiscMap.isSmoothBoundedOpen_subdisk {U : Set ℂ} {φ : ℂ → ℂ}
    (h : IsOpenDiscMap U φ) (hUb : Bornology.IsBounded U) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    IsSmoothBoundedOpen (φ '' ball 0 r) := by
  obtain ⟨R, hrR, hR1⟩ := exists_between hr1
  have hR : 0 < R := hr.trans hrR
  obtain ⟨ψ, hψ, heq⟩ := h.exists_inverseChart_subdisk hR hR1
  have hD := h.isDiscMap_subdisk hR hR1
  have hbound : Bornology.IsBounded (φ '' ball 0 R) := hUb.subset (by
    rw [← h.image_ball]
    exact image_mono (ball_subset_ball hR1.le))
  have hnorm : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  have hwindow : chartSubWindow (φ '' ball 0 R) ψ (r / R) = φ '' ball 0 r := by
    ext z
    have hψw : ∀ w ∈ ball (0 : ℂ) R, ‖ψ (φ w)‖ = ‖w‖ / R := by
      intro w hw
      rw [heq (mem_image_of_mem φ (ball_subset_closedBall hw)),
        show (fun z => (R : ℂ)⁻¹ * Function.invFunOn φ (ball 0 1) z) (φ w) =
          (R : ℂ)⁻¹ * w from congrArg ((R : ℂ)⁻¹ * ·)
            (h.injOn.leftInvOn_invFunOn (ball_subset_ball hR1.le hw)), norm_mul, norm_inv, hnorm, div_eq_inv_mul]
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hmem⟩
      refine ⟨w, mem_ball_zero_iff.mpr ?_, rfl⟩
      change ψ (φ w) ∈ ball 0 (r / R) at hmem
      rw [mem_ball_zero_iff, hψw w hw, div_lt_div_iff_of_pos_right hR] at hmem
      exact hmem
    · rintro ⟨w, hw, rfl⟩
      have hwR := ball_subset_ball hrR.le hw
      refine ⟨mem_image_of_mem φ hwR, ?_⟩
      change ψ (φ w) ∈ ball 0 (r / R)
      rw [mem_ball_zero_iff, hψw w hwR, div_lt_div_iff_of_pos_right hR]
      exact mem_ball_zero_iff.mp hw
  rw [← hwindow]
  exact hψ.isSmoothBoundedOpen_chartSubWindow hD.isOpen hbound
    (div_pos hr hR) ((div_lt_one hR).mpr hrR)

end MatedCRT
