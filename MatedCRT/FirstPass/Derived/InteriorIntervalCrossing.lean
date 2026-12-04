import MatedCRT.FirstPass.Derived.BrownianBeurling.BrownianBeurlingEstimateProof
import MatedCRT.FirstPass.Derived.InteriorIntervalSubchart

/-!
# Crossing of the smaller window domains

Only the smaller chart image is used. The ambient window need only admit an
open-disc chart.
-/

set_option autoImplicit false

open MarkovProcess MeasureTheory Metric Set
open _root_.HarmonicBalls
open scoped ENNReal

namespace MatedCRT

/-- Brownian motion started in the smaller image has the same finite exit
time from the open image and from its closure. -/
theorem IsOpenDiscMap.ae_exitTime_subdisk {U : Set ℂ} {φ : ℂ → ℂ}
    (h : IsOpenDiscMap U φ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {x : ℂ} (hx : x ∈ φ '' ball 0 r) :
    ∀ᵐ p ∂planarBrownianMotion x,
      ContinuousPath.exitTime (closure (φ '' ball 0 r)) p =
        ContinuousPath.exitTime (φ '' ball 0 r) p ∧
      ContinuousPath.exitTime (φ '' ball 0 r) p < ⊤ := by
  have hd := h.isDiscMap_subdisk hr hr1
  obtain ⟨ψ, hψ, -⟩ := hd.exists_isInverseChart
  have hb : Bornology.IsBounded (φ '' ball 0 r) := by
    rw [← hd.image_ball]
    exact ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hd.continuousOn).isBounded.subset
      (image_mono ball_subset_closedBall)
  have hreg := jordanDomainExteriorRegularity BrownianBeurling.brownianBeurlingEstimate
    _ _ ψ hb hψ
  exact (HarmonicBalls.Section6.ae_exitTime_closure_eq_of_boundary_instant_exit
    hd.isOpen hb hx hreg).and (HarmonicBalls.Section6.ae_planarBrownian_exitTime_bounded_lt_top x hb)

end MatedCRT
