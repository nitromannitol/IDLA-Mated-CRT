import MatedCRT.FirstPass.Derived.CanonicalCountedFormsCouplingJordan
import MatedCRT.FirstPass.Derived.CanonicalCountedFormsChartSteps
import MatedCRT.FirstPass.Derived.InteriorIntervalSubdiskIndependence
import MatedCRT.FirstPass.Derived.InteriorIntervalSubdiskKernel
import MatedCRT.FirstPass.Derived.InteriorIntervalSubdiskDecoder
import MatedCRT.FirstPass.Derived.LBMPathLawFieldStartExit
import MatedCRT.FirstPass.Derived.WindowChartBGIntrinsicIndependenceLaw

/-!
# The local speed recovery input at the canonical model from the interior interval input

`BG20LocalSpeedRecoveryInput (ProbeMi.canonicalSLEModel ν)` from the coupling clause `hcpl`, the interior interval
input of the windows `(-3, -2, -1)` and `(1, 2, 3)` (`WindowInteriorIntervalInput`) and the past/future independence
law `DMSIntrinsicPastFutureIndependenceLaw ν`.

On the joint limit with the fixed first marginal (`exists_interiorInterval_jointLimit`) the two independent elements
are the pairs (subdisk chart field, exit time law of the limiting walk law from the marked point out of the subdisk)
of the two windows (`indepFun_subdiskObservables`), and the recovered time change is the ratio of exit-time medians
`subdiskSpeedDecoder K` (`coe_eq_subdiskSpeedDecoder`).

## Main statements

* `ae_subdiskSpeedDecoder_eq_coe`: the decoding of the constant on one window.
* `bg20LocalSpeedRecoveryInput_canonical_of_interval`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric MarkovProcess
open _root_.HarmonicBalls _root_.LQGMetric _root_.MatedCRTHarmonic _root_.MatedCRTHarmonic.MatedCRT
open scoped NNReal ENNReal BoundedContinuousFunction Distributions

open MatedCRT.GMS310Transfer
open MatedCRT.FirstPass.Derived (LQGData LQGData.toMeasure)

namespace MatedCRT.FirstPass.Derived

/-- **The decoding of the constant on one window.** On the joint limit, for almost every sample with a good window
`(a, u, b)`, whose chart image of the Liouville Brownian law is `K` of the subdisk chart field, and whose Liouville
Brownian law from `η(u)` starts there and leaves every ball, every admissible time change constant is the
`subdiskSpeedDecoder K` of (subdisk chart field, exit time law of the walk law from the subdisk). -/
theorem ae_subdiskSpeedDecoder_eq_coe {γ : ℝ} {ν₂ : Measure JointSample}
    {K : (𝓓(unitDiscOpens, ℝ) → ℝ) → Measure (ContinuousPath ℂ)} (a u b r : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (hgood : ∀ᵐ q ∂ν₂, interiorWindowGood a u b q.1.2)
    (hK : ∀ᵐ q ∂ν₂, interiorWindowGood a u b q.1.2 →
      chartLaw (lbmPathLawField γ q.1.1.1) (q.1.2 u)
          (interiorMarkedDiscMap a u b q.1.2 '' Metric.ball 0 r) (interiorSubdiskChart a u b r q.1.2) =
        K (interiorSubdiskChartField γ a u b r (LQGMetric.pairJInv ⊤ q.1.1.1, q.1.2)))
    (hse : ∀ᵐ q ∂ν₂, ∀ᵐ f ∂(lbmPathLawField γ q.1.1.1 (q.1.2 u) : Measure (ContinuousPath ℂ)),
      f 0 = q.1.2 u ∧ ∀ R : ℕ, ContinuousPath.exitTime (Metric.ball (0 : ℂ) R) f ≠ ⊤) :
    ∀ᵐ q ∂ν₂, ∀ c : ℝ≥0, c ≠ 0 →
      (∀ z, q.2 z = LatticeProb.timeScalePathKernel c (lbmPathLawField γ q.1.1.1) z) →
      (c : ℝ) = subdiskSpeedDecoder K
        (interiorSubdiskChartField γ a u b r (LQGMetric.pairJInv ⊤ q.1.1.1, q.1.2),
          (limitExitLawAt a u b r hr hr1 q.1.2 q.2 : Measure ℝ≥0∞)) := by
  filter_upwards [hgood, hK, hse] with q hg hk hs c hc hcz
  obtain ⟨R, hR⟩ := exists_nat_windowDomain_subset_ball q.1.2 a u b
  have hV : IsOpen (interiorMarkedDiscMap a u b q.1.2 '' Metric.ball 0 r) :=
    isOpen_interiorMarkedSubdisk hg hr hr1
  have hψ := isInverseChart_interiorSubdiskChart hg hr hr1
  have hL : (q.2 (q.1.2 u) : Measure (ContinuousPath ℂ)) =
      (lbmPathLawField γ q.1.1.1 (q.1.2 u) : Measure (ContinuousPath ℂ)).map (LatticeProb.timeScalePath c) := by
    rw [hcz (q.1.2 u)]
    rfl
  have hdec := coe_eq_subdiskSpeedDecoder hV hψ (L₀ := (lbmPathLawField γ q.1.1.1 (q.1.2 u) :
      Measure (ContinuousPath ℂ))) (hk hg) (hs.mono fun f hf => hf.1)
    (hs.mono fun f hf => ne_top_of_le_ne_top (hf.2 R)
      (ContinuousPath.exitTime_mono ((interiorMarkedSubdisk_subset_windowDomain hg hr1).trans hR) f))
    hc hL
  refine hdec.trans ?_
  congr 2
  unfold limitExitLawAt
  rw [ProbabilityMeasure.toMeasure_map, gapDomain_interiorSubdiskGap hg hr hr1]

end MatedCRT.FirstPass.Derived
