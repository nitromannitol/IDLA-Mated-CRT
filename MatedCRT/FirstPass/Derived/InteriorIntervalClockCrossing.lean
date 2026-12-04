import MatedCRT.FirstPass.Derived.InteriorIntervalCrossing

/-!
# Finite crossing for positive time changes

The finite Brownian crossing result for a smaller open chart image transfers
through the raw clock and a positive linear change of speed.
-/

set_option autoImplicit false

open MarkovProcess MeasureTheory Metric Set
open _root_.HarmonicBalls
open scoped ENNReal NNReal

namespace MatedCRT

private theorem measurable_exitTime_closure_of_nonempty {U : Set ℂ} (h : U.Nonempty) :
    Measurable (ContinuousPath.exitTime (closure U)) := by
  have hgap : {y | 0 ≤ signedGap U y} = closure U := by
    apply subset_antisymm (setOf_nonneg_signedGap_subset h)
    intro y hy
    change 0 ≤ infDist y Uᶜ - infDist y (closure U)
    rw [infDist_zero_of_mem hy, sub_zero]
    exact infDist_nonneg
  rw [← hgap]
  exact measurable_exitTime_setOf_nonneg.comp (measurable_const.prodMk measurable_id)

/-- The image of Brownian paths under the time-change clock and any positive
speed has finite crossing exits from the smaller chart domain. -/
theorem IsOpenDiscMap.ae_scaledClock_exitTime_subdisk {U : Set ℂ} {φ : ℂ → ℂ}
    (h : IsOpenDiscMap U φ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {x : ℂ} (hx : x ∈ φ '' ball 0 r)
    {F : ContinuousPath ℂ → ℝ≥0 → ℝ}
    (hF : AEMeasurable (lbmContinuousPath F) (planarBrownianMotion x))
    (hclock : ∀ᵐ p ∂planarBrownianMotion x, IsTimeChangeClock (F p))
    {c : ℝ≥0} (hc : c ≠ 0) :
    ∀ᵐ p ∂((planarBrownianMotion x).map (fun p => timeScalePath c (lbmContinuousPath F p))),
      ContinuousPath.exitTime (φ '' ball 0 r) p ≠ ⊤ ∧
        ContinuousPath.exitTime (closure (φ '' ball 0 r)) p =
          ContinuousPath.exitTime (φ '' ball 0 r) p := by
  let V := φ '' ball (0 : ℂ) r
  have hV : IsOpen V := (h.isDiscMap_subdisk hr hr1).isOpen
  have hm := ContinuousPath.measurable_exitTime V hV
  have hmc := measurable_exitTime_closure_of_nonempty ⟨x, hx⟩
  have hmEvent : MeasurableSet {p : ContinuousPath ℂ |
      ContinuousPath.exitTime V p ≠ ⊤ ∧
        ContinuousPath.exitTime (closure V) p = ContinuousPath.exitTime V p} :=
    (hm (measurableSet_singleton ⊤)).compl.inter (measurableSet_eq_fun hmc hm)
  refine (ae_map_iff ((measurable_timeScalePath c).comp_aemeasurable hF) hmEvent).mpr ?_
  filter_upwards [h.ae_exitTime_subdisk hr hr1 hx, hclock] with p hp hFp
  simp only [Function.comp_apply, lbmContinuousPath_of_isTimeChangeClock hFp]
  let q : ContinuousPath ℂ := ⟨liouvilleBrownianPath F p, continuous_liouvilleBrownianPath hFp⟩
  have hq : ContinuousPath.exitTime (closure V) q = ContinuousPath.exitTime V q :=
    pathExitTime_comp_clockInverse_congr hFp hp.1
  have hfin : ContinuousPath.exitTime V q ≠ ⊤ := by
    change lbmExitTime F V p ≠ ⊤
    rw [HarmonicBalls.lbmExitTime_eq_clockValue hV hFp hp.2.ne]
    exact ENNReal.coe_ne_top
  change ContinuousPath.exitTime V (timeScalePath c q) ≠ ⊤ ∧
    ContinuousPath.exitTime (closure V) (timeScalePath c q) = ContinuousPath.exitTime V (timeScalePath c q)
  rw [exitTime_timeScalePath V hc q, exitTime_timeScalePath (closure V) hc q, hq]
  exact ⟨ENNReal.div_ne_top hfin (by exact_mod_cast hc), rfl⟩


/-- On one conull event of the original environment, every positive rescaling
of the field law has a finite crossing exit from each analytic subdisk, from
every starting point in that subdisk. -/
theorem ae_forall_scaledLBM_exitTime_subdisk {𝒮 : SpaceFillingSLEModel} {γ : ℝ}
    (hγ : 0 < γ) (hγ2 : γ < 2) {Ω : Type} [MeasurableSpace Ω]
    {S : MatedCRTEnv Ω} (hS : S.IsValid 𝒮 γ)
    {H : Ω → LQGMetric.DistC} (hH : Measurable H)
    (hrep : ∀ᵐ ω ∂S.P, ∀ χ : LQGMetric.TestC, S.hC ω χ = H ω χ) :
    ∀ᵐ ω ∂S.P, ∀ (U : Set ℂ) (φ : ℂ → ℂ), IsOpenDiscMap U φ →
      ∀ (r : ℝ), 0 < r → r < 1 → ∀ x ∈ φ '' ball 0 r, ∀ c : ℝ≥0, c ≠ 0 →
      ∀ᵐ p ∂(LatticeProb.timeScalePathKernel c (lbmPathLawField γ (LQGMetric.pairJ ⊤ (H ω))) x :
        Measure (ContinuousPath ℂ)),
        ContinuousPath.exitTime (φ '' ball 0 r) p ≠ ⊤ ∧
          ContinuousPath.exitTime (closure (φ '' ball 0 r)) p =
            ContinuousPath.exitTime (φ '' ball 0 r) p := by
  have hm0 := hS.m₀_pos hγ hγ2
  have hΛ := hS.ae_lbmLawFieldSelection_eq hH hrep
    (FirstPass.Derived.lbmLawContinuity_of_isValid γ hγ hγ2 Ω S hS)
  have hm : S.m₀ = lbmExitMedian γ := by
    rw [hS.m₀_eq_lawFieldExitMedian hH (measurable_lbmLawFieldSelection_coordCircleGood γ)
      (hΛ.mono fun ω h => h 0), hS.map_pairJ_eq_quantumConeCoordLaw hH hrep, lbmExitMedian]
  let m := (lbmExitMedian γ).toNNReal
  have hmpos : m ≠ 0 := by
    exact (Real.toNNReal_pos.mpr (hm ▸ hm0)).ne'
  filter_upwards [hΛ, hS.isLQGClock] with ω hω hclock
  intro U φ hφ r hr hr1 x hx c hc
  obtain ⟨hg, hK⟩ := hω x
  have hraw : (lbmPathLawField γ (LQGMetric.pairJ ⊤ (H ω)) x : Measure (ContinuousPath ℂ)) =
      (planarBrownianMotion x).map (fun p => timeScalePath m (lbmContinuousPath (S.clock ω) p)) := by
    rw [lbmPathLawField, rescaledLBMLawField_apply, ProbabilityMeasure.toMeasure_map, hK]
    exact AEMeasurable.map_map_of_aemeasurable (measurable_timeScalePath m).aemeasurable hg
  have hscaled :
      (LatticeProb.timeScalePathKernel c (lbmPathLawField γ (LQGMetric.pairJ ⊤ (H ω))) x :
        Measure (ContinuousPath ℂ)) =
      (planarBrownianMotion x).map (fun p => timeScalePath (m * c) (lbmContinuousPath (S.clock ω) p)) := by
    change Measure.map (timeScalePath c) (lbmPathLawField γ (LQGMetric.pairJ ⊤ (H ω)) x :
      Measure (ContinuousPath ℂ)) = _
    have he : AEMeasurable (fun p => timeScalePath m (lbmContinuousPath (S.clock ω) p))
        (planarBrownianMotion x) := (measurable_timeScalePath m).comp_aemeasurable hg
    rw [hraw, AEMeasurable.map_map_of_aemeasurable (measurable_timeScalePath c).aemeasurable he]
    apply congrArg (fun f => (planarBrownianMotion x).map f)
    funext p
    ext t
    simp only [Function.comp_apply, timeScalePath_apply, mul_assoc]
  rw [hscaled]
  exact hφ.ae_scaledClock_exitTime_subdisk hr hr1 hx hg (hclock x).2 (mul_ne_zero hmpos hc)

end MatedCRT
