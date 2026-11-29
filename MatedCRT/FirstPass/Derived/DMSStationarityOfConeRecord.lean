import MatedCRT.FirstPass.Derived.DMSPastFutureIndependenceOfExternal
import LatticeProb.Bonanno.MatedCRTHarmonic.GMSCase.Defs
import LatticeProb.Bonanno.MatedCRTHarmonic.MoTPort.Foundations.ConeMeasJoint

/-!
# Stationarity of the area-time recentring from the equality of the cone records

For a pair `p = (H, β)` of a field and a curve and a time `s`, with `b = β s` and `d` the radius
`max_{s ≤ u ≤ s + 1} ‖β u - b‖`, the cone record `coneRecord γ s p` is the pair
`(H(b + d ·) + Q log d, (β(s + ·) - b) / d)`. For `d > 0` it is the same curve-decorated quantum surface as
`(H, β(· + s))` (`isSameCurveDecoratedSurface_coneRecord`): the map `z ↦ b + d z` is a re-embedding. Since the
shift-and-recentre pair `lqgAreaTimeRecentre s p` is also the same curve-decorated quantum surface as
`(H, β(· + s))`, an event of `curveDecoratedSurfaceSigma γ univ` has the same indicator at `p`, at the
recentring of `p` and at the cone record, so the equality of the laws of the records at time `t` and at time `0`
gives the stationarity (1.9) of Duplantier–Miller–Sheffield (arXiv:1409.7055v4) for the area-time recentring
(`stationarity_of_coneRecord`).

## Main statements

* `segRadius`, `coneRecord`, `measurable_coneRecord`.
* `isSameCurveDecoratedSurface_coneRecord`: the cone record is a re-embedding of the shifted pair.
* `stationarity_of_coneRecord`: the stationarity clause from the equality of the laws of the records.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set

namespace MatedCRT

/-- The radius `max_{s ≤ u ≤ s + 1} ‖β u - β s‖` of the unit segment of `β` after time `s`. -/
def segRadius (s : ℝ) (β : C(ℝ, ℂ)) : ℝ :=
  sSup ((fun u => ‖β u - β s‖) '' Icc s (s + 1))

/-- The cone record at time `s` of `p = (H, β)`: with `b = β s` and `d = segRadius s β`, the pair
`(H(b + d ·) + Q log d, (β(s + ·) - b) / d)`. -/
def coneRecord (γ s : ℝ) (p : LQGMetric.DistC × C(ℝ, ℂ)) : LQGMetric.DistC × C(ℝ, ℂ) :=
  (LQGMetric.addConst (LQGMetric.affineComp (segRadius s p.2) (p.2 s) p.1)
      (MatedCRTHarmonic.MatedCRT.lqgQ γ * Real.log (segRadius s p.2)),
    ⟨fun u => ((segRadius s p.2 : ℝ) : ℂ)⁻¹ * (p.2 (s + u) - p.2 s), by fun_prop⟩)

theorem segRadius_eq (s : ℝ) (β : C(ℝ, ℂ)) :
    segRadius s β =
      ‖β.restrict (Icc s (s + 1)) - ContinuousMap.const (Icc s (s + 1)) (β s)‖ := by
  rw [ContinuousMap.norm_eq_iSup_norm, segRadius, sSup_image']
  rfl

theorem continuous_segRadius (s : ℝ) : Continuous (segRadius s) := by
  have h : segRadius s =
      fun β : C(ℝ, ℂ) => ‖β.restrict (Icc s (s + 1)) - ContinuousMap.const (Icc s (s + 1)) (β s)‖ :=
    funext (segRadius_eq s)
  rw [h]
  exact ((ContinuousMap.continuous_restrict _).sub
    (ContinuousMap.continuous_const'.comp (continuous_eval_const s))).norm

/-- Dilation about a centre is the composition of the dilation about the origin with the translation. -/
theorem affineComp_eq_affineComp_zero (r : ℝ) (z : ℂ) (h : LQGMetric.DistC) :
    LQGMetric.affineComp r z h = LQGMetric.affineComp r 0 (LQGMetric.affineComp 1 z h) := by
  ext φ
  simp only [LQGMetric.GFFInv.affineComp_apply]
  by_cases hr : r = 0
  · subst hr
    have h0 : ∀ w : ℂ, LQGMetric.testAffinePull 0 w = 0 := fun w => by
      simp [LQGMetric.testAffinePull]
    simp [h0]
  · have key : LQGMetric.testAffinePull 1 z (LQGMetric.testAffinePull r 0 φ) =
        LQGMetric.testAffinePull r z φ := by
      ext y
      rw [LQGMetric.testAffinePull_apply 1 z one_ne_zero, LQGMetric.testAffinePull_apply r 0 hr,
        LQGMetric.testAffinePull_apply r z hr]
      simp
    rw [key]
    simp

theorem measurable_coneRecord (γ s : ℝ) : Measurable (coneRecord γ s) := by
  have hseg : Measurable fun p : LQGMetric.DistC × C(ℝ, ℂ) => segRadius s p.2 :=
    (continuous_segRadius s).measurable.comp measurable_snd
  have hev : ∀ t : ℝ, Measurable fun p : LQGMetric.DistC × C(ℝ, ℂ) => p.2 t := fun t =>
    (continuous_eval_const t).measurable.comp measurable_snd
  have hin : Measurable fun p : LQGMetric.DistC × C(ℝ, ℂ) => LQGMetric.affineComp 1 (p.2 s) p.1 :=
    (MatedCRTHarmonic.GMSCase.measurable_affineComp_center 1).comp
      (measurable_fst.prodMk (hev s))
  have hfield : Measurable fun p : LQGMetric.DistC × C(ℝ, ℂ) =>
      LQGMetric.affineComp (segRadius s p.2) (p.2 s) p.1 := by
    have h : (fun p : LQGMetric.DistC × C(ℝ, ℂ) => LQGMetric.affineComp (segRadius s p.2) (p.2 s) p.1) =
        fun p => LQGMetric.affineComp (segRadius s p.2) 0 (LQGMetric.affineComp 1 (p.2 s) p.1) :=
      funext fun p => affineComp_eq_affineComp_zero _ _ _
    rw [h]
    exact MatedCRTHarmonic.MoTPort.ConeMeas.measurable_affineComp_joint.comp (hseg.prodMk hin)
  refine Measurable.prodMk ?_ ?_
  · exact LQGMetric.DFGPS.L219.measurable_addConst_of hfield
      ((Real.measurable_log.comp hseg).const_mul _)
  · refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
    exact (Complex.measurable_ofReal.comp hseg).inv.mul ((hev (s + t)).sub (hev s))

theorem isSameCurveDecoratedSurface_coneRecord (γ s : ℝ) (p : LQGMetric.DistC × C(ℝ, ℂ))
    (hd : 0 < segRadius s p.2) :
    IsSameCurveDecoratedSurface γ univ (DMSPastFuture.curveTimeShift s p) (coneRecord γ s p) := by
  have hd0 : (segRadius s p.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.ne'
  set d := segRadius s p.2 with hdd
  set b := p.2 s with hb
  let e : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ (d : ℂ) hd0).trans (Homeomorph.addLeft b)
  have hf : (e : ℂ → ℂ) = fun z => b + (d : ℂ) * z := rfl
  have hcurve : ∀ u, e ((coneRecord γ s p).2 u) = (DMSPastFuture.curveTimeShift s p).2 u := by
    intro u
    show b + (d : ℂ) * ((d : ℂ)⁻¹ * (p.2 (s + u) - b)) = p.2 (u + s)
    rw [← mul_assoc, mul_inv_cancel₀ hd0, one_mul, add_sub_cancel, add_comm]
  have hderiv : ∀ x : ℂ, deriv (e : ℂ → ℂ) x = (d : ℂ) := fun x => by
    rw [hf]
    simp
  have hnorm : ∀ x : ℂ, ‖deriv (e : ℂ → ℂ) x‖ = d := fun x => by
    rw [hderiv, Complex.norm_real, Real.norm_of_nonneg hd.le]
  have himg : (e : ℂ → ℂ) '' ((coneRecord γ s p).2 '' univ) =
      (DMSPastFuture.curveTimeShift s p).2 '' univ := by
    rw [image_image]
    have h : (fun u => e ((coneRecord γ s p).2 u)) = ⇑(DMSPastFuture.curveTimeShift s p).2 :=
      funext hcurve
    rw [h]
  refine ⟨e, fun t _ => hcurve t, e.injective.injOn, e.continuous.continuousOn, ?_, ?_, ?_⟩
  · rw [hf]
    exact (by fun_prop : Differentiable ℂ fun z : ℂ => b + (d : ℂ) * z).differentiableOn
  · rw [← himg]
    exact e.image_interior _
  · intro φ ψ hφ hψ hψ0
    have hψeq : ψ = (d ^ 2)⁻¹ • LQGMetric.testAffinePull d b φ := by
      ext y
      show ψ y = (d ^ 2)⁻¹ * (LQGMetric.testAffinePull d b φ y)
      rw [LQGMetric.testAffinePull_apply d b hd.ne']
      by_cases hy : y ∈ (e : ℂ → ℂ) '' interior ((coneRecord γ s p).2 '' univ)
      · obtain ⟨x, hx, rfl⟩ := hy
        have hx' := hψ x hx
        rw [hnorm x] at hx'
        have hxe : ((e : ℂ → ℂ) x - b) / (d : ℂ) = x := by
          show (b + (d : ℂ) * x - b) / (d : ℂ) = x
          rw [add_sub_cancel_left]
          exact mul_div_cancel_left₀ x hd0
        rw [hxe, ← hx']
        have hdne : d ≠ 0 := hd.ne'
        field_simp
      · rw [hψ0 y hy]
        have hnot : (y - b) / (d : ℂ) ∉ tsupport (φ : ℂ → ℝ) := fun hm =>
          hy ⟨(y - b) / (d : ℂ), hφ hm, by
            show b + (d : ℂ) * ((y - b) / (d : ℂ)) = y
            field_simp
            ring⟩
        rw [image_eq_zero_of_notMem_tsupport hnot]
        simp
    have hint : ∫ x, Real.log ‖deriv (e : ℂ → ℂ) x‖ * φ x = Real.log d * ∫ x, φ x := by
      simp_rw [hnorm]
      exact integral_const_mul _ _
    show LQGMetric.addConst (LQGMetric.affineComp d b p.1)
        (MatedCRTHarmonic.MatedCRT.lqgQ γ * Real.log d) φ =
      p.1 ψ + MatedCRTHarmonic.MatedCRT.lqgQ γ * ∫ x, Real.log ‖deriv (e : ℂ → ℂ) x‖ * φ x
    rw [LQGMetric.GFFInv.addConst_apply, LQGMetric.GFFInv.affineComp_apply, hint, hψeq, map_smul,
      smul_eq_mul]
    ring

theorem stationarity_of_coneRecord (γ : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (H : Ω → LQGMetric.DistC) (η' : Ω → C(ℝ, ℂ)) (hH : Measurable H) (hη : Measurable η')
    (hd : ∀ s : ℝ, ∀ᵐ ω ∂P, 0 < segRadius s (η' ω))
    (hR : ∀ t : ℝ, P.map (fun ω => coneRecord γ t (H ω, η' ω)) =
      P.map (fun ω => coneRecord γ 0 (H ω, η' ω))) :
    ∀ t : ℝ, ∀ A : Set (LQGMetric.DistC × C(ℝ, ℂ)), MeasurableSet[curveDecoratedSurfaceSigma γ univ] A →
      P ((fun ω => (H ω, η' ω)) ⁻¹' A) = P ((fun ω => lqgAreaTimeRecentre t (H ω, η' ω)) ⁻¹' A) := by
  intro t A hA
  have hmeas : ∀ s : ℝ, Measurable fun ω => coneRecord γ s (H ω, η' ω) := fun s =>
    (measurable_coneRecord γ s).comp (hH.prodMk hη)
  have hrec : ∀ s : ℝ, ∀ᵐ ω ∂P, (lqgAreaTimeRecentre s (H ω, η' ω) ∈ A ↔
      coneRecord γ s (H ω, η' ω) ∈ A) := fun s => by
    filter_upwards [hd s] with ω hω
    exact (hA.2 _ _ (DMSPastFuture.isSameCurveDecoratedSurface_recentre γ univ s _)).symm.trans
      (hA.2 _ _ (isSameCurveDecoratedSurface_coneRecord γ s _ hω))
  have hzero : ∀ᵐ ω ∂P, ((H ω, η' ω) ∈ A ↔ coneRecord γ 0 (H ω, η' ω) ∈ A) := by
    filter_upwards [hd 0] with ω hω
    have h0 : DMSPastFuture.curveTimeShift 0 (H ω, η' ω) = (H ω, η' ω) :=
      Prod.ext rfl (ContinuousMap.ext fun u => by simp [DMSPastFuture.curveTimeShift,
        DMSPastFuture.timeShiftCurve])
    have := hA.2 _ _ (isSameCurveDecoratedSurface_coneRecord γ 0 (H ω, η' ω) hω)
    rwa [h0] at this
  calc P ((fun ω => (H ω, η' ω)) ⁻¹' A)
      = P ((fun ω => coneRecord γ 0 (H ω, η' ω)) ⁻¹' A) :=
        measure_congr (Filter.eventuallyEqSet_iff.2 (hzero.mono fun ω h => h))
    _ = P.map (fun ω => coneRecord γ 0 (H ω, η' ω)) A := (Measure.map_apply (hmeas 0) hA.1).symm
    _ = P.map (fun ω => coneRecord γ t (H ω, η' ω)) A := by rw [hR t]
    _ = P ((fun ω => coneRecord γ t (H ω, η' ω)) ⁻¹' A) := Measure.map_apply (hmeas t) hA.1
    _ = P ((fun ω => lqgAreaTimeRecentre t (H ω, η' ω)) ⁻¹' A) :=
        measure_congr (Filter.eventuallyEqSet_iff.2 ((hrec t).mono fun ω h => h.symm))

end MatedCRT
