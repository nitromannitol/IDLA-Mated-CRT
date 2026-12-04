import MatedCRT.FirstPass.Derived.InteriorIntervalSubchart
import MatedCRT.FirstPass.Derived.InteriorIntervalSpeedDecoder
import MatedCRT.FirstPass.Derived.WindowChartBGJointConvergence
import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Measurable lifetime laws for smaller window charts

The closed subdisk code is a continuous function of the open-disc code.
Distances to its compact image and boundary give a Borel signed gap, which
allows the lifetime law to be read from a path-law family and a starting mark.
-/

set_option autoImplicit false

open Filter MarkovProcess MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace MatedCRT

/-- Extend the closed subdisk code by retracting the plane to the closed unit disk. -/
noncomputable def interiorSubdiskMap (r : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (Φ : C(ℂ, ℂ)) : C(ℂ, ℂ) :=
  Φ.comp ⟨fun w => discToPlane ((r : ℂ) * discRetract w),
    continuousOn_discToPlane.comp_continuous (continuous_const.mul discRetract.continuous) (by
      intro w
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (discRetract_mem w)) hr.le).trans_lt
        (by simpa using hr1))⟩

theorem continuous_interiorSubdiskMap (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    Continuous (interiorSubdiskMap r hr hr1) :=
  ContinuousMap.continuous_precomp _

theorem interiorSubdiskMap_apply_of_mem (r : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (Φ : C(ℂ, ℂ)) {w : ℂ} (hw : w ∈ closedBall 0 1) :
    interiorSubdiskMap r hr hr1 Φ w = Φ (discToPlane ((r : ℂ) * w)) := by
  change Φ (discToPlane ((r : ℂ) * discRetract w)) = _
  rw [discRetract_of_mem hw]

theorem IsOpenDiscMap.isDiscMap_interiorSubdiskMap {Φ : C(ℂ, ℂ)} {U : Set ℂ}
    (h : IsOpenDiscMap U (Φ ∘ discToPlane)) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    IsDiscMap ((Φ ∘ discToPlane) '' ball 0 r) (interiorSubdiskMap r hr hr1 Φ) := by
  have hd := h.isDiscMap_subdisk hr hr1
  have heq : EqOn (interiorSubdiskMap r hr hr1 Φ)
      (fun w => (Φ ∘ discToPlane) ((r : ℂ) * w)) (closedBall 0 1) :=
    fun _ hw => interiorSubdiskMap_apply_of_mem r hr hr1 Φ hw
  refine ⟨(interiorSubdiskMap r hr hr1 Φ).continuous.continuousOn, hd.injOn.congr heq.symm,
    hd.differentiableOn.congr (fun _ hw => heq (ball_subset_closedBall hw)), ?_, ?_⟩
  · exact (heq.mono ball_subset_closedBall).image_eq.trans hd.image_ball
  · exact (heq.mono sphere_subset_closedBall).image_eq.trans hd.image_sphere

theorem measurableSet_mem_discImage (z : ℂ) :
    MeasurableSet {Φ : C(ℂ, ℂ) | z ∈ Φ '' ball (0 : ℂ) 1} := by
  have hball : ball (0 : ℂ) 1 = ⋃ n, closedBall (0 : ℂ) (subWindowRadius n) := by
    ext w
    simp only [mem_iUnion, mem_ball_zero_iff, mem_closedBall_zero_iff]
    exact ⟨fun hw => (exists_lt_subWindowRadius hw).imp fun _ h => h.le,
      fun ⟨n, hn⟩ => hn.trans_lt (subWindowRadius_lt_one n)⟩
  rw [hball]
  have heq : {Φ : C(ℂ, ℂ) | z ∈ Φ '' ⋃ n, closedBall (0 : ℂ) (subWindowRadius n)} =
      ⋃ n, {Φ : C(ℂ, ℂ) | ∃ w ∈ closedBall (0 : ℂ) (subWindowRadius n), Φ w = z} := by
    ext Φ
    simp only [image_iUnion, mem_ofPred_eq, mem_iUnion, mem_image]
  rw [heq]
  exact MeasurableSet.iUnion fun n =>
    (isClosed_setOf_exists_mem_of_isCompact (isCompact_closedBall (0 : ℂ) (subWindowRadius n))
      (P := fun (Φ : C(ℂ, ℂ)) (w : ℂ) => Φ w = z)
      (isClosed_eq continuous_eval (continuous_const (y := z)))).measurableSet

open Classical in
private theorem signedGap_apply_of_isDiscMap {U : Set ℂ} {Φ : C(ℂ, ℂ)}
    (h : IsDiscMap U Φ) (z : ℂ) :
    signedGap U z = (if z ∈ Φ '' ball (0 : ℂ) 1 then infDist z (Φ '' sphere 0 1) else 0)
      - infDist z (Φ '' closedBall 0 1) := by
  classical
  rw [signedGap_apply, h.image_closedBall, h.image_ball, h.image_sphere]
  congr 1
  by_cases hz : z ∈ U
  · rw [ite_eq_left hz]
    exact infDist_compl_eq_infDist_frontier h.isOpen (h.image_sphere ▸
      ((show (sphere (0 : ℂ) 1).Nonempty from ⟨1, mem_sphere_zero_iff_norm.mpr norm_one⟩).image Φ)) hz
  · rw [ite_eq_right hz]
    exact infDist_zero_of_mem hz

/-- Signed gap of the charted subdisk, with a constant gap for a failed window chart. -/
noncomputable def interiorSubdiskGap (a u b r : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (η : C(ℝ, ℂ)) : C(ℂ, ℝ) := by
  classical
  let Φ := openWindowDiscCode a u b η
  exact if (η, Φ) ∈ openWindowDiscMapGraph a u b then
    signedGap (interiorSubdiskMap r hr hr1 Φ '' ball 0 1) else -1

theorem measurable_interiorSubdiskGap (a u b r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    Measurable (interiorSubdiskGap a u b r hr hr1) := by
  classical
  let Φ := openWindowDiscCode a u b
  let F := fun η => interiorSubdiskMap r hr hr1 (Φ η)
  have hΦ : Measurable Φ := measurable_openWindowDiscCode a u b
  have hF : Measurable F := (continuous_interiorSubdiskMap r hr hr1).measurable.comp hΦ
  have hgood : MeasurableSet {η : C(ℝ, ℂ) | (η, Φ η) ∈ openWindowDiscMapGraph a u b} :=
    (measurableSet_openWindowDiscMapGraph a u b).preimage (measurable_id.prodMk hΦ)
  refine ContinuousMap.measurable_iff_eval.mpr fun z => ?_
  have hball := (continuous_infDist_image (isCompact_closedBall (0 : ℂ) 1)
    ⟨0, mem_closedBall_self zero_le_one⟩ z).measurable.comp hF
  have hcircle := (continuous_infDist_image (isCompact_sphere (0 : ℂ) 1)
    ⟨1, mem_sphere_zero_iff_norm.mpr norm_one⟩ z).measurable.comp hF
  have heq : (fun η => interiorSubdiskGap a u b r hr hr1 η z) = fun η =>
      if (η, Φ η) ∈ openWindowDiscMapGraph a u b then
        (if z ∈ F η '' ball (0 : ℂ) 1 then infDist z (F η '' sphere 0 1) else 0)
          - infDist z (F η '' closedBall 0 1) else -1 := by
    funext η
    by_cases hη : (η, Φ η) ∈ openWindowDiscMapGraph a u b
    · have hdisc := hη.isOpenDiscMap.isDiscMap_interiorSubdiskMap hr hr1
      rw [ite_eq_left hη]
      unfold interiorSubdiskGap
      change (if (η, Φ η) ∈ openWindowDiscMapGraph a u b then
        signedGap (F η '' ball 0 1) else -1) z = _
      rw [ite_eq_left hη, hdisc.image_ball]
      simpa only [hdisc.image_ball] using signedGap_apply_of_isDiscMap hdisc z
    · simp [interiorSubdiskGap, Φ, hη]
  rw [heq]
  exact Measurable.ite hgood
    ((Measurable.ite ((measurableSet_mem_discImage z).preimage hF) hcircle measurable_const).sub hball)
    measurable_const


/-- The charted open subdisk has the expected signed distance on the valid chart event. -/
theorem interiorSubdiskGap_eq_of_mem {a u b r : ℝ} {hr : 0 < r} {hr1 : r < 1}
    {η : C(ℝ, ℂ)} (hη : (η, openWindowDiscCode a u b η) ∈ openWindowDiscMapGraph a u b) :
    interiorSubdiskGap a u b r hr hr1 η = signedGap (openWindowDiscMap a u b η '' ball 0 r) := by
  unfold interiorSubdiskGap
  rw [ite_eq_left hη, (hη.isOpenDiscMap.isDiscMap_interiorSubdiskMap hr hr1).image_ball]
  rfl

private abbrev LimitExitInput := C(ℂ, ℝ) × (C(ℂ, ℂ) × PathLawFamily)

private noncomputable def interiorLimitDrawPath : Kernel (LimitExitInput × ℂ) (ContinuousPath ℂ) := by
  let law := fun q : LimitExitInput × ℂ => q.1.2.2 (q.1.2.1 q.2)
  have h : Measurable law := continuous_eval.measurable.comp
    (((measurable_snd.comp measurable_snd).comp measurable_fst).prodMk
      (continuous_eval.measurable.comp
        (((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk measurable_snd)))
  exact ⟨fun q => (law q : Measure (ContinuousPath ℂ)), measurable_subtype_coe.comp h⟩

private instance : IsMarkovKernel interiorLimitDrawPath :=
  ⟨fun q => (q.1.2.2 (q.1.2.1 q.2)).property⟩

/-- A starting mark is mapped by the chart and its limiting path is stopped at the
exit from the coded domain. -/
noncomputable def interiorLimitExitKernel (ρ : ProbabilityMeasure ℂ) :
    Kernel (C(ℂ, ℝ) × (C(ℂ, ℂ) × PathLawFamily)) ℝ≥0∞ :=
  let withGap := (Kernel.deterministic (fun q : LimitExitInput × ℂ => q.1.1)
    (measurable_fst.comp measurable_fst)) ×ₖ interiorLimitDrawPath
  (withGap.map (fun q => ContinuousPath.exitTime (gapDomain q.1) q.2)) ∘ₖ
    (Kernel.deterministic id measurable_id ×ₖ Kernel.const LimitExitInput (ρ : Measure ℂ))

instance interiorLimitExitKernel_isMarkovKernel (ρ : ProbabilityMeasure ℂ) :
    IsMarkovKernel (interiorLimitExitKernel ρ) := by
  unfold interiorLimitExitKernel
  have := Kernel.IsMarkovKernel.map
    ((Kernel.deterministic (fun q : LimitExitInput × ℂ => q.1.1)
      (measurable_fst.comp measurable_fst)) ×ₖ interiorLimitDrawPath) measurable_exitTime_gapDomain
  infer_instance

/-- The limiting mixed lifetime experiment, as a Borel probability law. -/
noncomputable def interiorLimitExitLaw (ρ : ProbabilityMeasure ℂ)
    (q : C(ℂ, ℝ) × (C(ℂ, ℂ) × PathLawFamily)) : ProbabilityMeasure ℝ≥0∞ :=
  ⟨interiorLimitExitKernel ρ q, inferInstance⟩

theorem measurable_interiorLimitExitLaw (ρ : ProbabilityMeasure ℂ) :
    Measurable (interiorLimitExitLaw ρ) := by
  change Measurable (fun q => (⟨interiorLimitExitKernel ρ q, _⟩ : ProbabilityMeasure ℝ≥0∞))
  refine Measurable.subtype_mk ?_
  exact (interiorLimitExitKernel ρ).measurable


/-- Integration against the mixed lifetime law is iterated integration over
the starting mark and the corresponding limiting quenched path. -/
theorem lintegral_interiorLimitExitLaw (ρ : ProbabilityMeasure ℂ)
    (D : C(ℂ, ℝ)) (Φ : C(ℂ, ℂ)) (K : PathLawFamily) {g : ℝ≥0∞ → ℝ≥0∞}
    (hg : Measurable g) :
    (∫⁻ t, g t ∂(interiorLimitExitLaw ρ (D, Φ, K) : Measure ℝ≥0∞)) =
      ∫⁻ w, ∫⁻ p, g (ContinuousPath.exitTime (gapDomain D) p)
        ∂(K (Φ w) : Measure (ContinuousPath ℂ)) ∂(ρ : Measure ℂ) := by
  change (∫⁻ t, g t ∂interiorLimitExitKernel ρ (D, Φ, K)) = _
  unfold interiorLimitExitKernel
  rw [Kernel.lintegral_comp _ _ _ hg]
  let H := fun a : C(ℂ, ℝ) × ContinuousPath ℂ => g (ContinuousPath.exitTime (gapDomain a.1) a.2)
  have hH : Measurable H := hg.comp measurable_exitTime_gapDomain
  let κ := Kernel.deterministic (fun q : LimitExitInput × ℂ => q.1.1)
    (measurable_fst.comp measurable_fst) ×ₖ interiorLimitDrawPath
  let start := Kernel.deterministic id measurable_id ×ₖ Kernel.const LimitExitInput (ρ : Measure ℂ)
  let q₀ : LimitExitInput := (D, Φ, K)
  change (∫⁻ q, (∫⁻ a, g a ∂κ.map (fun p => ContinuousPath.exitTime (gapDomain p.1) p.2) q)
    ∂start q₀) = _
  calc
    _ = ∫⁻ q, (∫⁻ a, H a ∂κ q) ∂start q₀ := by
      apply lintegral_congr
      intro q
      exact Kernel.lintegral_map κ measurable_exitTime_gapDomain q hg
    _ = ∫⁻ w, ∫⁻ a, H a ∂κ (q₀, w) ∂(ρ : Measure ℂ) :=
      Kernel.lintegral_deterministic_prod (g := fun q => ∫⁻ a, H a ∂κ q)
        measurable_id _ _ hH.lintegral_kernel
    _ = _ := by
      apply lintegral_congr
      intro w
      exact Kernel.lintegral_deterministic_prod (measurable_fst.comp measurable_fst)
        interiorLimitDrawPath (q₀, w) hH


/-- Once the Green scalar is identified with the mean of the raw mixed
experiment, the same decoder recovers any positive admissible rescaling. -/
theorem interiorLimitExitSpeed_eq_of_rawMean (ρ : ProbabilityMeasure ℂ)
    (D : C(ℂ, ℝ)) (Φ : C(ℂ, ℂ)) {K₀ K : PathLawFamily}
    {median c : ℝ≥0} {A : ℝ≥0∞} (hm : 0 < median) (hc : 0 < c)
    (hA : 0 < A) (hAf : A < ⊤)
    (hscale : ∀ z, K z = LatticeProb.timeScalePathKernel (c * median) K₀ z)
    (hAraw : A = ∫⁻ t, t ∂(interiorLimitExitLaw ρ (D, Φ, K₀) : Measure ℝ≥0∞)) :
    interiorExitSpeed median A (interiorLimitExitLaw ρ (D, Φ, K) : Measure ℝ≥0∞) = (c : ℝ) := by
  apply interiorExitSpeed_eq_of_mean hm hc hA hAf
  have hid : Measurable (fun t : ℝ≥0∞ => t) := measurable_id
  rw [lintegral_interiorLimitExitLaw ρ D Φ K hid, hAraw,
    lintegral_interiorLimitExitLaw ρ D Φ K₀ hid]
  have hU := isOpen_gapDomain D
  have hm₀ := (ContinuousPath.measurable_exitTime (gapDomain D) hU).lintegral_kernel
    (κ := interiorLimitDrawPath)
  have hprod : Measurable (Prod.mk (D, Φ, K₀) : ℂ → LimitExitInput × ℂ) := measurable_prodMk_left
  have hmeas : Measurable (fun w =>
      ∫⁻ p, ContinuousPath.exitTime (gapDomain D) p ∂(K₀ (Φ w) : Measure (ContinuousPath ℂ))) :=
    hm₀.comp hprod
  calc
    _ = ∫⁻ w, (∫⁻ p, ContinuousPath.exitTime (gapDomain D) p
        ∂(K₀ (Φ w) : Measure (ContinuousPath ℂ))) / (↑(c * median) : ℝ≥0∞) ∂(ρ : Measure ℂ) := by
      apply lintegral_congr
      intro w
      rw [hscale]
      exact lintegral_exitTime_map_timeScalePath hU _ (mul_ne_zero hc.ne' hm.ne')
    _ = _ := by
      simp only [ENNReal.coe_mul, div_eq_mul_inv]
      exact lintegral_mul_const _ hmeas

end MatedCRT
