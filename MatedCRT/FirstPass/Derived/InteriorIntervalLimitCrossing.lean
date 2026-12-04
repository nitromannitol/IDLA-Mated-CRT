import MatedCRT.FirstPass.Derived.InteriorIntervalLimitLaw
import MatedCRT.FirstPass.Derived.InteriorIntervalClockCrossing

/-!
# Crossing of the interior subdisk on the joint limit

On a joint limit of (field coordinates, `E`, curve, walk laws), almost every path of the Liouville Brownian law
from `η(u)` leaves `{interiorSubdiskGap ≥ 0}` no later than the analytic subdisk of the window component.
The subdisk crossing is proved at the environment level, so no regularity of the window boundary is needed.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric MarkovProcess
open _root_.HarmonicBalls
open scoped NNReal ENNReal BoundedContinuousFunction Distributions
open MatedCRT.FirstPass.Derived (LQGData)

namespace MatedCRT

private theorem timeScalePathKernel_one_apply' (K : ℂ → ProbabilityMeasure (ContinuousPath ℂ)) (z : ℂ) :
    LatticeProb.timeScalePathKernel 1 K z = K z := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [LatticeProb.timeScalePathKernel, ProbabilityMeasure.toMeasure_map]
  have h1 : (LatticeProb.timeScalePath 1 : ContinuousPath ℂ → ContinuousPath ℂ) = id :=
    funext fun f => ContinuousMap.ext fun t => by simp
  rw [h1, Measure.map_id]

/-- Off the good chart event, every path crosses: the gap is the constant `-1`. -/
private theorem crossing_interiorSubdiskGap_of_not_mem {a u b r : ℝ} {hr : 0 < r} {hr1 : r < 1}
    {η : C(ℝ, ℂ)} (hη : (η, openWindowDiscCode a u b η) ∉ openWindowDiscMapGraph a u b)
    (x : ContinuousPath ℂ) :
    ContinuousPath.exitTime {z | 0 ≤ interiorSubdiskGap a u b r hr hr1 η z} x ≤
      ContinuousPath.exitTime (gapDomain (interiorSubdiskGap a u b r hr hr1 η)) x := by
  have hD : interiorSubdiskGap a u b r hr hr1 η = ContinuousMap.const ℂ (-1) := by
    unfold interiorSubdiskGap
    rw [ite_eq_right hη]
    ext z
    simp
  have h0 : x 0 ∉ {z | 0 ≤ interiorSubdiskGap a u b r hr hr1 η z} := by
    intro h
    have h' : (0 : ℝ) ≤ interiorSubdiskGap a u b r hr hr1 η (x 0) := h
    rw [hD, ContinuousMap.const_apply] at h'
    norm_num at h'
  calc ContinuousPath.exitTime {z | 0 ≤ interiorSubdiskGap a u b r hr hr1 η z} x ≤ ((0 : ℝ≥0) : ℝ≥0∞) :=
        GapExit.pathExitTime_le_of_notMem h0
    _ ≤ _ := by simp

/-- On the good chart event, the subdisk crossing of the environment gives the crossing for the gap. -/
private theorem crossing_interiorSubdiskGap_of_mem {a u b r : ℝ} {hr : 0 < r} {hr1 : r < 1}
    {η : C(ℝ, ℂ)} (hη : (η, openWindowDiscCode a u b η) ∈ openWindowDiscMapGraph a u b)
    {μ : Measure (ContinuousPath ℂ)}
    (hμ : ∀ᵐ p ∂μ, ContinuousPath.exitTime (openWindowDiscMap a u b η '' ball 0 r) p ≠ ⊤ ∧
      ContinuousPath.exitTime (closure (openWindowDiscMap a u b η '' ball 0 r)) p =
        ContinuousPath.exitTime (openWindowDiscMap a u b η '' ball 0 r) p) :
    ∀ᵐ f ∂μ, ContinuousPath.exitTime {w | 0 ≤ interiorSubdiskGap a u b r hr hr1 η w} f ≤
      ContinuousPath.exitTime (gapDomain (interiorSubdiskGap a u b r hr hr1 η)) f := by
  have hN := isNormalizedOpenDiscMap_openWindowDiscMap (a := a) (u := u) (b := b) ⟨_, hη⟩
  set V := openWindowDiscMap a u b η '' ball 0 r with hVdef
  have hVopen : IsOpen V := (hN.isOpenDiscMap.isDiscMap_subdisk hr hr1).isOpen
  have hVsub : V ⊆ windowDomain η a u b := by
    rw [← hN.isOpenDiscMap.image_ball]
    exact image_mono (ball_subset_ball hr1.le)
  have hVc : (Vᶜ).Nonempty := by
    rw [nonempty_compl]
    intro h
    have hb : Bornology.IsBounded V := (isBounded_windowDomain η a u b).subset hVsub
    rw [h] at hb
    exact NormedSpace.unbounded_univ ℂ ℂ hb
  have hVne : V.Nonempty := ⟨η u, ⟨0, by simpa using hr, hN.apply_zero⟩⟩
  have hgap := interiorSubdiskGap_eq_of_mem (hr := hr) (hr1 := hr1) hη
  filter_upwards [hμ] with f hf
  rw [hgap, gapDomain_signedGap hVopen hVc]
  calc ContinuousPath.exitTime {w | 0 ≤ signedGap V w} f ≤ ContinuousPath.exitTime (closure V) f :=
        GapExit.pathExitTime_mono (setOf_nonneg_signedGap_subset hVne) f
    _ = ContinuousPath.exitTime V f := hf.2

/-- **Crossing of the interior subdisk on the joint limit, for the Liouville Brownian law.** For `ν''`-almost every
sample `q`, almost every path under the rescaled Liouville Brownian law of the field of `q` from `η(u)` leaves
`{interiorSubdiskGap ≥ 0}` no later than the subdisk `{interiorSubdiskGap > 0}`. -/
theorem ae_jointLimit_interiorSubdiskGap_crossing {𝒮 : SpaceFillingSLEModel} {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    {Ω : Type} [MeasurableSpace Ω] {S : MatedCRTEnv Ω} (hS : S.IsValid 𝒮 γ)
    {η' : Ω → C(ℝ, ℂ)} (hη' : Measurable η') {H : Ω → LQGMetric.DistC} (hH : Measurable H)
    (hrep : ∀ᵐ ω ∂S.P, ∀ φ : LQGMetric.TestC, S.hC ω φ = H ω φ)
    {E : Ω → LQGData} (hE : Measurable E) {Z : ℕ → Ω → PathLawFamily}
    {ν'' : Measure JointSample} [IsProbabilityMeasure ν'']
    (hconv : ∀ f : JointSample →ᵇ ℝ,
      Tendsto (fun n => ∫ ω, f (((LQGMetric.pairJ ⊤ (H ω), E ω), η' ω), Z n ω) ∂S.P) atTop
        (𝓝 (∫ q, f q ∂ν'')))
    (a u b r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    ∀ᵐ q ∂ν'', ∀ᵐ f ∂(lbmPathLawField γ q.1.1.1 (q.1.2 u) : Measure (ContinuousPath ℂ)),
      ContinuousPath.exitTime {w | 0 ≤ interiorSubdiskGap a u b r hr hr1 q.1.2 w} f ≤
        ContinuousPath.exitTime (gapDomain (interiorSubdiskGap a u b r hr hr1 q.1.2)) f := by
  have := hS.isProbabilityMeasure
  have : PolishSpace C(ℝ, ℂ) := LatticeProb.polishSpace_continuousMap ℝ ℂ
  let Data := ((LQGMetric.CoordJ → ℝ) × LQGData) × C(ℝ, ℂ)
  have hD : Measurable fun ω => (((LQGMetric.pairJ ⊤ (H ω), E ω), η' ω) : Data) :=
    ((measurable_pairJ_top.comp hH).prodMk hE).prodMk hη'
  have hmarg : ν''.map Prod.fst = S.P.map fun ω => (((LQGMetric.pairJ ⊤ (H ω), E ω), η' ω) : Data) :=
    FirstPass.Derived.map_fst_eq_map_of_tendsto_integral hD hconv
  have hκP : Measurable fun x : Data => (lbmPathLawField γ x.1.1 (x.2 u) : ProbabilityMeasure (ContinuousPath ℂ)) :=
    continuous_eval.measurable.comp (((measurable_lbmPathLawField γ).comp (measurable_fst.comp measurable_fst)).prodMk
      ((continuous_eval_const u).measurable.comp measurable_snd))
  let κ : Kernel Data (ContinuousPath ℂ) :=
    ⟨fun x => (lbmPathLawField γ x.1.1 (x.2 u) : Measure (ContinuousPath ℂ)), measurable_subtype_coe.comp hκP⟩
  have : IsMarkovKernel κ := ⟨fun x => by
    show IsProbabilityMeasure (lbmPathLawField γ x.1.1 (x.2 u) : Measure (ContinuousPath ℂ))
    infer_instance⟩
  have hG : Measurable fun p : Data × ContinuousPath ℂ => interiorSubdiskGap a u b r hr hr1 p.1.2 :=
    (measurable_interiorSubdiskGap a u b r hr hr1).comp (measurable_snd.comp measurable_fst)
  have hT : MeasurableSet {p : Data × ContinuousPath ℂ | ¬ (ContinuousPath.exitTime
      {w | 0 ≤ interiorSubdiskGap a u b r hr hr1 p.1.2 w} p.2 ≤
        ContinuousPath.exitTime (gapDomain (interiorSubdiskGap a u b r hr hr1 p.1.2)) p.2)} :=
    (measurableSet_le (measurable_exitTime_setOf_nonneg.comp (hG.prodMk measurable_snd))
      (measurable_exitTime_gapDomain.comp (hG.prodMk measurable_snd))).compl
  have hQ : MeasurableSet {x : Data | κ x (Prod.mk x ⁻¹' {p : Data × ContinuousPath ℂ | ¬ (ContinuousPath.exitTime
      {w | 0 ≤ interiorSubdiskGap a u b r hr hr1 p.1.2 w} p.2 ≤
        ContinuousPath.exitTime (gapDomain (interiorSubdiskGap a u b r hr hr1 p.1.2)) p.2)}) = 0} :=
    (Kernel.measurable_kernel_prodMk_left hT) (measurableSet_singleton 0)
  have hsrc : ∀ᵐ x ∂(S.P.map fun ω => (((LQGMetric.pairJ ⊤ (H ω), E ω), η' ω) : Data)),
      κ x (Prod.mk x ⁻¹' {p : Data × ContinuousPath ℂ | ¬ (ContinuousPath.exitTime
        {w | 0 ≤ interiorSubdiskGap a u b r hr hr1 p.1.2 w} p.2 ≤
          ContinuousPath.exitTime (gapDomain (interiorSubdiskGap a u b r hr hr1 p.1.2)) p.2)}) = 0 := by
    refine (ae_map_iff hD.aemeasurable hQ).2 ?_
    filter_upwards [ae_forall_scaledLBM_exitTime_subdisk hγ hγ2 hS hH hrep] with ω hω
    have hcr : ∀ᵐ f ∂(lbmPathLawField γ (LQGMetric.pairJ ⊤ (H ω)) (η' ω u) : Measure (ContinuousPath ℂ)),
        ContinuousPath.exitTime {w | 0 ≤ interiorSubdiskGap a u b r hr hr1 (η' ω) w} f ≤
          ContinuousPath.exitTime (gapDomain (interiorSubdiskGap a u b r hr hr1 (η' ω))) f := by
      by_cases hη : (η' ω, openWindowDiscCode a u b (η' ω)) ∈ openWindowDiscMapGraph a u b
      · have hN := isNormalizedOpenDiscMap_openWindowDiscMap (a := a) (u := u) (b := b) ⟨_, hη⟩
        have hx : η' ω u ∈ openWindowDiscMap a u b (η' ω) '' ball 0 r :=
          ⟨0, by simpa using hr, hN.apply_zero⟩
        have h1 := hω _ _ hN.isOpenDiscMap r hr hr1 _ hx 1 one_ne_zero
        have h1' : ∀ᵐ p ∂(lbmPathLawField γ (LQGMetric.pairJ ⊤ (H ω)) (η' ω u) : Measure (ContinuousPath ℂ)),
            ContinuousPath.exitTime (openWindowDiscMap a u b (η' ω) '' ball 0 r) p ≠ ⊤ ∧
              ContinuousPath.exitTime (closure (openWindowDiscMap a u b (η' ω) '' ball 0 r)) p =
                ContinuousPath.exitTime (openWindowDiscMap a u b (η' ω) '' ball 0 r) p := by
          rw [timeScalePathKernel_one_apply'] at h1
          exact h1
        exact crossing_interiorSubdiskGap_of_mem hη h1'
      · exact ae_of_all _ fun f => crossing_interiorSubdiskGap_of_not_mem hη f
    exact ae_iff.1 hcr
  rw [← hmarg] at hsrc
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hsrc] with q hq
  exact ae_iff.2 hq

/-- **Almost every limiting path crosses the interior subdisk.** If moreover the joint limit is almost surely a
linear time change of the Liouville Brownian law field, then for `ν''`-almost every sample `q`, almost every path
under the limiting law `q.2 (η(u))` leaves `{interiorSubdiskGap ≥ 0}` no later than the subdisk. -/
theorem ae_jointLimit_interiorSubdisk_crossing_of_speed {𝒮 : SpaceFillingSLEModel} {γ : ℝ} (hγ : 0 < γ)
    (hγ2 : γ < 2)
    {Ω : Type} [MeasurableSpace Ω] {S : MatedCRTEnv Ω} (hS : S.IsValid 𝒮 γ)
    {η' : Ω → C(ℝ, ℂ)} (hη' : Measurable η') {H : Ω → LQGMetric.DistC} (hH : Measurable H)
    (hrep : ∀ᵐ ω ∂S.P, ∀ φ : LQGMetric.TestC, S.hC ω φ = H ω φ)
    {E : Ω → LQGData} (hE : Measurable E) {Z : ℕ → Ω → PathLawFamily}
    {ν'' : Measure JointSample} [IsProbabilityMeasure ν'']
    (hconv : ∀ f : JointSample →ᵇ ℝ,
      Tendsto (fun n => ∫ ω, f (((LQGMetric.pairJ ⊤ (H ω), E ω), η' ω), Z n ω) ∂S.P) atTop
        (𝓝 (∫ q, f q ∂ν'')))
    (hspeed : ∀ᵐ q ∂ν'', ∃ c : ℝ≥0, c ≠ 0 ∧
      ∀ z, q.2 z = LatticeProb.timeScalePathKernel c (lbmPathLawField γ q.1.1.1) z)
    (a u b r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    ∀ᵐ q ∂ν'', ∀ᵐ f ∂(q.2 (q.1.2 u) : Measure (ContinuousPath ℂ)),
      ContinuousPath.exitTime {w | 0 ≤ interiorSubdiskGap a u b r hr hr1 q.1.2 w} f ≤
        ContinuousPath.exitTime (gapDomain (interiorSubdiskGap a u b r hr hr1 q.1.2)) f := by
  filter_upwards [hspeed,
    ae_jointLimit_interiorSubdiskGap_crossing hγ hγ2 hS hη' hH hrep hE hconv a u b r hr hr1]
    with q hq hcr
  obtain ⟨c, hc, hqc⟩ := hq
  have hlaw : (q.2 (q.1.2 u) : Measure (ContinuousPath ℂ)) =
      (lbmPathLawField γ q.1.1.1 (q.1.2 u) : Measure (ContinuousPath ℂ)).map (LatticeProb.timeScalePath c) := by
    rw [hqc]
    rfl
  have hmeas : Measurable (LatticeProb.timeScalePath (E := ℂ) c) :=
    (LatticeProb.continuous_timeScalePath _).measurable
  have hsetm : MeasurableSet {f : ContinuousPath ℂ |
      ContinuousPath.exitTime {w | 0 ≤ interiorSubdiskGap a u b r hr hr1 q.1.2 w} f ≤
        ContinuousPath.exitTime (gapDomain (interiorSubdiskGap a u b r hr hr1 q.1.2)) f} :=
    measurableSet_le (measurable_exitTime_setOf_nonneg.comp (measurable_const.prodMk measurable_id))
      (measurable_exitTime_gapDomain.comp (measurable_const.prodMk measurable_id))
  rw [hlaw]
  refine (ae_map_iff hmeas.aemeasurable hsetm).2 ?_
  filter_upwards [hcr] with f hf
  have hts : ∀ V : Set ℂ, ContinuousPath.exitTime V (LatticeProb.timeScalePath c f) =
      ContinuousPath.exitTime V f / c := fun V => exitTime_timeScalePath V hc f
  rw [hts, hts]
  exact ENNReal.div_le_div_right hf _

end MatedCRT
