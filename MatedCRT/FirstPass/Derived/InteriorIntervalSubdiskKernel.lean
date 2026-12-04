import MatedCRT.FirstPass.Derived.ChartFieldLBM
import MatedCRT.FirstPass.Derived.InteriorIntervalSubdiskChart
import MatedCRT.FirstPass.Derived.InteriorIntervalLimitLaw

/-!
# The chart image of Liouville Brownian motion on an interior subdisk is a kernel of its chart field

For a window `(a, u, b)` with an interior mark (`interiorWindowGood a u b η`) and `0 < r < 1`, let
`V = interiorMarkedDiscMap a u b η '' ball 0 r` be the concentric subdisk of the marked window chart, with the Borel
inverse chart `interiorSubdiskChart a u b r η` and chart field `interiorSubdiskChartField γ a u b r`. As in
`exists_kernel_ae_windowLBMChartLaw_eq` for whole windows, on a joint weak limit `ν''` the chart image of the rescaled
Liouville Brownian law of the field from `η(u)` is, almost surely, the time scaling by the median `m_γ` of `K₀` of
the chart field.

## Main statements

* `measurable_subdiskGapChartLaw`: the chart image of the Liouville Brownian law, stopped at the exit from the subdisk
  (written as `gapDomain` of the signed gap `interiorSubdiskGap`), is a Borel function of the sample.
* `ae_subdiskChartLaw_eq_of_chartTransportLimit`: the identity for `ν''`-almost every good sample.
* `exists_kernel_ae_subdiskChartLaw_eq`: one Borel kernel `K` for all windows and radii.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric MarkovProcess
open _root_.HarmonicBalls
open scoped NNReal ENNReal BoundedContinuousFunction Distributions
open MatedCRT.FirstPass.Derived (LQGData)

namespace MatedCRT

/-! ### The subdisk as a gap domain -/

/-- The subdisk of the marked chart is the image of the unit-disc ball under the unrotated normalized disc map. -/
theorem openWindowDiscMap_image_ball_eq_interiorMarked (a u b r : ℝ) (η : C(ℝ, ℂ)) :
    openWindowDiscMap a u b η '' ball 0 r = interiorMarkedDiscMap a u b η '' ball 0 r := by
  have hc : interiorWindowRotation a u b η ≠ 0 := unitRotation_ne_zero _
  have h1 : ‖(interiorWindowRotation a u b η)⁻¹‖ = 1 := norm_inv_unitRotation _
  have h2 : ‖interiorWindowRotation a u b η‖ = 1 := norm_unitRotation _
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨interiorWindowRotation a u b η * w, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, h2, one_mul]
      exact mem_ball_zero_iff.1 hw
    · unfold interiorMarkedDiscMap
      rw [interiorMarkedDiscCode_comp_discToPlane, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  · rintro ⟨w, hw, rfl⟩
    refine ⟨(interiorWindowRotation a u b η)⁻¹ * w, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, h1, one_mul]
      exact mem_ball_zero_iff.1 hw
    · unfold interiorMarkedDiscMap
      exact (interiorMarkedDiscCode_comp_discToPlane a u b η w).symm

theorem interiorMarkedSubdisk_subset_windowDomain {a u b r : ℝ} {η : C(ℝ, ℂ)} (hG : interiorWindowGood a u b η)
    (hr1 : r < 1) : interiorMarkedDiscMap a u b η '' ball 0 r ⊆ windowDomain η a u b := by
  rw [← hG.isOpenDiscMap.image_ball]
  exact image_mono (ball_subset_ball hr1.le)

theorem isOpen_interiorMarkedSubdisk {a u b r : ℝ} {η : C(ℝ, ℂ)} (hG : interiorWindowGood a u b η) (hr : 0 < r)
    (hr1 : r < 1) : IsOpen (interiorMarkedDiscMap a u b η '' ball 0 r) :=
  (hG.isOpenDiscMap.isDiscMap_subdisk hr hr1).isOpen

theorem isBounded_interiorMarkedSubdisk {a u b r : ℝ} {η : C(ℝ, ℂ)} (hG : interiorWindowGood a u b η)
    (hr1 : r < 1) : Bornology.IsBounded (interiorMarkedDiscMap a u b η '' ball 0 r) :=
  (isBounded_windowDomain η a u b).subset (interiorMarkedSubdisk_subset_windowDomain hG hr1)

/-- On the good event, the positivity set of the signed gap of the charted subdisk is the subdisk. -/
theorem gapDomain_interiorSubdiskGap {a u b r : ℝ} {η : C(ℝ, ℂ)} (hG : interiorWindowGood a u b η) (hr : 0 < r)
    (hr1 : r < 1) :
    gapDomain (interiorSubdiskGap a u b r hr hr1 η) = interiorMarkedDiscMap a u b η '' ball 0 r := by
  have hη := openWindowDiscCode_mem hG.1
  rw [interiorSubdiskGap_eq_of_mem (hr := hr) (hr1 := hr1) hη, openWindowDiscMap_image_ball_eq_interiorMarked]
  have hVc : ((interiorMarkedDiscMap a u b η '' ball 0 r)ᶜ).Nonempty := by
    rw [nonempty_compl]
    intro h
    have hb := isBounded_interiorMarkedSubdisk hG hr1
    rw [h] at hb
    exact NormedSpace.unbounded_univ ℂ ℂ hb
  exact gapDomain_signedGap (isOpen_interiorMarkedSubdisk hG hr hr1) hVc

theorem interiorSubdiskChartField_of_good {γ a u b r : ℝ} {p : LQGMetric.DistC × C(ℝ, ℂ)}
    (hG : interiorWindowGood a u b p.2) :
    interiorSubdiskChartField γ a u b r p =
      chartFieldPairing γ p.1 (interiorMarkedDiscMap a u b p.2 '' Metric.ball 0 r) (p.2 u)
        (interiorSubdiskChart a u b r p.2) := by
  unfold interiorSubdiskChartField
  rw [ite_eq_left hG]

/-! ### Measurability of the chart law -/

/-- The chart image of the rescaled Liouville Brownian law of the field of `q` from `η(u)`, stopped at the exit from
`gapDomain` of the signed gap of the subdisk. On the good event it is the chart law of the subdisk. -/
noncomputable def subdiskGapChartLaw (γ a u b r : ℝ) (hr : 0 < r) (hr1 : r < 1) (q : JointSample) :
    Measure (ContinuousPath ℂ) :=
  (lbmPathLawField γ q.1.1.1 (q.1.2 u) : Measure (ContinuousPath ℂ)).map
    (chartStopPath (gapDomain (interiorSubdiskGap a u b r hr hr1 q.1.2)) (interiorSubdiskChart a u b r q.1.2))

theorem isProbabilityMeasure_subdiskGapChartLaw (γ a u b r : ℝ) (hr : 0 < r) (hr1 : r < 1) (q : JointSample) :
    IsProbabilityMeasure (subdiskGapChartLaw γ a u b r hr hr1 q) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_chartStopPath _ (isOpen_gapDomain _) _).aemeasurable).2 inferInstance

theorem subdiskGapChartLaw_eq_chartLaw {γ a u b r : ℝ} (hr : 0 < r) (hr1 : r < 1) {q : JointSample}
    (hG : interiorWindowGood a u b q.1.2) :
    subdiskGapChartLaw γ a u b r hr hr1 q =
      chartLaw (lbmPathLawField γ q.1.1.1) (q.1.2 u) (interiorMarkedDiscMap a u b q.1.2 '' Metric.ball 0 r)
        (interiorSubdiskChart a u b r q.1.2) := by
  rw [subdiskGapChartLaw, chartLaw, gapDomain_interiorSubdiskGap hG hr hr1]

theorem measurable_lbmPointLaw (γ u : ℝ) :
    Measurable fun q : JointSample => (lbmPathLawField γ q.1.1.1 (q.1.2 u) : ProbabilityMeasure (ContinuousPath ℂ)) :=
  continuous_eval.measurable.comp (((measurable_lbmPathLawField γ).comp
    (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
    ((continuous_eval_const u).measurable.comp (measurable_snd.comp measurable_fst)))

/-- The Markov kernel `q ↦ ` the rescaled Liouville Brownian law of the field of `q` from `η(u)`. -/
noncomputable def lbmPointLawKernel (γ u : ℝ) : Kernel JointSample (ContinuousPath ℂ) :=
  ⟨fun q => (lbmPathLawField γ q.1.1.1 (q.1.2 u) : Measure (ContinuousPath ℂ)),
    measurable_subtype_coe.comp (measurable_lbmPointLaw γ u)⟩

instance isMarkovKernel_lbmPointLawKernel (γ u : ℝ) : IsMarkovKernel (lbmPointLawKernel γ u) :=
  ⟨fun q => by
    show IsProbabilityMeasure (lbmPathLawField γ q.1.1.1 (q.1.2 u) : Measure (ContinuousPath ℂ))
    infer_instance⟩

theorem measurable_subdiskStopPath (a u b r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    Measurable fun p : JointSample × ContinuousPath ℂ =>
      chartStopPath (gapDomain (interiorSubdiskGap a u b r hr hr1 p.1.1.2)) (interiorSubdiskChart a u b r p.1.1.2)
        p.2 := by
  have hη : Measurable fun p : JointSample × ContinuousPath ℂ => p.1.1.2 :=
    measurable_snd.comp (measurable_fst.comp measurable_fst)
  exact measurable_chartStopPath_gapDomain.comp
    ((((measurable_interiorSubdiskGap a u b r hr hr1).comp hη).prodMk
      ((measurable_interiorSubdiskChart a u b r).comp hη)).prodMk measurable_snd)

/-- **The subdisk chart law is a Borel function of the sample.** -/
theorem measurable_subdiskGapChartLaw (γ a u b r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    Measurable (subdiskGapChartLaw γ a u b r hr hr1) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have h := Kernel.measurable_kernel_prodMk_left (κ := lbmPointLawKernel γ u)
    (measurable_subdiskStopPath a u b r hr hr1 hs)
  convert h using 1
  funext q
  rw [subdiskGapChartLaw, Measure.map_apply (measurable_chartStopPath _ (isOpen_gapDomain _) _) hs]
  rfl

theorem measurable_interiorSubdiskChartField_sample (γ a u b r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    Measurable fun q : JointSample =>
      interiorSubdiskChartField γ a u b r (LQGMetric.pairJInv ⊤ q.1.1.1, q.1.2) :=
  (measurable_interiorSubdiskChartField γ a u b hr hr1).comp
    (((LQGMetric.measurable_pairJInv ⊤).comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
      (measurable_snd.comp measurable_fst))

/-! ### Transfer to the joint limit -/

/-- **The chart image of the rescaled Liouville Brownian law on an interior subdisk, on the joint limit.** Let `ν''`
be a weak limit of the joint laws of the field coordinates, a measurable coordinate `E`, the curve `η'` and a sequence
of path-law families `Z n`. If almost surely the transported approximating laws converge to `K₀` of the chart field
(`ChartTransportLimit`), then for the window `(a, u, b)` and `0 < r < 1`, for `ν''`-almost every sample with an
interior mark, the chart image of the rescaled Liouville Brownian law from `η(u)` for the inverse chart
`interiorSubdiskChart` of the subdisk is the time scaling by `m_γ` of `K₀` of the chart field of the subdisk. -/
theorem ae_subdiskChartLaw_eq_of_chartTransportLimit {𝒮 : SpaceFillingSLEModel} {γ : ℝ} (hγ : 0 < γ)
    (hγ2 : γ < 2) {Ω : Type} [MeasurableSpace Ω] {S : MatedCRTEnv Ω} (hS : S.IsValid 𝒮 γ)
    (hLevy : LevyConformalChartStmt) {H : Ω → LQGMetric.DistC} (hH : Measurable H)
    (hrep : ∀ᵐ ω ∂S.P, ∀ φ : LQGMetric.TestC, S.hC ω φ = H ω φ)
    {K₀ : (𝓓(unitDiscOpens, ℝ) → ℝ) → ProbabilityMeasure (ContinuousPath ℂ)} (hK₀m : Measurable K₀)
    (hK₀ : ∀ᵐ ω ∂S.P, ChartTransportLimit γ K₀ (LQGMetric.pairJ ⊤ (H ω)))
    {η' : Ω → C(ℝ, ℂ)} (hη' : Measurable η') {E : Ω → LQGData} (hE : Measurable E)
    {Z : ℕ → Ω → PathLawFamily} {ν'' : Measure JointSample} [IsProbabilityMeasure ν'']
    (hconv : ∀ f : JointSample →ᵇ ℝ,
      Tendsto (fun n => ∫ ω, f (((LQGMetric.pairJ ⊤ (H ω), E ω), η' ω), Z n ω) ∂S.P) atTop
        (𝓝 (∫ q, f q ∂ν'')))
    (a u b r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    ∀ᵐ q ∂ν'', interiorWindowGood a u b q.1.2 →
      chartLaw (lbmPathLawField γ q.1.1.1) (q.1.2 u)
          (interiorMarkedDiscMap a u b q.1.2 '' Metric.ball 0 r) (interiorSubdiskChart a u b r q.1.2) =
        (K₀ (interiorSubdiskChartField γ a u b r (LQGMetric.pairJInv ⊤ q.1.1.1, q.1.2)) :
          Measure (ContinuousPath ℂ)).map (timeScalePath (lbmExitMedian γ).toNNReal) := by
  have := hS.isProbabilityMeasure
  have : PolishSpace C(ℝ, ℂ) := LatticeProb.polishSpace_continuousMap ℝ ℂ
  set m : ℝ≥0 := (lbmExitMedian γ).toNNReal with hm
  let Data := ((LQGMetric.CoordJ → ℝ) × LQGData) × C(ℝ, ℂ)
  have hD : Measurable fun ω => (((LQGMetric.pairJ ⊤ (H ω), E ω), η' ω) : Data) :=
    ((measurable_pairJ_top.comp hH).prodMk hE).prodMk hη'
  have hmarg : ν''.map Prod.fst = S.P.map fun ω => (((LQGMetric.pairJ ⊤ (H ω), E ω), η' ω) : Data) :=
    FirstPass.Derived.map_fst_eq_map_of_tendsto_integral hD hconv
  have hFm := measurable_interiorSubdiskChartField_sample γ a u b r hr hr1
  have hL' : Measurable fun q : JointSample =>
      (⟨subdiskGapChartLaw γ a u b r hr hr1 q, isProbabilityMeasure_subdiskGapChartLaw γ a u b r hr hr1 q⟩ :
        ProbabilityMeasure (ContinuousPath ℂ)) :=
    (measurable_subdiskGapChartLaw γ a u b r hr hr1).subtype_mk
  have hR' : Measurable fun q : JointSample =>
      timeScaleLaw m (K₀ (interiorSubdiskChartField γ a u b r (LQGMetric.pairJInv ⊤ q.1.1.1, q.1.2))) :=
    (timeScaleLaw m).continuous.measurable.comp (hK₀m.comp hFm)
  have hEq : ∀ q : JointSample,
      ((⟨subdiskGapChartLaw γ a u b r hr hr1 q, isProbabilityMeasure_subdiskGapChartLaw γ a u b r hr hr1 q⟩ :
        ProbabilityMeasure (ContinuousPath ℂ)) =
          timeScaleLaw m (K₀ (interiorSubdiskChartField γ a u b r (LQGMetric.pairJInv ⊤ q.1.1.1, q.1.2)))) ↔
        subdiskGapChartLaw γ a u b r hr hr1 q =
          (K₀ (interiorSubdiskChartField γ a u b r (LQGMetric.pairJInv ⊤ q.1.1.1, q.1.2)) :
            Measure (ContinuousPath ℂ)).map (timeScalePath m) := by
    intro q
    constructor
    · intro h
      have h' := congrArg ProbabilityMeasure.toMeasure h
      rw [coe_timeScaleLaw] at h'
      exact h'
    · intro h
      apply ProbabilityMeasure.toMeasure_injective
      rw [coe_timeScaleLaw]
      exact h
  -- the good set of samples, and its trace on the data
  let T : Set JointSample :=
    {q | q.1.2 ∈ {η : C(ℝ, ℂ) | interiorWindowGood a u b η}}ᶜ ∪
      {q | (⟨subdiskGapChartLaw γ a u b r hr hr1 q, isProbabilityMeasure_subdiskGapChartLaw γ a u b r hr hr1 q⟩ :
        ProbabilityMeasure (ContinuousPath ℂ)) =
          timeScaleLaw m (K₀ (interiorSubdiskChartField γ a u b r (LQGMetric.pairJInv ⊤ q.1.1.1, q.1.2)))}
  have hTm : MeasurableSet T :=
    ((measurable_snd.comp measurable_fst) (measurableSet_setOf_interiorWindowGood a u b)).compl.union
      ((hL'.prodMk hR')
        (isClosed_diagonal : IsClosed (diagonal (ProbabilityMeasure (ContinuousPath ℂ)))).measurableSet)
  let p₀ : PathLawFamily :=
    ContinuousMap.const ℂ ⟨Measure.dirac (0 : ContinuousPath ℂ), inferInstance⟩
  let T' : Set Data := (fun d : Data => ((d, p₀) : JointSample)) ⁻¹' T
  have hT'm : MeasurableSet T' := (measurable_id.prodMk measurable_const) hTm
  have hω : ∀ᵐ ω ∂S.P, (((LQGMetric.pairJ ⊤ (H ω), E ω), η' ω) : Data) ∈ T' := by
    filter_upwards [ae_chartLaw_lbmPathLawField_eq_of_chartTransportLimit hγ hγ2 hS hLevy hH hrep hK₀]
      with ω hω
    by_cases hG : interiorWindowGood a u b (η' ω)
    · right
      refine (hEq _).2 ?_
      have hq : subdiskGapChartLaw γ a u b r hr hr1
          ((((LQGMetric.pairJ ⊤ (H ω), E ω), η' ω), p₀) : JointSample) =
          chartLaw (lbmPathLawField γ (LQGMetric.pairJ ⊤ (H ω))) (η' ω u)
            (interiorMarkedDiscMap a u b (η' ω) '' Metric.ball 0 r) (interiorSubdiskChart a u b r (η' ω)) :=
        subdiskGapChartLaw_eq_chartLaw hr hr1 (q := ((((LQGMetric.pairJ ⊤ (H ω), E ω), η' ω), p₀) : JointSample)) hG
      rw [hq]
      have hF := interiorSubdiskChartField_of_good (γ := γ) (r := r)
        (p := (LQGMetric.pairJInv ⊤ (LQGMetric.pairJ ⊤ (H ω)), η' ω)) hG
      change _ = (K₀ (interiorSubdiskChartField γ a u b r
        (LQGMetric.pairJInv ⊤ (LQGMetric.pairJ ⊤ (H ω)), η' ω)) : Measure (ContinuousPath ℂ)).map
          (timeScalePath m)
      rw [hF]
      exact hω _ (η' ω u) _ (isOpen_interiorMarkedSubdisk hG hr hr1) (isBounded_interiorMarkedSubdisk hG hr1)
        (isInverseChart_interiorSubdiskChart hG hr hr1)
    · left
      exact hG
  have hdata : ∀ᵐ d ∂(S.P.map fun ω => (((LQGMetric.pairJ ⊤ (H ω), E ω), η' ω) : Data)), d ∈ T' :=
    (ae_map_iff hD.aemeasurable hT'm).2 hω
  rw [← hmarg] at hdata
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hdata] with q hq hG
  rcases hq with h | h
  · exact absurd hG h
  · have h2 := (hEq (q.1, p₀)).1 h
    rw [subdiskGapChartLaw_eq_chartLaw hr hr1 (q := (q.1, p₀)) hG] at h2
    exact h2

/-- **The chart image of Liouville Brownian motion on an interior subdisk is a kernel of its chart field.** From
`LevyConformalChartStmt` and `ChartFieldLBMLimitStmt γ` there is a Borel kernel `K` from fields on the unit disc to
laws of paths such that, in every valid environment, on every joint weak limit `ν''` of the field coordinates, a
measurable coordinate `E`, the curve and path-law families, for every window `(a, u, b)` and radius `0 < r < 1`, for
`ν''`-almost every sample with an interior mark, the chart image of the rescaled Liouville Brownian law from `η(u)`
for the subdisk chart `interiorSubdiskChart` is `K` of the subdisk chart field `interiorSubdiskChartField`. -/
theorem exists_kernel_ae_subdiskChartLaw_eq (hLevy : LevyConformalChartStmt) {γ : ℝ} (hγ : 0 < γ)
    (hγ2 : γ < 2) (hgap : ChartFieldLBMLimitStmt γ) :
    ∃ K : (𝓓(unitDiscOpens, ℝ) → ℝ) → Measure (ContinuousPath ℂ), Measurable K ∧
      ∀ (𝒮 : SpaceFillingSLEModel) (Ω : Type) [MeasurableSpace Ω] (S : MatedCRTEnv Ω), S.IsValid 𝒮 γ →
      ∀ H : Ω → LQGMetric.DistC, Measurable H → (∀ᵐ ω ∂S.P, ∀ φ : LQGMetric.TestC, S.hC ω φ = H ω φ) →
      ∀ η' : Ω → C(ℝ, ℂ), Measurable η' → ∀ E : Ω → LQGData, Measurable E →
      ∀ (Z : ℕ → Ω → PathLawFamily) (ν'' : Measure JointSample), IsProbabilityMeasure ν'' →
      (∀ f : JointSample →ᵇ ℝ,
        Tendsto (fun n => ∫ ω, f (((LQGMetric.pairJ ⊤ (H ω), E ω), η' ω), Z n ω) ∂S.P) atTop
          (𝓝 (∫ q, f q ∂ν''))) →
      ∀ (a u b r : ℝ), 0 < r → r < 1 →
      ∀ᵐ q ∂ν'', interiorWindowGood a u b q.1.2 →
        chartLaw (lbmPathLawField γ q.1.1.1) (q.1.2 u)
            (interiorMarkedDiscMap a u b q.1.2 '' Metric.ball 0 r) (interiorSubdiskChart a u b r q.1.2) =
          K (interiorSubdiskChartField γ a u b r (LQGMetric.pairJInv ⊤ q.1.1.1, q.1.2)) := by
  obtain ⟨K₀, hK₀m, hK₀⟩ := hgap
  refine ⟨fun g => (K₀ g : Measure (ContinuousPath ℂ)).map (timeScalePath (lbmExitMedian γ).toNNReal), ?_, ?_⟩
  · have h : (fun g => (K₀ g : Measure (ContinuousPath ℂ)).map (timeScalePath (lbmExitMedian γ).toNNReal)) =
        fun g => ((timeScaleLaw (lbmExitMedian γ).toNNReal (K₀ g) : ProbabilityMeasure (ContinuousPath ℂ)) :
          Measure (ContinuousPath ℂ)) :=
      funext fun g => (coe_timeScaleLaw _ _).symm
    rw [h]
    exact measurable_subtype_coe.comp ((timeScaleLaw _).continuous.measurable.comp hK₀m)
  · intro 𝒮 Ω _ S hS H hH hrep η' hη' E hE Z ν'' hν'' hconv a u b r hr hr1
    exact ae_subdiskChartLaw_eq_of_chartTransportLimit hγ hγ2 hS hLevy hH hrep hK₀m
      (hK₀ 𝒮 Ω S hS H hH hrep) hη' hE hconv a u b r hr hr1

end MatedCRT
