import MatedCRT.FirstPass.Derived.CanonicalCountedFormsLocalSpeed
import MatedCRT.FirstPass.Derived.SheffieldWangEnvelopeHolds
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

/-- **The local speed recovery input at the canonical model from the interior interval input.** -/
theorem bg20LocalSpeedRecoveryInput_canonical_of_interval (ν : ℝ → Measure SLEPathCode)
    (hcpl : ∀ γ : ℝ, 0 < γ → γ < 2 →
      ∃ (P : Measure ℝ) (X X₀ hIG₀ : ℝ → Field) (B B' B₀ B₀' : ℝ≥0 → ℝ → ℝ) (U : ℝ → ℝ)
        (ηL η η₀ : ℝ → C(ℝ, ℂ)) (bm : ℝ → Path2),
        IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm ∧
        P.map (fun ω => slePathCode (ηL ω)) = ν (16 / γ ^ 2))
    (hI : WindowInteriorIntervalInput (ProbeMi.canonicalSLEModel ν))
    (hDMS : DMSIntrinsicPastFutureIndependenceLaw ν) :
    BG20LocalSpeedRecoveryInput (ProbeMi.canonicalSLEModel ν) := by
  -- the inputs before the windows
  have hT := PeanosphereTriplePoints.correlatedBMPeanosphereTriplePointsNoContinuum_holds
  have hpoly : ∀ (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) {P : Measure ℝ} {X X₀ hIG₀ : ℝ → Field}
      {B B' B₀ B₀' : ℝ≥0 → ℝ → ℝ} {U : ℝ → ℝ} {ηL η η₀ : ℝ → C(ℝ, ℂ)} {bm : ℝ → Path2}
      (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm),
      ZeroConePolygonalConfiguration D hγ :=
    fun γ hγ {_ _ _ _ _ _ _ _ _ _ _ _ _} D =>
      ZeroConePolygonal.zeroConePolygonalConfiguration_of_lemmaA4Law D hγ
        (zeroConeUniformRootLemmaA4Law_holds γ hγ)
  have hTutteLP := tutteLP_canonical_of_theorem310_quenchedZeroCone ν hcpl gmsTheorem310 hpoly
    (correlatedBMNoCommonLocalMin planarBMNoTwoSidedConePoints) hT
    (fun γ _ => coneAnnulusAreaLawEquivalence γ)
    (fun γ _ => coneConfigReconstruction_of_peanosphereTriplePoints hT γ)
  have h1 : HasNormalizedSLELaw (ProbeMi.canonicalSLEModel ν) ν :=
    hasNormalizedSLELaw_canonicalSLEModel_of_coupling hcpl
  have h2 : SLEModelClosureInput (ProbeMi.canonicalSLEModel ν) :=
    sleModelClosureInput_canonicalSLEModel_of_coupling hcpl
  have hfix := Sec1.wholePlane_fixedStart_uniformCauchy_of_localLimit gaussianClock_localLimit_of_lt_two
  have h10 : HasReferenceEnvironments (ProbeMi.canonicalSLEModel ν) :=
    Sec1.hasReferenceEnvironments_canonical_of_coupling_wholePlane_fixedStart ν hcpl hfix
      (Sec1.wholePlane_fixedStart_strictMono_of_oneStart gaussianClock_oneStart hfix)
  have hN4 : GMS21UniformStartInput (ProbeMi.canonicalSLEModel ν) :=
    gms21UniformStartInput_of_selectedLP_reference h1 h2 hTutteLP
  obtain ⟨G, hGnull, hGrig⟩ := exists_matingRigidLEOn_full_derived
  have hU : ∀ γ : ℝ, 0 < γ → γ < 2 → ∃ G : Set MatedCRTHarmonic.MatedCRT.Path2,
      (∀ μ : Measure MatedCRTHarmonic.MatedCRT.Path2, MatedCRTHarmonic.MatedCRT.IsCorrelatedBM2 γ μ →
        μ Gᶜ = 0) ∧ MatingRigidLEOn G := fun γ hγ0 hγ2 => ⟨G, hGnull γ hγ0 hγ2, hGrig⟩
  have hEnvS := coneEnvironmentScalingUnderSLE_of_scaling (ProbeMi.canonicalSLEModel ν)
    quantumConeScalingInput_derived h2.1 h2.2.1 h2.2.2
  have hN5c : ∀ γ, 0 < γ → γ < 2 → ∀ (Ω : Type) [MeasurableSpace Ω] (S : MatedCRTEnv Ω),
        S.IsValid (ProbeMi.canonicalSLEModel ν) γ →
        ∀ η' : Ω → C(ℝ, ℂ), Measurable η' → (∀ᵐ ω ∂S.P, ⇑(η' ω) = S.η ω) →
        ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
        ∀ ν₂ : Measure PathLawFamily, IsProbabilityMeasure ν₂ →
        (∀ f : PathLawFamily →ᵇ ℝ,
          Tendsto (fun n => ∫ ω, f (interpWalkLaw S η' (ε n) ω) ∂S.P) atTop (𝓝 (∫ P, f P ∂ν₂))) →
        ∀ᵐ P ∂ν₂, ∀ z : ℂ, ∀ᵐ r ∂(volume : Measure ℝ), ‖z‖ < r →
          ((P z : ProbabilityMeasure (ContinuousPath ℂ)) : Measure (ContinuousPath ℂ)).map
            (MatedCRT.StopAtExitLevyProkhorov.stoppedExitCurve (ball (0 : ℂ) r)) =
          (planarBrownianMotion z).map
            (MatedCRT.StopAtExitLevyProkhorov.stoppedExitCurve (ball (0 : ℂ) r)) := by
    intro γ hγ hγ2 Ω _ S hS η' hη' hae ε hε0 hε ν₂ hν₂ hlaw
    filter_upwards [ae_forall_map_stoppedExitCurve_eq_of_tendsto_law_interpWalkLaw hEnvS hN4
      h1 h10 hU hγ hγ2 hS hη' hae hε0 hε hlaw] with P hP z
    exact Filter.Eventually.of_forall fun r hr => hP z r hr
  have hN5a := hN5a_of_exitClassLaws hEnvS hN4 h1 h10 hU hN5c
  have hLQG : ∀ γ : ℝ, 0 < γ → γ < 2 → LQGMeasureChartStmt γ :=
    fun γ => lqgMeasureChartStmt_of_envelope sheffieldWangEnvelope_holds γ
  have hgap : ∀ γ : ℝ, 0 < γ → γ < 2 → ChartFieldLBMLimitStmt γ := fun γ hγ hγ2 =>
    chartFieldLBMLimitStmt_of_lqgMeasureChart_of_chartTransportRevuz (hLQG γ hγ hγ2)
      (chartTransportRevuzStmt_of_levyConformalChart hγ hγ2 LevyChart.levyConformalChartStmt)
  have hDMS21 : DMS21IntrinsicPastFutureIndependence (ProbeMi.canonicalSLEModel ν) :=
    dms21IntrinsicPastFutureIndependence_of_externalLaw hDMS h1
  -- the bridge
  intro γ hγ hγ2 Ω _ S hS η' hη' hae H hH hrep E hE ε hε0 hε ν' hν' hconv hspeed
  have := hν'
  obtain ⟨φ, hφ, hεφ, ν₂, hν₂, hlim, hmap, hfst, hspeed₂⟩ :=
    exists_interiorInterval_jointLimit S hS η' hη' hae H hH E hE ε hε0 hε ν' hconv hspeed
  have := hν₂
  have hPS : IsProbabilityMeasure S.P := hS.isProbabilityMeasure
  obtain ⟨K, hKm, hK⟩ := exists_kernel_ae_subdiskChartLaw_eq LevyChart.levyConformalChartStmt hγ hγ2
    (hgap γ hγ hγ2)
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have hr1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hlim' : ∀ f : JointSample →ᵇ ℝ,
      Tendsto (fun n => ∫ ω, f (((LQGMetric.pairJ ⊤ (H ω), E ω), η' ω),
        interpWalkLaw S η' ((ε ∘ φ) n) ω) ∂S.P) atTop (𝓝 (∫ q, f q ∂ν₂)) := hlim
  -- the independence
  have hind := indepFun_subdiskObservables hI hDMS21 hγ hγ2 S hS η' hη' hae H hH hrep E hE (ε ∘ φ)
    (fun n => hε0 _) hεφ ν₂ hν₂ hlim' hspeed₂ hEnvS hN4 h1 h10 hU hN5a (1 / 2) hr hr1
  -- the windows are almost surely good on `ν₂`
  have hdata : Measurable fun ω => (((LQGMetric.pairJ ⊤ (H ω), E ω), η' ω) : JointSampleData) :=
    ((measurable_pairJ_top.comp hH).prodMk hE).prodMk hη'
  have hgood : ∀ a u b : ℝ, (∀ᵐ ω ∂S.P, interiorWindowGood a u b (η' ω)) →
      ∀ᵐ q ∂ν₂, interiorWindowGood a u b q.1.2 := by
    intro a u b h
    have h' : ∀ᵐ d ∂(S.P.map fun ω => (((LQGMetric.pairJ ⊤ (H ω), E ω), η' ω) : JointSampleData)),
        interiorWindowGood a u b d.2 :=
      (ae_map_iff hdata.aemeasurable
        (measurable_snd (measurableSet_setOf_interiorWindowGood a u b))).2 h
    rw [← hfst] at h'
    exact ae_of_ae_map measurable_fst.aemeasurable h'
  have hg₁ := hgood (-3) (-2) (-1) (hI.1 γ hγ hγ2 Ω S hS η' hη' hae H hH hrep).1
  have hg₂ := hgood 1 2 3 (hI.2 γ hγ hγ2 Ω S hS η' hη' hae H hH hrep).1
  -- the start and exit of the Liouville Brownian law
  have hse : ∀ u : ℝ, ∀ᵐ q ∂ν₂, ∀ᵐ f ∂(lbmPathLawField γ q.1.1.1 (q.1.2 u) : Measure (ContinuousPath ℂ)),
      f 0 = q.1.2 u ∧ ∀ R : ℕ, ContinuousPath.exitTime (Metric.ball (0 : ℂ) R) f ≠ ⊤ := fun u =>
    ae_lbmPathLawField_curvePoint_start_exit hγ hγ2 hS hη' hH hrep hE hlim' u
  have hKq : ∀ a u b : ℝ, ∀ᵐ q ∂ν₂, interiorWindowGood a u b q.1.2 →
      chartLaw (lbmPathLawField γ q.1.1.1) (q.1.2 u)
          (interiorMarkedDiscMap a u b q.1.2 '' Metric.ball 0 (1 / 2)) (interiorSubdiskChart a u b (1 / 2) q.1.2) =
        K (interiorSubdiskChartField γ a u b (1 / 2) (LQGMetric.pairJInv ⊤ q.1.1.1, q.1.2)) := fun a u b =>
    hK (ProbeMi.canonicalSLEModel ν) Ω S hS H hH hrep η' hη' E hE
      (fun n ω => interpWalkLaw S η' ((ε ∘ φ) n) ω) ν₂ hν₂ hlim' a u b (1 / 2) hr hr1
  have hXp : ∀ a u b : ℝ, Measurable fun q : JointSample =>
      (limitExitLawAt a u b (1 / 2) hr hr1 q.1.2 q.2 : Measure ℝ≥0∞) := fun a u b => by
    refine measurable_subtype_coe.comp ?_
    refine measurable_probabilityMeasure_of_integral fun g => ?_
    have hm := measurable_integral_comp_exit
      (μf := fun q : JointSample => (q.2 (q.1.2 u) : ProbabilityMeasure (ContinuousPath ℂ)))
      (Df := fun q : JointSample => interiorSubdiskGap a u b (1 / 2) hr hr1 q.1.2)
      (measurable_marked_law u)
      ((measurable_interiorSubdiskGap a u b (1 / 2) hr hr1).comp (measurable_snd.comp measurable_fst))
      measurable_exitTime_gapDomain g
    convert hm using 1
    funext q
    exact integral_map (measurable_exitTime_of_gap _).aemeasurable
      g.continuous.measurable.aestronglyMeasurable
  have hXf : ∀ a u b : ℝ, Measurable fun q : JointSample =>
      interiorSubdiskChartField γ a u b (1 / 2) (LQGMetric.pairJInv ⊤ q.1.1.1, q.1.2) :=
    fun a u b => measurable_interiorSubdiskChartField_sample γ a u b (1 / 2) hr hr1
  have hdec₁ := ae_subdiskSpeedDecoder_eq_coe (γ := γ) (K := K) (-3) (-2) (-1) (1 / 2) hr hr1 hg₁
    (hKq (-3) (-2) (-1)) (hse (-2))
  have hdec₂ := ae_subdiskSpeedDecoder_eq_coe (γ := γ) (K := K) 1 2 3 (1 / 2) hr hr1 hg₂
    (hKq 1 2 3) (hse 2)
  refine ⟨JointSample, inferInstance, ν₂, hν₂, fun q => (q.1.1, q.2),
    (𝓓(unitDiscOpens, ℝ) → ℝ) × Measure ℝ≥0∞, (𝓓(unitDiscOpens, ℝ) → ℝ) × Measure ℝ≥0∞,
    inferInstance, inferInstance,
    fun q => (interiorSubdiskChartField γ (-3) (-2) (-1) (1 / 2) (LQGMetric.pairJInv ⊤ q.1.1.1, q.1.2),
      (limitExitLawAt (-3) (-2) (-1) (1 / 2) hr hr1 q.1.2 q.2 : Measure ℝ≥0∞)),
    fun q => (interiorSubdiskChartField γ 1 2 3 (1 / 2) (LQGMetric.pairJInv ⊤ q.1.1.1, q.1.2),
      (limitExitLawAt 1 2 3 (1 / 2) hr hr1 q.1.2 q.2 : Measure ℝ≥0∞)),
    subdiskSpeedDecoder K, subdiskSpeedDecoder K, ?_, hmap, ?_, ?_, hind, ?_, ?_, ?_⟩
  · exact (measurable_fst.comp measurable_fst).prodMk measurable_snd
  · exact (hXf _ _ _).prodMk (hXp _ _ _)
  · exact (hXf _ _ _).prodMk (hXp _ _ _)
  · exact measurable_subdiskSpeedDecoder hKm
  · exact measurable_subdiskSpeedDecoder hKm
  · filter_upwards [hdec₁, hdec₂] with q h₁ h₂ c hc hcz
    exact ⟨h₁ c hc hcz, h₂ c hc hcz⟩

end MatedCRT.FirstPass.Derived
