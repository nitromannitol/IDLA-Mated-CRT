import MatedCRT.FirstPass.Derived.InteriorIntervalSubdiskJoint
import MatedCRT.FirstPass.Derived.InteriorIntervalSubdiskChart
import MatedCRT.FirstPass.Derived.InteriorIntervalMixedStart
import MatedCRT.FirstPass.Derived.InteriorIntervalExitLawComparison

/-!
# Independence of the subdisk observables of the two windows

At each fixed mesh the pairs (subdisk chart field, recorded exit law from the marked point) of the past
window `(-3, -2, -1)` and the future window `(1, 2, 3)` are independent. In the joint limit the pairs
(subdisk chart field, exit time law of the limiting walk law) are independent, since the limit coordinates are
limits in law of coordinates close in probability to the independent per-mesh ones.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric MarkovProcess
open _root_.HarmonicBalls _root_.MatedCRTHarmonic.MatedCRT
open scoped NNReal ENNReal BoundedContinuousFunction Distributions
open MatedCRT.FirstPass.Derived (LQGData)

namespace MatedCRT

/-- The recorded exit law of the interior interval observation of the window `(a, u, b)` at mesh `ε`, from the
chart point `0`. -/
noncomputable def interiorRecordedExitLaw {Ω : Type} [MeasurableSpace Ω] (S : MatedCRTEnv Ω) (η' : Ω → C(ℝ, ℂ))
    (a u b ε r : ℝ) (ω : Ω) : ProbabilityMeasure ℝ≥0∞ :=
  (interiorIntervalObs a u b ε (η' ω) (S.mult ε ω)).exitLawAtPoint ε r (S.mε ε)
    (Finset.Ioc ⌊a / ε⌋ ⌈b / ε⌉) 0

/-- At fixed mesh, the pairs (subdisk chart field, recorded exit law from the marked point) of the two windows are
independent. -/
theorem indepFun_subdiskFieldRecordedExitLaw {𝒮 : SpaceFillingSLEModel}
    (hI : WindowInteriorIntervalInput 𝒮) (hDMS : DMS21IntrinsicPastFutureIndependence 𝒮)
    {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {Ω : Type} [MeasurableSpace Ω]
    (S : MatedCRTEnv Ω) (hS : S.IsValid 𝒮 γ)
    (η' : Ω → C(ℝ, ℂ)) (hη : Measurable η') (hηae : ∀ᵐ ω ∂S.P, ⇑(η' ω) = S.η ω)
    (H : Ω → LQGMetric.DistC) (hH : Measurable H)
    (hHae : ∀ᵐ ω ∂S.P, ∀ φ : LQGMetric.TestC, S.hC ω φ = H ω φ)
    {ε : ℝ} (hε : 0 < ε) (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    IndepFun (fun ω => (interiorSubdiskChartField γ (-3) (-2) (-1) r (H ω, η' ω),
        interiorRecordedExitLaw S η' (-3) (-2) (-1) ε r ω))
      (fun ω => (interiorSubdiskChartField γ 1 2 3 r (H ω, η' ω),
        interiorRecordedExitLaw S η' 1 2 3 ε r ω)) S.P := by
  obtain ⟨F, G, hFm, hGm, hae, -⟩ :=
    exists_indep_interiorIntervalObs hI hDMS hγ hγ2 S hS η' hη hηae H hH hHae hε
  have hind := hDMS γ hγ hγ2 Ω S hS H hH hHae η' hη hηae 0
  have hΨ₁ : Measurable[intrinsicCurveDecoratedSurfaceSigma γ (Iic 0)]
      (fun p : LQGMetric.DistC × C(ℝ, ℂ) => (interiorSubdiskChartField γ (-3) (-2) (-1) r p,
        (F p).exitLawAtPoint ε r (S.mε ε) (Finset.Ioc ⌊(-3 : ℝ) / ε⌋ ⌈(-1 : ℝ) / ε⌉) 0)) :=
    (measurable_intrinsicSigma_interiorSubdiskChartField (T := Iic 0)
      (fun x hx => by simp only [mem_Icc, mem_Iic] at hx ⊢; linarith [hx.2])
      (by simp only [mem_Icc]; constructor <;> norm_num) hr hr1).prodMk
      (((measurable_interiorMeshCode_exitLawAtPoint ε r (S.mε ε) _).comp
        (measurable_id.prodMk (measurable_const (a := (0 : ℂ))))).comp hFm)
  have hΨ₂ : Measurable[intrinsicCurveDecoratedSurfaceSigma γ (Ici 0)]
      (fun p : LQGMetric.DistC × C(ℝ, ℂ) => (interiorSubdiskChartField γ 1 2 3 r p,
        (G p).exitLawAtPoint ε r (S.mε ε) (Finset.Ioc ⌊(1 : ℝ) / ε⌋ ⌈(3 : ℝ) / ε⌉) 0)) :=
    (measurable_intrinsicSigma_interiorSubdiskChartField (T := Ici 0)
      (fun x hx => by simp only [mem_Icc, mem_Ici] at hx ⊢; linarith [hx.1])
      (by simp only [mem_Icc]; constructor <;> norm_num) hr hr1).prodMk
      (((measurable_interiorMeshCode_exitLawAtPoint ε r (S.mε ε) _).comp
        (measurable_id.prodMk (measurable_const (a := (0 : ℂ))))).comp hGm)
  have hpair : IndepFun
      (fun ω => (interiorSubdiskChartField γ (-3) (-2) (-1) r (H ω, η' ω),
        (F (H ω, η' ω)).exitLawAtPoint ε r (S.mε ε) (Finset.Ioc ⌊(-3 : ℝ) / ε⌋ ⌈(-1 : ℝ) / ε⌉) 0))
      (fun ω => (interiorSubdiskChartField γ 1 2 3 r (H ω, η' ω),
        (G (H ω, η' ω)).exitLawAtPoint ε r (S.mε ε) (Finset.Ioc ⌊(1 : ℝ) / ε⌋ ⌈(3 : ℝ) / ε⌉) 0)) S.P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left
      (indep_of_indep_of_le_right hind (comap_comp_le_comap_of_measurable hΨ₂ _))
      (comap_comp_le_comap_of_measurable hΨ₁ _)
  refine hpair.congr ?_ ?_
  · filter_upwards [hae] with ω h
    simp only [interiorRecordedExitLaw, h.2.2.1]
  · filter_upwards [hae] with ω h
    simp only [interiorRecordedExitLaw, h.2.2.2]

/-- The recorded exit law of a window on a half is almost surely a Borel function of the sample. -/
theorem aemeasurable_interiorRecordedExitLaw {𝒮 : SpaceFillingSLEModel} {a u b : ℝ} {T : Set ℝ}
    (hhalf : InteriorWindowOnHalf 𝒮 a u b T)
    {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {Ω : Type} [MeasurableSpace Ω]
    (S : MatedCRTEnv Ω) (hS : S.IsValid 𝒮 γ)
    (η' : Ω → C(ℝ, ℂ)) (hη : Measurable η') (hηae : ∀ᵐ ω ∂S.P, ⇑(η' ω) = S.η ω)
    (H : Ω → LQGMetric.DistC) (hH : Measurable H)
    (hHae : ∀ᵐ ω ∂S.P, ∀ φ : LQGMetric.TestC, S.hC ω φ = H ω φ)
    {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    AEMeasurable (fun ω => interiorRecordedExitLaw S η' a u b ε r ω) S.P := by
  obtain ⟨-, hF⟩ := hhalf γ hγ hγ2 Ω S hS η' hη hηae H hH hHae
  obtain ⟨F, hFm, hFae⟩ := hF ε hε
  have hm : Measurable fun ω => (F (H ω, η' ω)).exitLawAtPoint ε r (S.mε ε)
      (Finset.Ioc ⌊a / ε⌋ ⌈b / ε⌉) 0 :=
    (((measurable_interiorMeshCode_exitLawAtPoint ε r (S.mε ε) _).comp
      (measurable_id.prodMk (measurable_const (a := (0 : ℂ))))).comp
      (hFm.mono (DMSIntrinsicPastFuture.intrinsicCurveDecoratedSurfaceSigma_le γ _) le_rfl)).comp (hH.prodMk hη)
  refine hm.aemeasurable.congr ?_
  filter_upwards [hFae] with ω h
  simp only [interiorRecordedExitLaw, h]

/-- **Independence of the subdisk observables of the two windows on the joint limit.** Under a joint limit `ν''` of
(field, curve, interpolated walk law) that is almost surely a linear time change of the Liouville Brownian law field,
the pairs (subdisk chart field, exit time law of the limiting walk law at the marked point from the subdisk) of the
windows `(-3, -2, -1)` and `(1, 2, 3)` are independent. The finite coordinates of the limit are limits in law of the
grid exit coordinates (`tendsto_integral_subdisk_joint`), which are close in probability to the recorded coordinates
(`tendsto_prob_abs_sub_interiorExitLaw`), independent at each mesh
(`indepFun_subdiskFieldRecordedExitLaw`). -/
theorem indepFun_subdiskObservables {𝒮 : SpaceFillingSLEModel} (hI : WindowInteriorIntervalInput 𝒮)
    (hDMS : DMS21IntrinsicPastFutureIndependence 𝒮)
    {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {Ω : Type} [MeasurableSpace Ω] (S : MatedCRTEnv Ω)
    (hS : S.IsValid 𝒮 γ)
    (η' : Ω → C(ℝ, ℂ)) (hη' : Measurable η') (hae : ∀ᵐ ω ∂S.P, ⇑(η' ω) = S.η ω)
    (H : Ω → LQGMetric.DistC) (hH : Measurable H)
    (hrep : ∀ᵐ ω ∂S.P, ∀ φ : LQGMetric.TestC, S.hC ω φ = H ω φ)
    (E : Ω → LQGData) (hE : Measurable E) (ε : ℕ → ℝ) (hε0 : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    (ν'' : Measure JointSample) (hν'' : IsProbabilityMeasure ν'')
    (hconv : ∀ f : JointSample →ᵇ ℝ,
      Tendsto (fun n => ∫ ω, f (((LQGMetric.pairJ ⊤ (H ω), E ω), η' ω), interpWalkLaw S η' (ε n) ω) ∂S.P)
        atTop (𝓝 (∫ q, f q ∂ν'')))
    (hspeed : ∀ᵐ q ∂ν'', ∃ c : ℝ≥0, c ≠ 0 ∧
      ∀ z, q.2 z = LatticeProb.timeScalePathKernel c (lbmPathLawField γ q.1.1.1) z)
    (hEnvS : ConeEnvironmentScalingStep 𝒮)
    (hN4 : GMS21UniformStartInput 𝒮) {ν : ℝ → Measure SLEPathCode} (hν : HasNormalizedSLELaw 𝒮 ν)
    (href : HasReferenceEnvironments 𝒮)
    (hU : ∀ γ : ℝ, 0 < γ → γ < 2 → ∃ G : Set MatedCRTHarmonic.MatedCRT.Path2,
      (∀ μ : Measure MatedCRTHarmonic.MatedCRT.Path2, MatedCRTHarmonic.MatedCRT.IsCorrelatedBM2 γ μ →
        μ Gᶜ = 0) ∧ MatingRigidLEOn G)
    (hN5a : ∀ γ, 0 < γ → γ < 2 → ∀ (Ω : Type) [MeasurableSpace Ω] (S : MatedCRTEnv Ω), S.IsValid 𝒮 γ →
      ∀ η' : Ω → C(ℝ, ℂ), Measurable η' → (∀ᵐ ω ∂S.P, ⇑(η' ω) = S.η ω) →
      ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
      ∀ ν₂ : Measure PathLawFamily, IsProbabilityMeasure ν₂ →
      (∀ f : PathLawFamily →ᵇ ℝ,
        Tendsto (fun n => ∫ ω, f (interpWalkLaw S η' (ε n) ω) ∂S.P) atTop (𝓝 (∫ P, f P ∂ν₂))) →
      ∀ᵐ P ∂ν₂, DefinesTimeChangedBM P)
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    IndepFun
      (fun q : JointSample => (interiorSubdiskChartField γ (-3) (-2) (-1) r
          (LQGMetric.pairJInv ⊤ q.1.1.1, q.1.2),
        (limitExitLawAt (-3) (-2) (-1) r hr hr1 q.1.2 q.2 : Measure ℝ≥0∞)))
      (fun q : JointSample => (interiorSubdiskChartField γ 1 2 3 r (LQGMetric.pairJInv ⊤ q.1.1.1, q.1.2),
        (limitExitLawAt 1 2 3 r hr hr1 q.1.2 q.2 : Measure ℝ≥0∞))) ν'' := by
  classical
  have hP : IsProbabilityMeasure S.P := hS.isProbabilityMeasure
  have hνP : IsProbabilityMeasure ν'' := hν''
  -- the mesh of the grid tends to `0`
  have h213 := FirstPass.Derived.greenKernelLowerBoundStmt_of_reference_of_forall_gamma hν hν href hU
  have h214 := FirstPass.Derived.exitTimeUpperBoundStmt_of_greenKernelUpper
    (FirstPass.Derived.greenKernelUpperBoundStmt_of_reference_of_forall_gamma hν href hU)
  have hmε := FirstPass.Derived.tendsto_mε_atTop_of_uniformStart h213 h214 hN4 hγ hγ2 hS hε0 hε
  -- the windows are almost surely good
  obtain ⟨hgood₁, -⟩ := hI.1 γ hγ hγ2 Ω S hS η' hη' hae H hH hrep
  obtain ⟨hgood₂, -⟩ := hI.2 γ hγ hγ2 Ω S hS η' hη' hae H hH hrep
  have hdata : Measurable fun ω => ((LQGMetric.pairJ ⊤ (H ω), E ω), η' ω) :=
    ((measurable_pairJ_top.comp hH).prodMk hE).prodMk hη'
  have hZ : ∀ n, AEMeasurable
      (fun ω => (((LQGMetric.pairJ ⊤ (H ω), E ω), η' ω), interpWalkLaw S η' (ε n) ω)) S.P := fun n =>
    hdata.aemeasurable.prodMk (aemeasurable_interpWalkLaw hS hη' hae (hε0 n))
  -- measurability of the limit coordinates
  have hXf : ∀ a u b : ℝ, Measurable fun q : JointSample =>
      interiorSubdiskChartField γ a u b r (LQGMetric.pairJInv ⊤ q.1.1.1, q.1.2) := fun a u b =>
    (measurable_interiorSubdiskChartField γ a u b hr hr1).comp
      (((LQGMetric.measurable_pairJInv ⊤).comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
        (measurable_snd.comp measurable_fst))
  have hXp : ∀ a u b : ℝ, Measurable fun q : JointSample => limitExitLawAt a u b r hr hr1 q.1.2 q.2 :=
    fun a u b => by
    refine measurable_probabilityMeasure_of_integral fun g => ?_
    have hm := measurable_integral_comp_exit
      (μf := fun q : JointSample => (q.2 (q.1.2 u) : ProbabilityMeasure (ContinuousPath ℂ)))
      (Df := fun q : JointSample => interiorSubdiskGap a u b r hr hr1 q.1.2)
      (measurable_marked_law u)
      ((measurable_interiorSubdiskGap a u b r hr hr1).comp (measurable_snd.comp measurable_fst))
      measurable_exitTime_gapDomain g
    convert hm using 1
    funext q
    exact integral_map (measurable_exitTime_of_gap _).aemeasurable g.continuous.measurable.aestronglyMeasurable
  -- the grid exit coordinates at level `n` are measurable
  have hUm : ∀ (a u b : ℝ) (A : Finset 𝓓(unitDiscOpens, ℝ)) (B : Finset (ℝ≥0∞ →ᵇ ℝ)) (n : ℕ),
      AEMeasurable (fun ω => finCoords A B (interiorSubdiskChartField γ a u b r (H ω, η' ω),
        gridExitLawAt (Real.toNNReal (S.mε (ε n)))⁻¹ a u b r hr hr1 (η' ω) (interpWalkLaw S η' (ε n) ω)))
        S.P := by
    intro a u b A B n
    have hw : AEMeasurable (fun ω => ((((LQGMetric.pairJ ⊤ (H ω), E ω), η' ω), interpWalkLaw S η' (ε n) ω),
        subdiskData γ a u b r hr hr1 A ((LQGMetric.pairJ ⊤ (H ω), E ω), η' ω))) S.P :=
      (hZ n).prodMk ((measurable_subdiskData γ a u b r hr hr1 A).comp hdata).aemeasurable
    refine ((measurable_gridCoordsAdj B (Real.toNNReal (S.mε (ε n)))⁻¹ u).comp_aemeasurable hw).congr
      (ae_of_all _ fun ω => ?_)
    show gridCoordsAdj B _ u (((LQGMetric.pairJ ⊤ (H ω), E ω), η' ω), interpWalkLaw S η' (ε n) ω)
      (subdiskData γ a u b r hr hr1 A ((LQGMetric.pairJ ⊤ (H ω), E ω), η' ω)) = _
    rw [gridCoordsAdj_subdiskData, LQGMetric.pairJInv_pairJ]
  -- closeness of the recorded and the grid exit integrals
  have hcl₁ := fun (g : ℝ≥0∞ →ᵇ ℝ) (δ : ℝ) (hδ : 0 < δ) =>
    tendsto_prob_abs_sub_interiorExitLaw hγ hγ2 hS hη' hae hε0 hε hEnvS hN4 hν href hU hN5a
      (-3) (-2) (-1) r (by norm_num) (by norm_num) hr hr1 hgood₁ g hδ
  have hcl₂ := fun (g : ℝ≥0∞ →ᵇ ℝ) (δ : ℝ) (hδ : 0 < δ) =>
    tendsto_prob_abs_sub_interiorExitLaw hγ hγ2 hS hη' hae hε0 hε hEnvS hN4 hν href hU hN5a
      1 2 3 r (by norm_num) (by norm_num) hr hr1 hgood₂ g hδ
  have hfin : ∀ (A A' : Finset 𝓓(unitDiscOpens, ℝ)) (B B' : Finset (ℝ≥0∞ →ᵇ ℝ)),
      IndepFun (fun q : JointSample => finCoords A B (interiorSubdiskChartField γ (-3) (-2) (-1) r
          (LQGMetric.pairJInv ⊤ q.1.1.1, q.1.2), limitExitLawAt (-3) (-2) (-1) r hr hr1 q.1.2 q.2))
        (fun q : JointSample => finCoords A' B' (interiorSubdiskChartField γ 1 2 3 r
          (LQGMetric.pairJInv ⊤ q.1.1.1, q.1.2), limitExitLawAt 1 2 3 r hr hr1 q.1.2 q.2)) ν'' := by
    intro A A' B B'
    let X : JointSample → (A → ℝ) × (B → ℝ) := fun q => finCoords A B (interiorSubdiskChartField γ (-3) (-2) (-1) r
          (LQGMetric.pairJInv ⊤ q.1.1.1, q.1.2), limitExitLawAt (-3) (-2) (-1) r hr hr1 q.1.2 q.2)
    let Y : JointSample → (A' → ℝ) × (B' → ℝ) := fun q => finCoords A' B' (interiorSubdiskChartField γ 1 2 3 r
          (LQGMetric.pairJInv ⊤ q.1.1.1, q.1.2), limitExitLawAt 1 2 3 r hr hr1 q.1.2 q.2)
    have hXm : Measurable X := (measurable_finCoords A B).comp ((hXf _ _ _).prodMk (hXp _ _ _))
    have hYm : Measurable Y := (measurable_finCoords A' B').comp ((hXf _ _ _).prodMk (hXp _ _ _))
    -- the grid coordinates at level `n`
    let Un : ℕ → Ω → (A → ℝ) × (B → ℝ) := fun n ω => finCoords A B
      (interiorSubdiskChartField γ (-3) (-2) (-1) r (H ω, η' ω),
        gridExitLawAt (Real.toNNReal (S.mε (ε n)))⁻¹ (-3) (-2) (-1) r hr hr1 (η' ω) (interpWalkLaw S η' (ε n) ω))
    let Vn : ℕ → Ω → (A' → ℝ) × (B' → ℝ) := fun n ω => finCoords A' B'
      (interiorSubdiskChartField γ 1 2 3 r (H ω, η' ω),
        gridExitLawAt (Real.toNNReal (S.mε (ε n)))⁻¹ 1 2 3 r hr hr1 (η' ω) (interpWalkLaw S η' (ε n) ω))
    have hUn : ∀ n, AEMeasurable (Un n) S.P := fun n => hUm _ _ _ A B n
    have hVn : ∀ n, AEMeasurable (Vn n) S.P := fun n => hUm _ _ _ A' B' n
    -- the recorded coordinates at level `n`
    let Xn : ℕ → Ω → (A → ℝ) × (B → ℝ) := fun n ω => finCoords A B
      (interiorSubdiskChartField γ (-3) (-2) (-1) r (H ω, η' ω),
        interiorRecordedExitLaw S η' (-3) (-2) (-1) (ε n) r ω)
    let Yn : ℕ → Ω → (A' → ℝ) × (B' → ℝ) := fun n ω => finCoords A' B'
      (interiorSubdiskChartField γ 1 2 3 r (H ω, η' ω), interiorRecordedExitLaw S η' 1 2 3 (ε n) r ω)
    have hXn : ∀ n, AEMeasurable (Xn n) S.P := fun n =>
      (measurable_finCoords A B).comp_aemeasurable
        ((((measurable_interiorSubdiskChartField γ (-3) (-2) (-1) hr hr1).comp (hH.prodMk hη')).aemeasurable).prodMk
          (aemeasurable_interiorRecordedExitLaw hI.1 hγ hγ2 S hS η' hη' hae H hH hrep (hε0 n) r))
    have hYn : ∀ n, AEMeasurable (Yn n) S.P := fun n =>
      (measurable_finCoords A' B').comp_aemeasurable
        ((((measurable_interiorSubdiskChartField γ 1 2 3 hr hr1).comp (hH.prodMk hη')).aemeasurable).prodMk
          (aemeasurable_interiorRecordedExitLaw hI.2 hγ hγ2 S hS η' hη' hae H hH hrep (hε0 n) r))
    have hindn : ∀ n, IndepFun (Xn n) (Yn n) S.P := fun n =>
      (indepFun_subdiskFieldRecordedExitLaw hI hDMS hγ hγ2 S hS η' hη' hae H hH hrep (hε0 n) r hr hr1).comp
        (measurable_finCoords A B) (measurable_finCoords A' B')
    -- the joint laws
    let ρ : ℕ → ProbabilityMeasure (((A → ℝ) × (B → ℝ)) × ((A' → ℝ) × (B' → ℝ))) := fun n =>
      ⟨S.P.map fun ω => (Un n ω, Vn n ω),
        (Measure.isProbabilityMeasure_map_iff ((hUn n).prodMk (hVn n))).2 hP⟩
    let ρ₀ : ProbabilityMeasure (((A → ℝ) × (B → ℝ)) × ((A' → ℝ) × (B' → ℝ))) :=
      ⟨ν''.map fun q => (X q, Y q),
        (Measure.isProbabilityMeasure_map_iff (hXm.prodMk hYm).aemeasurable).2 hνP⟩
    have hρ : Tendsto ρ atTop (𝓝 ρ₀) := by
      refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun Φ => ?_
      have h1 : ∀ n, ∫ z, Φ z ∂(ρ n : Measure (((A → ℝ) × (B → ℝ)) × ((A' → ℝ) × (B' → ℝ)))) =
          ∫ ω, Φ (Un n ω, Vn n ω) ∂S.P := fun n =>
        integral_map ((hUn n).prodMk (hVn n)) Φ.continuous.aestronglyMeasurable
      have h2 : ∫ z, Φ z ∂(ρ₀ : Measure (((A → ℝ) × (B → ℝ)) × ((A' → ℝ) × (B' → ℝ)))) =
          ∫ q, Φ (X q, Y q) ∂ν'' :=
        integral_map (hXm.prodMk hYm).aemeasurable Φ.continuous.aestronglyMeasurable
      rw [h2]
      exact (tendsto_integral_subdisk_joint γ hγ hγ2 Ω S hS η' hη' hae H hH hrep E hE ε hε0 hε hmε ν'' hν''
        hconv hspeed (-3) (-2) (-1) 1 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) r hr hr1 A A' B B' Φ).congr fun n => (h1 n).symm
    -- closeness in probability
    have hclose₁ : ∀ δ : ℝ≥0∞, 0 < δ →
        Tendsto (fun n => S.P {ω | δ ≤ edist (Xn n ω) (Un n ω)}) atTop (𝓝 0) := by
      refine tendsto_measure_le_edist_prod (x := fun n ω => (Xn n ω).1) (u := fun n ω => (Un n ω).1)
        (y := fun n ω => (Xn n ω).2) (v := fun n ω => (Un n ω).2) ?_ ?_
      · exact tendsto_measure_le_edist_of_ae_eq fun n => ae_of_all _ fun ω => rfl
      · refine tendsto_measure_le_edist_pi fun g => ?_
        exact tendsto_measure_le_edist_of_abs_sub (hcl₁ g.1)
    have hclose₂ : ∀ δ : ℝ≥0∞, 0 < δ →
        Tendsto (fun n => S.P {ω | δ ≤ edist (Yn n ω) (Vn n ω)}) atTop (𝓝 0) := by
      refine tendsto_measure_le_edist_prod (x := fun n ω => (Yn n ω).1) (u := fun n ω => (Vn n ω).1)
        (y := fun n ω => (Yn n ω).2) (v := fun n ω => (Vn n ω).2) ?_ ?_
      · exact tendsto_measure_le_edist_of_ae_eq fun n => ae_of_all _ fun ω => rfl
      · refine tendsto_measure_le_edist_pi fun g => ?_
        exact tendsto_measure_le_edist_of_abs_sub (hcl₂ g.1)
    exact LatticeProb.indepFun_of_tendsto_law_of_coupled hXn hYn hUn hVn hXm.aemeasurable hYm.aemeasurable
      hindn (ρ := ρ) (ρ₀ := ρ₀) (fun _ => rfl) rfl hρ (tendsto_measure_le_edist_prod hclose₁ hclose₂)
  exact indepFun_prod_of_forall_finset (hXf _ _ _) (hXf _ _ _) (hXp _ _ _) (hXp _ _ _) hfin

end MatedCRT
