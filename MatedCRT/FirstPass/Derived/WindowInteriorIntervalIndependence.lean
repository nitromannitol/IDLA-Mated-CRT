import MatedCRT.FirstPass.Derived.WindowInteriorIntervalInput
import MatedCRT.FirstPass.Derived.WindowChartBGIntrinsicIndependenceLaw

/-!
# Independence of interior interval observations

At each positive mesh the two intrinsic interval observations are independent and agree almost
surely with the observations of the same field and curve representatives in the environment.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set
open _root_.MatedCRTHarmonic.MatedCRT

namespace MatedCRT

/-- Intrinsic versions of the two interval observations are independent at a fixed positive mesh. -/
theorem exists_indep_interiorIntervalObs {𝒮 : SpaceFillingSLEModel}
    (hI : WindowInteriorIntervalInput 𝒮) (hDMS : DMS21IntrinsicPastFutureIndependence 𝒮)
    {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {Ω : Type} [MeasurableSpace Ω]
    (S : MatedCRTEnv Ω) (hS : S.IsValid 𝒮 γ)
    (η' : Ω → C(ℝ, ℂ)) (hη : Measurable η') (hηae : ∀ᵐ ω ∂S.P, ⇑(η' ω) = S.η ω)
    (H : Ω → LQGMetric.DistC) (hH : Measurable H)
    (hHae : ∀ᵐ ω ∂S.P, ∀ φ : LQGMetric.TestC, S.hC ω φ = H ω φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F G : LQGMetric.DistC × C(ℝ, ℂ) → InteriorMeshCode,
      Measurable[intrinsicCurveDecoratedSurfaceSigma γ (Iic 0)] F ∧
      Measurable[intrinsicCurveDecoratedSurfaceSigma γ (Ici 0)] G ∧
      (∀ᵐ ω ∂S.P, interiorWindowGood (-3) (-2) (-1) (η' ω) ∧
        interiorWindowGood 1 2 3 (η' ω) ∧
        F (H ω, η' ω) = interiorIntervalObs (-3) (-2) (-1) ε (η' ω) (S.mult ε ω) ∧
        G (H ω, η' ω) = interiorIntervalObs 1 2 3 ε (η' ω) (S.mult ε ω)) ∧
      IndepFun (fun ω => F (H ω, η' ω)) (fun ω => G (H ω, η' ω)) S.P := by
  obtain ⟨hgoodF, hF⟩ := hI.1 γ hγ hγ2 Ω S hS η' hη hηae H hH hHae
  obtain ⟨hgoodG, hG⟩ := hI.2 γ hγ hγ2 Ω S hS η' hη hηae H hH hHae
  obtain ⟨F, hFm, hFae⟩ := hF ε hε
  obtain ⟨G, hGm, hGae⟩ := hG ε hε
  refine ⟨F, G, hFm, hGm, ?_, ?_⟩
  · filter_upwards [hgoodF, hgoodG, hFae, hGae] with ω h₁ h₂ h₃ h₄
    exact ⟨h₁, h₂, h₃, h₄⟩
  · have hind := hDMS γ hγ hγ2 Ω S hS H hH hHae η' hη hηae 0
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left
      (indep_of_indep_of_le_right hind (comap_comp_le_comap_of_measurable hGm _))
      (comap_comp_le_comap_of_measurable hFm _)

/-- The actual interval observations are independent at a fixed positive mesh. -/
theorem indepFun_interiorIntervalObs {𝒮 : SpaceFillingSLEModel}
    (hI : WindowInteriorIntervalInput 𝒮) (hDMS : DMS21IntrinsicPastFutureIndependence 𝒮)
    {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {Ω : Type} [MeasurableSpace Ω]
    (S : MatedCRTEnv Ω) (hS : S.IsValid 𝒮 γ)
    (η' : Ω → C(ℝ, ℂ)) (hη : Measurable η') (hηae : ∀ᵐ ω ∂S.P, ⇑(η' ω) = S.η ω)
    (H : Ω → LQGMetric.DistC) (hH : Measurable H)
    (hHae : ∀ᵐ ω ∂S.P, ∀ φ : LQGMetric.TestC, S.hC ω φ = H ω φ)
    {ε : ℝ} (hε : 0 < ε) :
    IndepFun (fun ω => interiorIntervalObs (-3) (-2) (-1) ε (η' ω) (S.mult ε ω))
      (fun ω => interiorIntervalObs 1 2 3 ε (η' ω) (S.mult ε ω)) S.P := by
  obtain ⟨F, G, _, _, hae, hind⟩ :=
    exists_indep_interiorIntervalObs hI hDMS hγ hγ2 S hS η' hη hηae H hH hHae hε
  exact hind.congr (hae.mono fun _ h => h.2.2.1) (hae.mono fun _ h => h.2.2.2)

/-- The fixed-mesh independence follows from the intrinsic half-law for a normalized SLE model. -/
theorem exists_indep_interiorIntervalObs_of_externalLaw {ν : ℝ → Measure SLEPathCode}
    {𝒮 : SpaceFillingSLEModel} (hI : WindowInteriorIntervalInput 𝒮)
    (hDMS : DMSIntrinsicPastFutureIndependenceLaw ν) (hLaw : HasNormalizedSLELaw 𝒮 ν)
    {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {Ω : Type} [MeasurableSpace Ω]
    (S : MatedCRTEnv Ω) (hS : S.IsValid 𝒮 γ)
    (η' : Ω → C(ℝ, ℂ)) (hη : Measurable η') (hηae : ∀ᵐ ω ∂S.P, ⇑(η' ω) = S.η ω)
    (H : Ω → LQGMetric.DistC) (hH : Measurable H)
    (hHae : ∀ᵐ ω ∂S.P, ∀ φ : LQGMetric.TestC, S.hC ω φ = H ω φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F G : LQGMetric.DistC × C(ℝ, ℂ) → InteriorMeshCode,
      Measurable[intrinsicCurveDecoratedSurfaceSigma γ (Iic 0)] F ∧
      Measurable[intrinsicCurveDecoratedSurfaceSigma γ (Ici 0)] G ∧
      (∀ᵐ ω ∂S.P, interiorWindowGood (-3) (-2) (-1) (η' ω) ∧
        interiorWindowGood 1 2 3 (η' ω) ∧
        F (H ω, η' ω) = interiorIntervalObs (-3) (-2) (-1) ε (η' ω) (S.mult ε ω) ∧
        G (H ω, η' ω) = interiorIntervalObs 1 2 3 ε (η' ω) (S.mult ε ω)) ∧
      IndepFun (fun ω => F (H ω, η' ω)) (fun ω => G (H ω, η' ω)) S.P :=
  exists_indep_interiorIntervalObs hI (dms21IntrinsicPastFutureIndependence_of_externalLaw hDMS hLaw)
    hγ hγ2 S hS η' hη hηae H hH hHae hε

end MatedCRT
