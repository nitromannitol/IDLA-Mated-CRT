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

end MatedCRT
