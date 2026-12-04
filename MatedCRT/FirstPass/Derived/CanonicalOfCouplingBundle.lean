import MatedCRT.FirstPass.Derived.CanonicalCountedFormsEnvelopePolygonal
import MatedCRT.FirstPass.Derived.SheffieldWangEnvelopeHolds
import MatedCRT.FirstPass.Derived.ZeroConePolygonalConfigurationHolds
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawFinal
import MatedCRT.FirstPass.Derived.WindowFrontierJordanOfCoupling
import MatedCRT.FirstPass.Derived.DMSIndependenceLawOfCoupling

/-!
# Theorems 1.4 and 1.6 at the canonical model from one coupling per `γ`

`CanonicalCountedFormsEnvelopePolygonal.lean` proves Theorems 1.4 and 1.6 at the canonical space-filling SLE model
`ProbeMi.canonicalSLEModel ν` from three premises, once the polygonal configuration and the envelope bounds are
proved: the mating-of-trees couplings `hcpl` with code law `ν (16 / γ²)`, the Jordan frontier of the windows `hJ`, and
the past/future independence law `hDMS ν`. Each of the last two follows
from one coupling per `γ` (`windowFrontierJordanGenuineCurve_of_coupling`,
`dmsIntrinsicPastFutureIndependenceLaw_of_coupling`), so a single coupling per `γ` on the sample space `ℝ` carrying
the code law, the Jordan windows of its area-parametrized curve and one pair of versions of the cone field and the curve
with the stationarity and the independence of the intrinsic wedges gives all three premises.

## Main statements

* `closed_1_4_and_1_6_canonical_of_couplingBundle`: Theorems 1.4 and 1.6 at `ProbeMi.canonicalSLEModel ν` from one
  such coupling for every `0 < γ < 2`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open _root_.MatedCRTHarmonic _root_.MatedCRTHarmonic.MatedCRT
open scoped NNReal

open MatedCRT.GMS310Transfer

namespace MatedCRT.FirstPass.Derived

/-- **Theorems 1.4 and 1.6 at the canonical space-filling SLE model from one coupling per `γ`.** For every
`0 < γ < 2` let there be a mating-of-trees coupling on `ℝ` whose Lebesgue-parametrized curve has the code law
`ν (16 / γ²)`, whose area-parametrized curve has Jordan frontiers of the windows at fixed times, and with measurable
versions `H, η'` of the cone field and of the area-parametrized curve satisfying the stationarity (1.9) and the
independence of the past and future intrinsic curve-decorated wedges. Then Theorems 1.4 and 1.6 hold at
`ProbeMi.canonicalSLEModel ν`. -/
theorem closed_1_4_and_1_6_canonical_of_couplingBundle (ν : ℝ → Measure SLEPathCode)
    (hB : ∀ γ : ℝ, 0 < γ → γ < 2 →
      ∃ (P : Measure ℝ) (X X₀ hIG₀ : ℝ → Field) (B B' B₀ B₀' : ℝ≥0 → ℝ → ℝ) (U : ℝ → ℝ)
        (ηL η η₀ : ℝ → C(ℝ, ℂ)) (bm : ℝ → Path2),
        IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm ∧
        P.map (fun ω => slePathCode (ηL ω)) = ν (16 / γ ^ 2) ∧
        (∀ a u b : ℝ, a < u → u < b → ∀ᵐ ω ∂P, LQGMetric.JordanMap.IsJordanCurve
          (frontier (connectedComponentIn (interior (η ω '' Icc a b)) (η ω u)))) ∧
        ∃ (H : ℝ → LQGMetric.DistC) (η' : ℝ → C(ℝ, ℂ)), Measurable H ∧
          (∀ᵐ ω ∂P, ∀ φ : LQGMetric.TestC, coneField (X ω)
            (coneRadial γ γ (fun u => B u ω) (fun u => B' u ω)) φ = H ω φ) ∧
          Measurable η' ∧ (∀ᵐ ω ∂P, η' ω = η ω) ∧
          (∀ t : ℝ, ∀ A : Set (LQGMetric.DistC × C(ℝ, ℂ)), MeasurableSet[curveDecoratedSurfaceSigma γ univ] A →
            P ((fun ω => (H ω, η' ω)) ⁻¹' A) = P ((fun ω => lqgAreaTimeRecentre t (H ω, η' ω)) ⁻¹' A)) ∧
          Indep (MeasurableSpace.comap (fun ω => (H ω, η' ω)) (intrinsicCurveDecoratedSurfaceSigma γ (Iic 0)))
            (MeasurableSpace.comap (fun ω => (H ω, η' ω)) (intrinsicCurveDecoratedSurfaceSigma γ (Ici 0))) P) :
    ConvergenceOfIDLAStmt (ProbeMi.canonicalSLEModel ν) ∧
      ConvergenceOfDivSandpileStmt (ProbeMi.canonicalSLEModel ν) := by
  choose P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm D hcode hJord H η' hHm hHae hη'm hη'ae hstat hindep using hB
  have hcpl : ∀ γ : ℝ, 0 < γ → γ < 2 →
      ∃ (P : Measure ℝ) (X X₀ hIG₀ : ℝ → Field) (B B' B₀ B₀' : ℝ≥0 → ℝ → ℝ) (U : ℝ → ℝ)
        (ηL η η₀ : ℝ → C(ℝ, ℂ)) (bm : ℝ → Path2),
        IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm ∧
        P.map (fun ω => slePathCode (ηL ω)) = ν (16 / γ ^ 2) := fun γ hγ0 hγ2 =>
    ⟨P γ hγ0 hγ2, X γ hγ0 hγ2, X₀ γ hγ0 hγ2, hIG₀ γ hγ0 hγ2, B γ hγ0 hγ2, B' γ hγ0 hγ2, B₀ γ hγ0 hγ2,
      B₀' γ hγ0 hγ2, U γ hγ0 hγ2, ηL γ hγ0 hγ2, η γ hγ0 hγ2, η₀ γ hγ0 hγ2, bm γ hγ0 hγ2, D γ hγ0 hγ2,
      hcode γ hγ0 hγ2⟩
  have hJ : WindowFrontierJordanGenuineCurve :=
    windowFrontierJordanGenuineCurve_of_coupling fun γ hγ0 hγ2 =>
      ⟨P γ hγ0 hγ2, X γ hγ0 hγ2, X₀ γ hγ0 hγ2, hIG₀ γ hγ0 hγ2, B γ hγ0 hγ2, B' γ hγ0 hγ2, B₀ γ hγ0 hγ2,
        B₀' γ hγ0 hγ2, U γ hγ0 hγ2, ηL γ hγ0 hγ2, η γ hγ0 hγ2, η₀ γ hγ0 hγ2, bm γ hγ0 hγ2, D γ hγ0 hγ2,
        hJord γ hγ0 hγ2⟩
  have hpoly : ∀ (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) {P : Measure ℝ} {X X₀ hIG₀ : ℝ → Field}
      {B B' B₀ B₀' : ℝ≥0 → ℝ → ℝ} {U : ℝ → ℝ} {ηL η η₀ : ℝ → C(ℝ, ℂ)} {bm : ℝ → Path2}
      (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm),
      ZeroConePolygonalConfiguration D hγ :=
    fun γ hγ {_ _ _ _ _ _ _ _ _ _ _ _ _} D =>
      ZeroConePolygonal.zeroConePolygonalConfiguration_of_lemmaA4Law D hγ
        (zeroConeUniformRootLemmaA4Law_holds γ hγ)
  have hDMS : DMSIntrinsicPastFutureIndependenceLaw ν :=
    dmsIntrinsicPastFutureIndependenceLaw_of_coupling fun γ hγ0 hγ2 =>
      ⟨ℝ, inferInstance, P γ hγ0 hγ2, X γ hγ0 hγ2, X₀ γ hγ0 hγ2, hIG₀ γ hγ0 hγ2, B γ hγ0 hγ2, B' γ hγ0 hγ2,
        B₀ γ hγ0 hγ2, B₀' γ hγ0 hγ2, U γ hγ0 hγ2, ηL γ hγ0 hγ2, η γ hγ0 hγ2, η₀ γ hγ0 hγ2, bm γ hγ0 hγ2,
        D γ hγ0 hγ2, hcode γ hγ0 hγ2, H γ hγ0 hγ2, η' γ hγ0 hγ2, hHm γ hγ0 hγ2, hHae γ hγ0 hγ2,
        hη'm γ hγ0 hγ2, hη'ae γ hγ0 hγ2, hstat γ hγ0 hγ2, hindep γ hγ0 hγ2⟩
  exact ⟨closed_1_4_quantumConeScaling_coneDimension_canonical_of_coupling_envelope_polygonal ν hcpl hpoly
      sheffieldWangEnvelope_holds hJ hDMS,
    closed_1_6_quantumConeScaling_coneDimension_canonical_of_coupling_envelope_polygonal ν hcpl hpoly
      sheffieldWangEnvelope_holds hJ hDMS⟩

end MatedCRT.FirstPass.Derived
