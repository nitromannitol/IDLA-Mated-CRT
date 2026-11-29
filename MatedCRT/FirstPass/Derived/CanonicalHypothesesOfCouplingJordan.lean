import MatedCRT.Assembly.Canonical
import MatedCRT.FirstPass.Derived.CanonicalCountedFormsEnvelopePolygonal
import MatedCRT.FirstPass.Derived.SheffieldWangEnvelopeHolds
import MatedCRT.FirstPass.Derived.ZeroConePolygonalConfigurationOfCoupling

/-!
# The canonical hypotheses from the couplings, the Jordan frontier and the independence law

`canonicalHypotheses_of_coupling_jordan_pastFuture` proves `CanonicalHypotheses ν` (`MatedCRT/Assembly/Canonical.lean`),
the premises of Theorems 1.4 and 1.6 at the canonical space-filling SLE model, from three inputs:

* `hcpl`: the mating-of-trees coupling (Duplantier–Miller–Sheffield, arXiv:1409.7055, Theorem 1.9);
* `hJ`: the Jordan frontier of the windows for one curve per correlated Brownian pair,
  `WindowFrontierJordanGenuineCurve` (it rests on the coupling of `hcpl`);
* `hDMS`: the past/future independence law of Duplantier–Miller–Sheffield, Theorem 1.9,
  `DMSIntrinsicPastFutureIndependenceLaw ν`.

The comparison of the stopped curves (`tutteLP`) and the chart forms (`chartField`) are built from these as in
`closed_1_4_quantumConeScaling_coneDimension_canonical_of_coupling_envelope_polygonal`, with the polygonal cell
configuration of the zero-cone walk of Gwynne–Miller–Sheffield (arXiv:1705.11161), Lemma 3.5
(`zeroConePolygonalConfiguration_holds`), and the envelope bounds of Sheffield–Wang (arXiv:1605.06171, proof of
Theorem 1.2) (`sheffieldWangEnvelope_holds`) proved.

## Main statements

* `canonicalHypotheses_of_coupling_jordan_pastFuture`: `CanonicalHypotheses ν` from `hcpl`, `hJ` and `hDMS`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric MarkovProcess
open _root_.HarmonicBalls _root_.LQGMetric _root_.MatedCRTHarmonic _root_.MatedCRTHarmonic.MatedCRT
open scoped NNReal ENNReal BoundedContinuousFunction

open MatedCRT.GMS310Transfer

namespace MatedCRT.FirstPass.Derived

/-- **The canonical hypotheses** `CanonicalHypotheses ν` from `hcpl`, `hJ` and `hDMS`. -/
theorem canonicalHypotheses_of_coupling_jordan_pastFuture
    (ν : ℝ → Measure SLEPathCode)
    (hcpl : ∀ γ : ℝ, 0 < γ → γ < 2 →
      ∃ (P : Measure ℝ) (X X₀ hIG₀ : ℝ → Field) (B B' B₀ B₀' : ℝ≥0 → ℝ → ℝ) (U : ℝ → ℝ)
        (ηL η η₀ : ℝ → C(ℝ, ℂ)) (bm : ℝ → Path2),
        IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm ∧
        P.map (fun ω => slePathCode (ηL ω)) = ν (16 / γ ^ 2))
    (hJ : WindowFrontierJordanGenuineCurve) (hDMS : DMSIntrinsicPastFutureIndependenceLaw ν) :
    CanonicalHypotheses ν := by
  have hT := PeanosphereTriplePoints.correlatedBMPeanosphereTriplePointsNoContinuum_holds
  have hTutteLP := tutteLP_canonical_of_theorem310_quenchedZeroCone ν hcpl gmsTheorem310
    (fun γ hγ {_ _ _ _ _ _ _ _ _ _ _ _ _} D => ZeroConePolygonal.zeroConePolygonalConfiguration_holds D hγ)
    (correlatedBMNoCommonLocalMin planarBMNoTwoSidedConePoints) hT
    (fun γ _ => coneAnnulusAreaLawEquivalence γ)
    (fun γ _ => coneConfigReconstruction_of_peanosphereTriplePoints hT γ)
  have hC := bg20ChartFieldInput_canonical_of_chartSteps_cellSide ν hcpl hTutteLP
    (fun γ h0 h2 => lqgMeasureChartStmt_of_envelope sheffieldWangEnvelope_holds γ h0 h2)
    (windowFrontierJordanInput_of_genuineCurve hJ _) hDMS
    (matingOfTreesCellSideIdentity_of_peanosphere planarBMNoTwoSidedConePoints hT)
    MatedCRT.BrownianBeurling.brownianBeurlingEstimate
  exact ⟨hcpl, hTutteLP, hC⟩

end MatedCRT.FirstPass.Derived
