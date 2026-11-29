import MatedCRT.FirstPass.Derived.CanonicalCountedFormsBrownianInputs
import MatedCRT.FirstPass.Derived.GMS21Theorem310Bridge
import MatedCRT.FirstPass.Derived.GMS21CanonicalTutteLPQuenched
import MatedCRT.FirstPass.Derived.ConeAnnulusAreaLawEquivalenceHolds
import MatedCRT.FirstPass.Derived.ConeConfigReconstructionHolds
import MatedCRT.FirstPass.Derived.PeanosphereTriplePoints.PeanosphereTriplePointsHolds
import MatedCRT.FirstPass.Derived.PeanosphereTriplePoints.CellSideOfPeanosphere
import MatedCRT.FirstPass.Derived.LQGMeasureChartMain

/-!
# Theorems 1.4 and 1.6 at the canonical model from the couplings, the polygonal configuration and the envelope

The forms `closed_1_4_quantumConeScaling_coneDimension_canonical_of_coupling_tutteLP_chartField` and
`closed_1_6_quantumConeScaling_coneDimension_canonical_of_coupling_tutteLP_chartField`
(`CanonicalCountedFormsOfCouplingClock.lean`) with their premises `hTutteLP` and `hC` derived:

* `hTutteLP` by `tutteLP_canonical_of_theorem310_quenchedZeroCone` (Gwynne–Miller–Sheffield, arXiv:1705.11161, proof of
  Theorem 3.4, case 1), with Theorem 3.10 of arXiv:1807.07515 (`gmsTheorem310`), the cone points of planar Brownian
  motion (`planarBMNoTwoSidedConePoints`, Le Gall), the triple points of the Peanosphere curves
  (`correlatedBMPeanosphereTriplePointsNoContinuum_holds`), the equivalence of the laws of the area measures of the two
  quantum cones on a bounded annulus (`coneAnnulusAreaLawEquivalence`) and the reconstruction of the cone
  configuration (`coneConfigReconstruction_of_peanosphereTriplePoints`);
* `hC` by `bg20ChartFieldInput_canonical_of_chartSteps_cellSide` (`CanonicalCountedFormsChartSteps.lean`), with the
  coordinate change of the LQG measure from the envelope (`lqgMeasureChartStmt_of_envelope`), the window geometry from
  the Jordan frontier of one curve per correlated Brownian pair (`windowFrontierJordanInput_of_genuineCurve`), the
  cell-side identity from the same two statements on Brownian motion (`matingOfTreesCellSideIdentity_of_peanosphere`)
  and the Beurling estimate (`MatedCRT.BrownianBeurling.brownianBeurlingEstimate`).

Remaining premises:
* `hcpl`: the mating-of-trees coupling (Duplantier–Miller–Sheffield, arXiv:1409.7055, Theorem 1.9), package P1;
* `hpoly`: the polygonal cell configuration of the walk of the zero-cone cells, package N2 (IDLA-B);
* `hE`: `SheffieldWangEnvelope`, the envelope statement of Sheffield–Wang (2016), stated in
  `LQGMeasureChartInputs.lean` and proved as `sheffieldWangEnvelope_holds`;
* `hJ`: the Jordan frontier of the windows for one curve per correlated Brownian pair,
  `WindowFrontierJordanGenuineCurve`, package P1 (it rests on the coupling of `hcpl`);
* `hDMS`: the past/future independence law of Duplantier–Miller–Sheffield, Theorem 1.9,
  `DMSIntrinsicPastFutureIndependenceLaw ν`, package P1.

## Main statements

* `closed_1_4_quantumConeScaling_coneDimension_canonical_of_coupling_envelope_polygonal`: Theorem 1.4.
* `closed_1_6_quantumConeScaling_coneDimension_canonical_of_coupling_envelope_polygonal`: Theorem 1.6.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Metric MarkovProcess
open _root_.HarmonicBalls _root_.LQGMetric _root_.MatedCRTHarmonic _root_.MatedCRTHarmonic.MatedCRT
open scoped NNReal ENNReal BoundedContinuousFunction

open MatedCRT.GMS310Transfer

namespace MatedCRT.FirstPass.Derived

/-- **Theorem 1.4 at the canonical space-filling SLE model** from `hcpl`, `hpoly`, `hE`, `hJ` and `hDMS`. -/
theorem closed_1_4_quantumConeScaling_coneDimension_canonical_of_coupling_envelope_polygonal
    (ν : ℝ → Measure SLEPathCode)
    (hcpl : ∀ γ : ℝ, 0 < γ → γ < 2 →
      ∃ (P : Measure ℝ) (X X₀ hIG₀ : ℝ → Field) (B B' B₀ B₀' : ℝ≥0 → ℝ → ℝ) (U : ℝ → ℝ)
        (ηL η η₀ : ℝ → C(ℝ, ℂ)) (bm : ℝ → Path2),
        IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm ∧
        P.map (fun ω => slePathCode (ηL ω)) = ν (16 / γ ^ 2))
    (hpoly : ∀ (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) {P : Measure ℝ} {X X₀ hIG₀ : ℝ → Field}
      {B B' B₀ B₀' : ℝ≥0 → ℝ → ℝ} {U : ℝ → ℝ} {ηL η η₀ : ℝ → C(ℝ, ℂ)} {bm : ℝ → Path2}
      (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm), ZeroConePolygonalConfiguration D hγ)
    (hE : SheffieldWangEnvelope)
    (hJ : WindowFrontierJordanGenuineCurve) (hDMS : DMSIntrinsicPastFutureIndependenceLaw ν) :
    ConvergenceOfIDLAStmt (ProbeMi.canonicalSLEModel ν) := by
  have hT := PeanosphereTriplePoints.correlatedBMPeanosphereTriplePointsNoContinuum_holds
  have hTutteLP := tutteLP_canonical_of_theorem310_quenchedZeroCone ν hcpl gmsTheorem310 hpoly
    (correlatedBMNoCommonLocalMin planarBMNoTwoSidedConePoints) hT
    (fun γ _ => coneAnnulusAreaLawEquivalence γ)
    (fun γ _ => coneConfigReconstruction_of_peanosphereTriplePoints hT γ)
  have hC := bg20ChartFieldInput_canonical_of_chartSteps_cellSide ν hcpl hTutteLP
    (fun γ h0 h2 => lqgMeasureChartStmt_of_envelope hE γ h0 h2)
    (windowFrontierJordanInput_of_genuineCurve hJ _) hDMS
    (matingOfTreesCellSideIdentity_of_peanosphere planarBMNoTwoSidedConePoints hT)
    MatedCRT.BrownianBeurling.brownianBeurlingEstimate
  exact closed_1_4_quantumConeScaling_coneDimension_canonical_of_coupling_tutteLP_chartField ν hcpl hTutteLP hC

/-- **Theorem 1.6 at the canonical space-filling SLE model** from `hcpl`, `hpoly`, `hE`, `hJ` and `hDMS`. -/
theorem closed_1_6_quantumConeScaling_coneDimension_canonical_of_coupling_envelope_polygonal
    (ν : ℝ → Measure SLEPathCode)
    (hcpl : ∀ γ : ℝ, 0 < γ → γ < 2 →
      ∃ (P : Measure ℝ) (X X₀ hIG₀ : ℝ → Field) (B B' B₀ B₀' : ℝ≥0 → ℝ → ℝ) (U : ℝ → ℝ)
        (ηL η η₀ : ℝ → C(ℝ, ℂ)) (bm : ℝ → Path2),
        IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm ∧
        P.map (fun ω => slePathCode (ηL ω)) = ν (16 / γ ^ 2))
    (hpoly : ∀ (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) {P : Measure ℝ} {X X₀ hIG₀ : ℝ → Field}
      {B B' B₀ B₀' : ℝ≥0 → ℝ → ℝ} {U : ℝ → ℝ} {ηL η η₀ : ℝ → C(ℝ, ℂ)} {bm : ℝ → Path2}
      (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm), ZeroConePolygonalConfiguration D hγ)
    (hE : SheffieldWangEnvelope)
    (hJ : WindowFrontierJordanGenuineCurve) (hDMS : DMSIntrinsicPastFutureIndependenceLaw ν) :
    ConvergenceOfDivSandpileStmt (ProbeMi.canonicalSLEModel ν) := by
  have hT := PeanosphereTriplePoints.correlatedBMPeanosphereTriplePointsNoContinuum_holds
  have hTutteLP := tutteLP_canonical_of_theorem310_quenchedZeroCone ν hcpl gmsTheorem310 hpoly
    (correlatedBMNoCommonLocalMin planarBMNoTwoSidedConePoints) hT
    (fun γ _ => coneAnnulusAreaLawEquivalence γ)
    (fun γ _ => coneConfigReconstruction_of_peanosphereTriplePoints hT γ)
  have hC := bg20ChartFieldInput_canonical_of_chartSteps_cellSide ν hcpl hTutteLP
    (fun γ h0 h2 => lqgMeasureChartStmt_of_envelope hE γ h0 h2)
    (windowFrontierJordanInput_of_genuineCurve hJ _) hDMS
    (matingOfTreesCellSideIdentity_of_peanosphere planarBMNoTwoSidedConePoints hT)
    MatedCRT.BrownianBeurling.brownianBeurlingEstimate
  exact closed_1_6_quantumConeScaling_coneDimension_canonical_of_coupling_tutteLP_chartField ν hcpl hTutteLP hC

end MatedCRT.FirstPass.Derived
