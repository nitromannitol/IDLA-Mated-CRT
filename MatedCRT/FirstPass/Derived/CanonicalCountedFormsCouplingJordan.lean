import MatedCRT.FirstPass.Derived.CanonicalCountedFormsEnvelopePolygonal
import MatedCRT.FirstPass.Derived.SheffieldWangEnvelopeHolds
import MatedCRT.FirstPass.Derived.ZeroConePolygonalConfigurationHolds
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawFinal

/-!
# Theorems 1.4 and 1.6 at the canonical model from the couplings, the Jordan frontier and the independence law

The forms `closed_1_4_quantumConeScaling_coneDimension_canonical_of_coupling_envelope_polygonal` and
`closed_1_6_quantumConeScaling_coneDimension_canonical_of_coupling_envelope_polygonal`
(`CanonicalCountedFormsEnvelopePolygonal.lean`) with their premises `hpoly` and `hE` proved:

* `hpoly`, the polygonal cell configuration of the walk of the zero-cone cells for every mating-of-trees coupling, by
  `ZeroConePolygonal.zeroConePolygonalConfiguration_of_lemmaA4Law` with the law clause of Gwynne–Miller–Sheffield
  (arXiv:1705.11161), Lemma A.4, `zeroConeUniformRootLemmaA4Law_holds`;
* `hE : SheffieldWangEnvelope`, the envelope bounds of Sheffield–Wang (2016) (arXiv:1605.06171, proof of Theorem 1.2,
  pp. 10-11), by `sheffieldWangEnvelope_holds`.

Remaining premises, all of package P1:
* `hcpl`: the mating-of-trees coupling (Duplantier–Miller–Sheffield, arXiv:1409.7055, Theorem 1.9);
* `hJ`: the Jordan frontier of the windows for one curve per correlated Brownian pair,
  `WindowFrontierJordanGenuineCurve` (it rests on the coupling of `hcpl`);
* `hDMS`: the past/future independence law of Duplantier–Miller–Sheffield, Theorem 1.9,
  `DMSIntrinsicPastFutureIndependenceLaw ν`.

## Main statements

* `closed_1_4_quantumConeScaling_coneDimension_canonical_of_coupling_jordan_pastFuture`: Theorem 1.4.
* `closed_1_6_quantumConeScaling_coneDimension_canonical_of_coupling_jordan_pastFuture`: Theorem 1.6.
-/

set_option autoImplicit false

open MeasureTheory Set
open _root_.MatedCRTHarmonic _root_.MatedCRTHarmonic.MatedCRT
open scoped NNReal

open MatedCRT.GMS310Transfer

namespace MatedCRT.FirstPass.Derived

/-- **Theorem 1.4 at the canonical space-filling SLE model** from `hcpl`, `hJ` and `hDMS`. -/
theorem closed_1_4_quantumConeScaling_coneDimension_canonical_of_coupling_jordan_pastFuture
    (ν : ℝ → Measure SLEPathCode)
    (hcpl : ∀ γ : ℝ, 0 < γ → γ < 2 →
      ∃ (P : Measure ℝ) (X X₀ hIG₀ : ℝ → Field) (B B' B₀ B₀' : ℝ≥0 → ℝ → ℝ) (U : ℝ → ℝ)
        (ηL η η₀ : ℝ → C(ℝ, ℂ)) (bm : ℝ → Path2),
        IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm ∧
        P.map (fun ω => slePathCode (ηL ω)) = ν (16 / γ ^ 2))
    (hJ : WindowFrontierJordanGenuineCurve) (hDMS : DMSIntrinsicPastFutureIndependenceLaw ν) :
    ConvergenceOfIDLAStmt (ProbeMi.canonicalSLEModel ν) :=
  closed_1_4_quantumConeScaling_coneDimension_canonical_of_coupling_envelope_polygonal ν hcpl
    (fun γ hγ {P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm} D =>
      ZeroConePolygonal.zeroConePolygonalConfiguration_of_lemmaA4Law D hγ
      (zeroConeUniformRootLemmaA4Law_holds γ hγ))
    sheffieldWangEnvelope_holds hJ hDMS

/-- **Theorem 1.6 at the canonical space-filling SLE model** from `hcpl`, `hJ` and `hDMS`. -/
theorem closed_1_6_quantumConeScaling_coneDimension_canonical_of_coupling_jordan_pastFuture
    (ν : ℝ → Measure SLEPathCode)
    (hcpl : ∀ γ : ℝ, 0 < γ → γ < 2 →
      ∃ (P : Measure ℝ) (X X₀ hIG₀ : ℝ → Field) (B B' B₀ B₀' : ℝ≥0 → ℝ → ℝ) (U : ℝ → ℝ)
        (ηL η η₀ : ℝ → C(ℝ, ℂ)) (bm : ℝ → Path2),
        IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm ∧
        P.map (fun ω => slePathCode (ηL ω)) = ν (16 / γ ^ 2))
    (hJ : WindowFrontierJordanGenuineCurve) (hDMS : DMSIntrinsicPastFutureIndependenceLaw ν) :
    ConvergenceOfDivSandpileStmt (ProbeMi.canonicalSLEModel ν) :=
  closed_1_6_quantumConeScaling_coneDimension_canonical_of_coupling_envelope_polygonal ν hcpl
    (fun γ hγ {P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm} D =>
      ZeroConePolygonal.zeroConePolygonalConfiguration_of_lemmaA4Law D hγ
      (zeroConeUniformRootLemmaA4Law_holds γ hγ))
    sheffieldWangEnvelope_holds hJ hDMS

end MatedCRT.FirstPass.Derived
