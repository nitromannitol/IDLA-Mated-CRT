import MatedCRT.Assembly.Canonical
import MatedCRT.FirstPass.Derived.InteriorIntervalCanonicalBridge
import MatedCRT.FirstPass.Derived.CanonicalCountedFormsEnvelopePolygonal
import MatedCRT.FirstPass.Derived.SheffieldWangEnvelopeHolds
import MatedCRT.FirstPass.Derived.ZeroConePolygonalConfigurationOfCoupling

/-!
# The canonical hypotheses from the couplings, the interior interval input and the independence law

`canonicalHypotheses_of_coupling_jordan_pastFuture` proves `CanonicalHypotheses ν` (`MatedCRT/Assembly/Canonical.lean`),
the premises of Theorems 1.4 and 1.6 at the canonical space-filling SLE model, from three inputs:

* `hcpl`: the mating-of-trees coupling (Duplantier–Miller–Sheffield, arXiv:1409.7055, Theorem 1.9);
* `hI`: the interior interval input of the windows of the canonical model,
  `WindowInteriorIntervalInput (ProbeMi.canonicalSLEModel ν)`;
* `hDMS`: the past/future independence law of Duplantier–Miller–Sheffield, Theorem 1.9,
  `DMSIntrinsicPastFutureIndependenceLaw ν`.

The comparison of the stopped curves (`tutteLP`) is built from `hcpl` with the zero-cone walk of
Gwynne–Miller–Sheffield (arXiv:1705.11161), Lemma 3.5, and the local speed recovery (`localSpeedRecovery`) from
`hcpl`, `hI` and `hDMS` by `bg20LocalSpeedRecoveryInput_canonical_of_interval`, with the envelope bounds of
Sheffield–Wang (arXiv:1605.06171, proof of Theorem 1.2) proved.

## Main statements

* `canonicalHypotheses_of_coupling_jordan_pastFuture`: `CanonicalHypotheses ν` from `hcpl`, `hI` and `hDMS`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric MarkovProcess
open _root_.HarmonicBalls _root_.LQGMetric _root_.MatedCRTHarmonic _root_.MatedCRTHarmonic.MatedCRT
open scoped NNReal ENNReal BoundedContinuousFunction

open MatedCRT.GMS310Transfer

namespace MatedCRT.FirstPass.Derived

/-- **The canonical hypotheses** `CanonicalHypotheses ν` from `hcpl`, `hI` and `hDMS`. -/
theorem canonicalHypotheses_of_coupling_jordan_pastFuture
    (ν : ℝ → Measure SLEPathCode)
    (hcpl : ∀ γ : ℝ, 0 < γ → γ < 2 →
      ∃ (P : Measure ℝ) (X X₀ hIG₀ : ℝ → Field) (B B' B₀ B₀' : ℝ≥0 → ℝ → ℝ) (U : ℝ → ℝ)
        (ηL η η₀ : ℝ → C(ℝ, ℂ)) (bm : ℝ → Path2),
        IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm ∧
        P.map (fun ω => slePathCode (ηL ω)) = ν (16 / γ ^ 2))
    (hI : WindowInteriorIntervalInput (ProbeMi.canonicalSLEModel ν)) (hDMS : DMSIntrinsicPastFutureIndependenceLaw ν) :
    CanonicalHypotheses ν :=
  ⟨hcpl, tutteLP_canonical_of_coupling ν hcpl, bg20LocalSpeedRecoveryInput_canonical_of_interval ν hcpl hI hDMS⟩

end MatedCRT.FirstPass.Derived
