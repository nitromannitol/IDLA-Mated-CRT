import MatedCRT.FirstPass.Derived.ZeroConeTailOfLemmaA1
import MatedCRT.FirstPass.Derived.ZeroConeJointStepsProof
import LatticeProb.Bonanno.MatedCRTHarmonic.IGLaw.OPositiveRadii

/-!
# Scale and translation invariance in law of whole-plane space-filling SLE

`spaceFillingSLESimilarityLaw` proves `SpaceFillingSLESimilarityLaw` (`ZeroConeTailOfLemmaA1.lean`) for every
mating-of-trees coupling: the curve `ψ⁻¹ ∘ ηL`, `ψ(w) = z + C w`, re-rooted at its hitting time of `z` and
reparametrized by Lebesgue measure, has the law of `ηL` (Gwynne–Miller–Sheffield, arXiv:1705.11161, lines
1182-1183: "Since the law of `η̂` is scale and translation invariant").

The equality of laws is the affine invariance of the law of `ηL` that follows from the coordinate change of
imaginary geometry in the definition of the coupling
(`MatedCRTHarmonic.IGLaw.IsMatingOfTreesCoupling.map_affineReroot_ηL`, Lattice-Probability; Miller–Sheffield,
Imaginary geometry IV, arXiv:1302.4738, and Duplantier–Miller–Sheffield, arXiv:1409.7055, Theorem 1.9). The maps
are measurable since a curve is determined by its rational values (`measurable_affineReroot`).
-/

open MeasureTheory Set
open scoped NNReal

namespace MatedCRT

open MatedCRTHarmonic.MatedCRT

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {X X₀ hIG₀ : Ω → Field} {B B' B₀ B₀' : ℝ≥0 → Ω → ℝ} {U : Ω → ℝ}
  {ηL η η₀ : Ω → C(ℝ, ℂ)} {bm : Ω → Path2}

/-- **Scale and translation invariance of the law of whole-plane space-filling SLE** (Gwynne–Miller–Sheffield,
arXiv:1705.11161, lines 1182-1183). -/
theorem spaceFillingSLESimilarityLaw
    (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm) (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    SpaceFillingSLESimilarityLaw D hγ :=
  fun _ hC z => ⟨((measurable_affineReroot z _).comp D.measurable_curves.1).aemeasurable,
    D.measurable_curves.1.aemeasurable,
    MatedCRTHarmonic.IGLaw.IsMatingOfTreesCoupling.map_affineReroot_ηL D z hC 0⟩

end MatedCRT
