import MatedCRT.FirstPass.Derived.ZeroConeInfiniteMassHolds
import MatedCRT.FirstPass.Derived.ZeroConeNoAtomAtOrigin
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA1Holds

/-!
# The existence clause (A.2) of Lemma A.4 for the `0`-quantum cone

The area measure of the `0`-quantum cone has infinite total mass (`zeroConeInfiniteMass_holds`) and no atom at the
origin (`zeroConeNoAtomAtOrigin_holds`), so the squares `Ŝ_m` of Gwynne–Miller–Sheffield (arXiv:1705.11161, (A.2))
exist almost surely for every level `m ∈ (0, ∞)` (`ae_exists_isCappedSquare_zeroCone`), and Lemma A.4
(`ZeroConeUniformRootLemmaA4`) reduces to its law clause (`zeroConeUniformRootLemmaA4_of_law`); with Lemma A.1 from
Lemma A.4 (`zeroConeCircleAverageLemmaA1_of_lemmaA4`), Lemma A.1 also follows from the law clause alone
(`zeroConeCircleAverageLemmaA1_of_lemmaA4Law`).
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set MatedCRTHarmonic MatedCRTHarmonic.MatedCRT
open scoped NNReal ENNReal

namespace MatedCRT

open ZeroConeRoot
open LatticeProb.DyadicOffset (dyadicSquares)
open LatticeProb.CappedSquare (IsCappedSquare)

/-- **The squares `Ŝ_m` of (A.2) exist for the `0`-quantum cone** (Gwynne–Miller–Sheffield, arXiv:1705.11161, (A.2)):
almost surely, for every `m ∈ (0, ∞)`, the largest square of the uniform dyadic system containing `0` of area at most
`m` exists. -/
theorem ae_exists_isCappedSquare_zeroCone (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) {Ω' : Type} [MeasurableSpace Ω']
    (P' : Measure Ω') (X₀' : Ω' → Field) (b b' : ℝ≥0 → Ω' → ℝ)
    (hP : IsProbabilityMeasure P') (hX : LQGMetric.IsWholePlaneGFF X₀' P') (hb : IsBrownianReal b P')
    (hb' : IsBrownianReal b' P')
    (hXbb : IndepFun X₀' (fun ω => ((fun t => b t ω), (fun t => b' t ω))) P')
    (hbb' : IndepFun (fun ω t => b t ω) (fun ω t => b' t ω) P')
    (M : Field → Measure ℂ) (hM : Measurable M)
    (hMv : ∀ᵐ h ∂P'.map (zeroConeFieldOf γ X₀' b b'), IsVagueLimitC (lqgAreaApprox γ h) (M h)) :
    ∀ᵐ p ∂(P'.map (zeroConeFieldOf γ X₀' b b')).prod uniformDyadicLaw, ∀ m : ℝ≥0∞, m ≠ 0 → m ≠ ∞ →
      ∃ S, IsCappedSquare (dyadicSquares p.2.1 p.2.2.1 p.2.2.2) (⇑(M p.1)) m 0 S :=
  ae_exists_isCappedSquare_zeroCone_of_infMass γ hγ (zeroConeInfiniteMass_holds γ hγ)
    (zeroConeNoAtomAtOrigin_holds γ hγ) P' X₀' b b' hP hX hb hb' hXbb hbb' M hM hMv

/-- **Lemma A.4 of Gwynne–Miller–Sheffield from its law clause.** -/
theorem zeroConeUniformRootLemmaA4_of_law (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2)
    (h : ZeroConeUniformRootLemmaA4Law γ hγ) : ZeroConeUniformRootLemmaA4 γ hγ :=
  zeroConeUniformRootLemmaA4_of_law_of_infMass γ hγ (zeroConeInfiniteMass_holds γ hγ)
    (zeroConeNoAtomAtOrigin_holds γ hγ) h

/-- **Lemma A.1 of Gwynne–Miller–Sheffield for the circle-average zero cone from the law clause of Lemma A.4.** -/
theorem zeroConeCircleAverageLemmaA1_of_lemmaA4Law (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2)
    (h : ZeroConeUniformRootLemmaA4Law γ hγ) : ZeroConeCircleAverageLemmaA1 γ hγ :=
  zeroConeCircleAverageLemmaA1_of_lemmaA4 γ hγ (zeroConeUniformRootLemmaA4_of_law γ hγ h)

end MatedCRT
