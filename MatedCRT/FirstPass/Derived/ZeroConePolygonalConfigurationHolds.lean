import MatedCRT.FirstPass.Derived.ZeroConePolygonalConfigurationProof
import MatedCRT.FirstPass.Derived.ZeroConePolygonalPhasePeriodsHolds

/-!
# The polygonal configuration of the zero cone from the law clause of Lemma A.4

`ZeroConePolygonalConfiguration` (GMS21ZeroConeQuenchedPolygonal.lean), the input of the quenched zero-cone route to
Gwynne–Miller–Sheffield (arXiv:1705.11161), Proposition 3.1, follows from the law clause of Lemma A.4 alone
(`ZeroConeUniformRootLemmaA4Law`): `zeroConePolygonalConfiguration_of_inputs` reduces it to that clause and to the phase
periods of the polygonal observables, and `zeroConePolygonalPhasePeriods_of_lemmaA4Law` proves the phase periods from
the same clause.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace MatedCRT.ZeroConePolygonal

open MatedCRT.GMS310Transfer ReflectedGMS.GMS MatedCRTHarmonic MatedCRTHarmonic.MatedCRT MatedCRTHarmonic.GMS4b
open scoped NNReal

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {X X₀ hIG₀ : Ω → Field} {B B' B₀ B₀' : ℝ≥0 → Ω → ℝ} {U : Ω → ℝ}
  {ηL η η₀ : Ω → C(ℝ, ℂ)} {bm : Ω → Path2}

/-- **The polygonal configuration of the zero cone from the law clause of Lemma A.4** of Gwynne–Miller–Sheffield
(arXiv:1705.11161). -/
theorem zeroConePolygonalConfiguration_of_lemmaA4Law
    (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm) (hγ : γ ∈ Ioo (0 : ℝ) 2)
    (hLaw : ZeroConeUniformRootLemmaA4Law γ hγ) : ZeroConePolygonalConfiguration D hγ :=
  zeroConePolygonalConfiguration_of_inputs D hγ hLaw
    fun H₀ => zeroConePolygonalPhasePeriods_of_lemmaA4Law D hγ hLaw H₀

end MatedCRT.ZeroConePolygonal
