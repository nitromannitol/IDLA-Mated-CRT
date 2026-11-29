import MatedCRT.FirstPass.Derived.ZeroConePolygonalConfigurationHolds
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawFinal

/-!
# The polygonal configuration of the zero cone for every mating-of-trees coupling

The polygonal cell configuration of the walk of the zero-cone cells, the construction in the proof of Lemma 3.5 of
Gwynne–Miller–Sheffield (arXiv:1705.11161), holds for every mating-of-trees coupling and every `γ ∈ (0, 2)`.
It follows from `zeroConePolygonalConfiguration_of_lemmaA4Law` and the law clause of Lemma A.4,
`zeroConeUniformRootLemmaA4Law_holds`.

## Main statements

* `zeroConePolygonalConfiguration_holds`: `ZeroConePolygonalConfiguration D hγ` for every coupling `D`.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace MatedCRT.ZeroConePolygonal

open MatedCRT.GMS310Transfer ReflectedGMS.GMS MatedCRTHarmonic MatedCRTHarmonic.MatedCRT MatedCRTHarmonic.GMS4b
open scoped NNReal

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {X X₀ hIG₀ : Ω → Field} {B B' B₀ B₀' : ℝ≥0 → Ω → ℝ} {U : Ω → ℝ}
  {ηL η η₀ : Ω → C(ℝ, ℂ)} {bm : Ω → Path2}

/-- **The polygonal configuration of the zero cone** of Gwynne–Miller–Sheffield (arXiv:1705.11161), Lemma 3.5, holds
for every mating-of-trees coupling and every `γ ∈ (0, 2)`. -/
theorem zeroConePolygonalConfiguration_holds
    (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm) (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    ZeroConePolygonalConfiguration D hγ :=
  zeroConePolygonalConfiguration_of_lemmaA4Law D hγ (zeroConeUniformRootLemmaA4Law_holds γ hγ)

end MatedCRT.ZeroConePolygonal
