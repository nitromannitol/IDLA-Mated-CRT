import MatedCRT.FirstPass.Derived.ZeroConePolygonalAssembly
import MatedCRT.FirstPass.Derived.ZeroConePolygonalSquareRerooting
import MatedCRT.FirstPass.Derived.ZeroConePolygonalErgodicCode
import MatedCRT.FirstPass.Derived.ZeroConePolygonalRecordBorel
import MatedCRT.FirstPass.Derived.ZeroConePolygonalSimilarity
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4Holds
import MatedCRT.FirstPass.Derived.SpaceFillingSLESimilarityLawProof

/-!
# The zero-cone polygonal configuration from the law clause of Lemma A.4 and the phase periods

`zeroConePolygonalConfiguration_of_inputs` proves `ZeroConePolygonalConfiguration D hγ` (the polygonal cell
configuration carrying the zero-cone walk, whose law satisfies the hypotheses of Theorem 1.16 of
Gwynne–Miller–Sheffield, arXiv:1807.07515v3, and is invariant under the quarter turn) from two statements:

* the law clause of Lemma A.4 of Gwynne–Miller–Sheffield, arXiv:1705.11161v5 (p. 38),
  `ZeroConeUniformRootLemmaA4Law`, which gives Lemma A.4 at uniform roots (`zeroConeUniformRootLemmaA4_of_law`) and
  Lemma A.1 for the circle-average zero cone (`zeroConeCircleAverageLemmaA1_of_lemmaA4Law`);
* the phase periods of the polygonal observables, `ZeroConePolygonalPhasePeriods`.

Every other clause is a theorem: the Borel record classes (`measurableSet_record_eq`), the similarity covariance of
the configuration of a curve (`isSimilar_polygonalConfig_curveCode`), the similarity law of the space-filling SLE
(`spaceFillingSLESimilarityLaw`), ergodicity modulo scaling (`ergodicModuloScaling_polygonalConfig_of_measurable`)
and the exact rerooting at uniform points of capped squares (`exactSquareRerooting_polygonal`), assembled by
`zeroConePolygonalConfiguration_of_clauses`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped NNReal

noncomputable section

namespace MatedCRT.ZeroConePolygonal

open MatedCRT.GMS310Transfer MatedCRTHarmonic MatedCRTHarmonic.MatedCRT MatedCRTHarmonic.GMS4b ReflectedGMS.GMS

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {X X₀ hIG₀ : Ω → Field} {B B' B₀ B₀' : ℝ≥0 → Ω → ℝ} {U : Ω → ℝ}
  {ηL η η₀ : Ω → C(ℝ, ℂ)} {bm : Ω → Path2}

/-- **The zero-cone polygonal configuration from the law clause of Lemma A.4 and the phase periods.** For the
mating-of-trees coupling `D` and `γ ∈ (0, 2)`, the law clause of Lemma A.4 of Gwynne–Miller–Sheffield,
arXiv:1705.11161v5 (p. 38), and the phase periods of the polygonal observables give the polygonal cell configuration
`ZeroConePolygonalConfiguration D hγ`. -/
theorem zeroConePolygonalConfiguration_of_inputs
    (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm) (hγ : γ ∈ Ioo (0 : ℝ) 2)
    (hLaw : ZeroConeUniformRootLemmaA4Law γ hγ) (hP2 : ∀ H₀ : GMSSpace, ZeroConePolygonalPhasePeriods D hγ H₀) :
    ZeroConePolygonalConfiguration D hγ :=
  zeroConePolygonalConfiguration_of_clauses D hγ (zeroConeCircleAverageLemmaA1_of_lemmaA4Law γ hγ hLaw)
    (zeroConeUniformRootLemmaA4_of_law γ hγ hLaw) (spaceFillingSLESimilarityLaw D hγ) hP2
    measurableSet_record_eq
    (fun H₀ _ hq k _ hC z => isSimilar_polygonalConfig_curveCode H₀ hq k hC z)
    (fun H₀ hK _ hA1 hS hA4 hper _ hG =>
      ergodicModuloScaling_polygonalConfig_of_measurable D hγ H₀ hK hA1 hS hA4 hper hG)
    (fun H₀ hK hA4 hS _ hG => exactSquareRerooting_polygonal D hγ H₀ hA4 hS hK hG)

end MatedCRT.ZeroConePolygonal
