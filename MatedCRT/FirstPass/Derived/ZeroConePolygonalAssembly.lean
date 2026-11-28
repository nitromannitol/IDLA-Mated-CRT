import MatedCRT.FirstPass.Derived.ZeroConePolygonalLaws
import MatedCRT.FirstPass.Derived.ZeroConePolygonalApprox
import MatedCRT.FirstPass.Derived.ZeroConePolygonalMassTransport
import MatedCRT.FirstPass.Derived.ZeroConePolygonalEdgeCode
import MatedCRT.FirstPass.Derived.ZeroConePolygonalRotation
import MatedCRT.FirstPass.Derived.ZeroConePolygonalQuarterTurnLaw
import MatedCRT.FirstPass.Derived.ZeroConeConfigCovarianceProof
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA1PosProof
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4Proof
import MatedCRT.FirstPass.Derived.ZeroConeTailOfLemmaA1

/-!
# The zero-cone polygonal configuration from its clauses

For the mating-of-trees coupling `D`, `γ ∈ (0, 2)` and a measurable version `G` of the boundary-length pair of the
zero-cone curve, the map `Φ_G p = polygonalConfig H₀ (phaseShiftedData η₀ G 1 p)` sends the sample and the phase to
the polygonal configuration of the unit-mesh datum of the curve `t ↦ η₀(t + θ)` and the contour edge counts of
`t ↦ G(t + θ)`. The polygonal configuration is our construction and is not in the printed proof; it replaces the
cells of the zero-cone curve used in the proof of Lemma 3.5 of Gwynne–Miller–Sheffield, arXiv:1705.11161v5. Its law
satisfies the hypotheses of the invariance principle for random cell configurations (Gwynne–Miller–Sheffield,
arXiv:1807.07515v3, Theorem 1.16: mass transport, hypothesis 1 ergodicity modulo scaling, hypothesis 2 the finite
expectation (1.5), hypothesis 3 connectedness along lines), as verified for the cells of the zero-cone curve in the
proof of Proposition 3.1 of arXiv:1705.11161v5 (pp. 22-24):

* almost everywhere measurability: the classes of the records of the polygonal patches are Borel sets of data;
* mass transport: exact rerooting at uniform points of capped squares (Lemma A.4, p. 38) and
  `massTransport_of_exactSquareRerooting`;
* ergodicity modulo scaling: Lemma A.1, the similarity law of the space-filling SLE, Lemma A.4 and the phase
  periods (pp. 22-23);
* finite expectation, connectedness along lines and the carrying of the walk (`ZeroConePolygonalLaws`);
* quarter-turn invariance: the rotation law of the zero-cone curve (arXiv:1705.11161v5, proof of Proposition 3.1,
  p. 24).

`zeroConePolygonalConfiguration_of_clauses` assembles `ZeroConePolygonalConfiguration D hγ` from these clauses;
the clauses whose proofs are not yet available here enter as hypotheses, each named after the theorem that states
it.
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

/-- The GMS space is nonempty: almost every datum of the shifted zero-cone data is valid, and the polygonal
configuration of a valid datum is a point of the GMS space. -/
theorem nonempty_gmsSpace_of_boundaryPair (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm)
    (hγ : γ ∈ Ioo (0 : ℝ) 2) {G : Ω → Path2} (hG : IsZeroConeBoundaryPair D hγ G) : Nonempty GMSSpace := by
  have := D.isProbabilityMeasure
  have hne : (ae (P.prod zeroConePhase)).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
  obtain ⟨p, hp⟩ := (ae_unitMeshValid_phaseShifted D hγ hG).exists
  exact ⟨(polygonalInputOf (phaseShiftedData η₀ G 1 p)).toGMS (isValid_polygonalInputOf hp)⟩

/-- **The zero-cone polygonal configuration from its clauses.** The map
`Φ_G p = polygonalConfig H₀ (phaseShiftedData η₀ G 1 p)`, for a point `H₀` of the GMS space, satisfies
`ZeroConePolygonalConfiguration D hγ`, given Lemma A.1 for the zero cone (`hA1`), Lemma A.4 at uniform roots
(`hA4`), the similarity law of the space-filling SLE (`hS`), the phase periods of the polygonal observables
(`hP2`), and the clause statements:

* `measurableSet_record_eq`: the classes of the records of the polygonal patches are Borel sets of data;
* `isSimilar_polygonalConfig_curveCode`: the polygonal configuration of a valid curve is covariant under
  `q ↦ C⁻¹ (q(· + k) − z)`;
* `ergodicModuloScaling_polygonalConfig_of_similarity`: ergodicity modulo scaling of the law of `Φ_G`;
* `exactSquareRerooting_polygonal`: exact rerooting of the law of `Φ_G` at uniform points of capped squares.

Finite expectation, connectedness along lines and the carrying of the walk are `finiteExpectation_polygonalConfig`,
`connectedAlongLines_polygonalConfig` and `ae_carriesUnitMeshWalk_polygonalConfig`; the quarter-turn invariance is
`map_quarterTurn_zeroConePolygonalLaw` with the rotation law of the zero-cone curve (`zeroConeCurveRotationLaw`);
mass transport follows from the exact rerooting by `massTransport_of_exactSquareRerooting`. -/
theorem zeroConePolygonalConfiguration_of_clauses
    (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm) (hγ : γ ∈ Ioo (0 : ℝ) 2)
    (hA1 : ZeroConeCircleAverageLemmaA1 γ hγ) (hA4 : ZeroConeUniformRootLemmaA4 γ hγ)
    (hS : SpaceFillingSLESimilarityLaw D hγ) (hP2 : ∀ H₀ : GMSSpace, ZeroConePolygonalPhasePeriods D hγ H₀)
    (measurableSet_record_eq : ∀ (n : ℕ) (c : Option (Fin n → PatchRecord)),
      MeasurableSet {w : C(ℝ, ℂ) × (ℤ → ℤ → ℕ) | record n w = c})
    (isSimilar_polygonalConfig_curveCode : ∀ (H₀ : GMSSpace) {q : C(ℝ, ℂ)},
      UnitMeshValid (q, fun j k => cellSideMult 1 ⇑q j k) → ∀ (k : ℤ) {C : ℝ} (hC : 0 < C) (z : ℂ),
        IsSimilar C⁻¹ (Complex.orthonormalBasisOneI.repr z) (inv_pos.2 hC) (curveConfig H₀ q)
          (curveConfig H₀ (curveSimilarityPullback C z (curveTimeTranslate k q))))
    (ergodicModuloScaling_polygonalConfig_of_similarity : ∀ H₀ : GMSSpace, Measurable (polygonalConfig H₀) →
      (∀ q : C(ℝ, ℂ), UnitMeshValid (curveDatum q) → ∀ j : ℤ, ∀ C : ℝ, ∀ hC : 0 < C, ∀ z : ℂ,
        IsSimilar C⁻¹ (Complex.orthonormalBasisOneI.repr z) (inv_pos.2 hC) (curveConfig H₀ q)
          (curveConfig H₀ (curveSimilarityPullback C z (curveTimeTranslate j q)))) →
      ZeroConeCircleAverageLemmaA1 γ hγ → SpaceFillingSLESimilarityLaw D hγ → ZeroConeUniformRootLemmaA4 γ hγ →
      ZeroConePolygonalPhasePeriods D hγ H₀ → ∀ {G : Ω → Path2}, IsZeroConeBoundaryPair D hγ G →
      ErgodicModuloScaling ((P.prod zeroConePhase).map
        fun p => polygonalConfig H₀ (phaseShiftedData η₀ G 1 p)))
    (exactSquareRerooting_polygonal : ∀ H₀ : GMSSpace, Measurable (polygonalConfig H₀) →
      ZeroConeUniformRootLemmaA4 γ hγ → SpaceFillingSLESimilarityLaw D hγ → ∀ {G : Ω → Path2},
      IsZeroConeBoundaryPair D hγ G →
      ExactSquareRerooting ((P.prod zeroConePhase).map
        fun p => polygonalConfig H₀ (phaseShiftedData η₀ G 1 p))) :
    ZeroConePolygonalConfiguration D hγ := by
  intro G hG
  obtain ⟨H₀⟩ := nonempty_gmsSpace_of_boundaryPair D hγ hG
  have hK : Measurable (polygonalConfig H₀) :=
    measurable_polygonalConfig_of_measurableSet_record H₀ measurableSet_record_eq
  have hΦ : AEMeasurable (fun p => polygonalConfig H₀ (phaseShiftedData η₀ G 1 p)) (P.prod zeroConePhase) :=
    (hK.comp (measurable_phaseShiftedData D.measurable_curves.2.2.1 hG.1 one_pos)).aemeasurable
  have hsim : ∀ q : C(ℝ, ℂ), UnitMeshValid (curveDatum q) → ∀ j : ℤ, ∀ C : ℝ, ∀ hC : 0 < C, ∀ z : ℂ,
      IsSimilar C⁻¹ (Complex.orthonormalBasisOneI.repr z) (inv_pos.2 hC) (curveConfig H₀ q)
        (curveConfig H₀ (curveSimilarityPullback C z (curveTimeTranslate j q))) :=
    fun _ hq j _ hC z => isSimilar_polygonalConfig_curveCode H₀ hq j hC z
  exact ⟨fun p => polygonalConfig H₀ (phaseShiftedData η₀ G 1 p), hΦ,
    massTransport_of_exactSquareRerooting (exactSquareRerooting_polygonal H₀ hK hA4 hS hG),
    ergodicModuloScaling_polygonalConfig_of_similarity H₀ hK hsim hA1 hS hA4 (hP2 H₀) hG,
    finiteExpectation_polygonalConfig D hγ hG H₀ hΦ,
    connectedAlongLines_polygonalConfig D hγ hG H₀ hΦ,
    map_quarterTurn_zeroConePolygonalLaw D hγ H₀ hK (zeroConeCurveRotationLaw D hγ) hG,
    ae_carriesUnitMeshWalk_polygonalConfig D hγ hG H₀⟩

end MatedCRT.ZeroConePolygonal
