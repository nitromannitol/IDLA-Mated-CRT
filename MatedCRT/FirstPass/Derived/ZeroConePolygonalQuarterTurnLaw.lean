import MatedCRT.FirstPass.Derived.ZeroConePolygonalEdgeCode
import MatedCRT.FirstPass.Derived.ZeroConePolygonalQuarterTurn
import MatedCRT.FirstPass.Derived.ZeroConePolygonalDataAe
import MatedCRT.FirstPass.Derived.GMS21ZeroConeAnnulusRepairProofs
import MatedCRT.FirstPass.Derived.PlanarBMConePoints.Holds
import MatedCRT.FirstPass.Derived.PeanosphereTriplePoints.PeanosphereTriplePointsHolds

/-!
# The quarter-turn invariance of the law of the polygonal configuration

The law of the polygonal cell configuration of the shifted zero-cone data is invariant under the quarter turn of the
plane (the written answer `notes/fp-gaps/CODEX-MQ-sbl-32.md`, lines 31 and 46: "All choices ... commute with
translations, rotations, positive dilations and integer reindexing"; "The polygonal law is invariant under a quarter
turn"). The argument uses only the law of the zero-cone curve, not the joint law of the curve and the boundary-length
pair:

* almost surely the configuration of the data is the configuration `curveConfig H₀` of the shifted curve, whose edge
  counts are read off the curve (`ae_polygonalConfig_eq_curveConfig`);
* rotating the curve rotates its configuration (`polygonalConfig_curveCode_quarterTurn`), and the validity of the data
  is invariant under the rotation (`unitMeshValid_mapDatum_iff`), so the default configuration plays no role almost
  surely;
* the shift of the time axis commutes with the rotation, and the law of the rotated curve is the law of the curve
  (`hrot`), so the rotated configuration has the law of the configuration.

## Main declarations

* `map_quarterTurn_zeroConePolygonalLaw`: the law of `p ↦ polygonalConfig H₀ (phaseShiftedData η₀ G 1 p)` under
  `P ⊗ Unif[0, 1]` is invariant under `isometryGMS quarterTurn`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MatedCRT.ZeroConePolygonal

open MatedCRTHarmonic MatedCRTHarmonic.MatedCRT MatedCRT.GMS310Transfer ReflectedGMS ReflectedGMS.GMS

/-- The shift of the time axis commutes with the quarter turn of a curve. -/
theorem phaseShiftedCurve_quarterTurnCurve (θ : ℝ) (q : C(ℝ, ℂ)) :
    phaseShiftedCurve 1 θ (quarterTurnCurve q) = quarterTurnCurve (phaseShiftedCurve 1 θ q) := by
  ext t
  rfl

/-- The datum of the rotated curve is the rotation of the datum of the curve. -/
theorem curveDatum_quarterTurnCurve (q : C(ℝ, ℂ)) :
    curveDatum (quarterTurnCurve q) = mapDatum quarterTurn (curveDatum q) := by
  rw [mapDatum_quarterTurn]
  refine Prod.ext rfl ?_
  funext j k
  exact cellSideMult_quarterTurnCurve q 1 j k

/-- The datum of a curve is valid exactly when the datum of the rotated curve is. -/
theorem unitMeshValid_curveDatum_quarterTurnCurve_iff (q : C(ℝ, ℂ)) :
    UnitMeshValid (curveDatum (quarterTurnCurve q)) ↔ UnitMeshValid (curveDatum q) := by
  rw [curveDatum_quarterTurnCurve]
  exact unitMeshValid_mapDatum_iff

/-- **The configuration of a valid rotated curve is the rotation of the configuration**, for the same default
configuration (the default only matters off the valid data). -/
theorem curveConfig_quarterTurnCurve_of_valid (H₀ : GMSSpace) {q : C(ℝ, ℂ)} (hq : UnitMeshValid (curveDatum q)) :
    curveConfig H₀ (quarterTurnCurve q) = isometryGMS quarterTurn (curveConfig H₀ q) := by
  have hq' : UnitMeshValid (curveDatum (quarterTurnCurve q)) :=
    (unitMeshValid_curveDatum_quarterTurnCurve_iff q).2 hq
  have h := polygonalConfig_curveCode_quarterTurn H₀ q
  have e1 : curveConfig H₀ (quarterTurnCurve q) =
      polygonalConfig (isometryGMS quarterTurn H₀)
        (quarterTurnCurve q, fun j k => cellSideMult 1 ⇑(quarterTurnCurve q) j k) := by
    rw [curveConfig_eq_polygonalConfig_curveDatum]
    exact (polygonalConfig_of_valid hq').trans (polygonalConfig_of_valid hq').symm
  rw [e1, h]
  rfl

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {X X₀ hIG₀ : Ω → Field} {B B' B₀ B₀' : ℝ≥0 → Ω → ℝ} {U : Ω → ℝ}
  {ηL η η₀ : Ω → C(ℝ, ℂ)} {bm : Ω → Path2}

/-- **The quarter-turn invariance of the polygonal law** (the written answer `notes/fp-gaps/CODEX-MQ-sbl-32.md`,
lines 31 and 46). For every measurable version `G` of the boundary-length pair of the zero-cone curve, every default
configuration `H₀` with `polygonalConfig H₀` measurable, and a zero-cone curve whose law is invariant under the quarter
turn, the law of the polygonal configuration of the shifted data under `P ⊗ Unif[0, 1]` is invariant under the quarter
turn of the plane. -/
theorem map_quarterTurn_zeroConePolygonalLaw
    (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm) (hγ : γ ∈ Ioo (0 : ℝ) 2)
    (H₀ : GMSSpace) (hK : Measurable (polygonalConfig H₀))
    (hrot : P.map (fun ω => quarterTurnCurve (η₀ ω)) = P.map η₀)
    {G : Ω → Path2} (hG : IsZeroConeBoundaryPair D hγ G) :
    ((P.prod zeroConePhase).map (fun p => polygonalConfig H₀ (phaseShiftedData η₀ G 1 p))).map
        (isometryGMS quarterTurn) =
      (P.prod zeroConePhase).map (fun p => polygonalConfig H₀ (phaseShiftedData η₀ G 1 p)) := by
  have : IsProbabilityMeasure P := D.isProbabilityMeasure
  have hη₀ : Measurable η₀ := D.measurable_curves.2.2.1
  -- the configuration of a curve and a phase
  set F : C(ℝ, ℂ) × ℝ → GMSSpace := fun q => curveConfig H₀ (phaseShiftedCurve 1 q.2 q.1) with hF
  have hFm : Measurable F := (measurable_curveConfig hK).comp continuous_phaseShiftedCurve_one.measurable
  have hshift : Measurable fun p : Ω × ℝ => (η₀ p.1, p.2) := (hη₀.comp measurable_fst).prodMk measurable_snd
  have hrshift : Measurable fun p : Ω × ℝ => (quarterTurnCurve (η₀ p.1), p.2) :=
    ((continuous_quarterTurnCurve.measurable.comp hη₀).comp measurable_fst).prodMk measurable_snd
  -- step 1: almost surely the configuration of the data is the configuration of the shifted curve
  have hae := ae_polygonalConfig_eq_curveConfig correlatedBMNoCommonLocalMin_holds
    PeanosphereTriplePoints.correlatedBMPeanosphereTriplePointsNoContinuum_holds D hγ H₀ hG
  have hlaw : (P.prod zeroConePhase).map (fun p => polygonalConfig H₀ (phaseShiftedData η₀ G 1 p)) =
      (P.prod zeroConePhase).map (F ∘ fun p => (η₀ p.1, p.2)) :=
    Measure.map_congr hae
  -- step 2: almost surely the shifted curve has valid data, so rotation commutes with the configuration
  have hvalid : ∀ᵐ p ∂P.prod zeroConePhase,
      UnitMeshValid (curveDatum (phaseShiftedCurve 1 p.2 (η₀ p.1))) := by
    filter_upwards [ae_unitMeshValid_phaseShifted D hγ hG,
      ae_phaseShiftedData_eq_curveDatum correlatedBMNoCommonLocalMin_holds
        PeanosphereTriplePoints.correlatedBMPeanosphereTriplePointsNoContinuum_holds D hγ hG] with p hv he
    rwa [he] at hv
  have hrot_ae : (fun p : Ω × ℝ => isometryGMS quarterTurn (F (η₀ p.1, p.2))) =ᵐ[P.prod zeroConePhase]
      F ∘ fun p => (quarterTurnCurve (η₀ p.1), p.2) := by
    filter_upwards [hvalid] with p hp
    simp only [hF, Function.comp_apply, phaseShiftedCurve_quarterTurnCurve]
    exact (curveConfig_quarterTurnCurve_of_valid H₀ hp).symm
  -- step 3: the rotated curve with an independent phase has the law of the curve with the phase
  have hprod : (P.prod zeroConePhase).map (fun p : Ω × ℝ => (quarterTurnCurve (η₀ p.1), p.2)) =
      (P.prod zeroConePhase).map (fun p : Ω × ℝ => (η₀ p.1, p.2)) := by
    have h1 : (P.prod zeroConePhase).map (fun p : Ω × ℝ => (quarterTurnCurve (η₀ p.1), p.2)) =
        (P.map (fun ω => quarterTurnCurve (η₀ ω))).prod (zeroConePhase.map id) :=
      (Measure.map_prod_map P zeroConePhase (continuous_quarterTurnCurve.measurable.comp hη₀)
        measurable_id).symm
    have h2 : (P.prod zeroConePhase).map (fun p : Ω × ℝ => (η₀ p.1, p.2)) =
        (P.map η₀).prod (zeroConePhase.map id) :=
      (Measure.map_prod_map P zeroConePhase hη₀ measurable_id).symm
    rw [h1, h2, hrot]
  rw [hlaw, Measure.map_map (measurable_isometryGMS quarterTurn) (hFm.comp hshift)]
  have e : (isometryGMS quarterTurn ∘ F ∘ fun p : Ω × ℝ => (η₀ p.1, p.2)) =
      fun p : Ω × ℝ => isometryGMS quarterTurn (F (η₀ p.1, p.2)) := rfl
  rw [e, Measure.map_congr hrot_ae, ← Measure.map_map hFm hrshift, hprod, Measure.map_map hFm hshift]

end MatedCRT.ZeroConePolygonal
