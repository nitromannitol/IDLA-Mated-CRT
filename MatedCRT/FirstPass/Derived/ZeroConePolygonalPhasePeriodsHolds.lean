import MatedCRT.FirstPass.Derived.ZeroConePolygonalPhaseEquality
import MatedCRT.FirstPass.Derived.ZeroConePolygonalPhaseProof
import MatedCRT.FirstPass.Derived.ZeroConePolygonalApprox
import MatedCRT.FirstPass.Derived.ZeroConePolygonalRecordBorel
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4Holds
import MatedCRT.FirstPass.Derived.SpaceFillingSLESimilarityLawProof
import MatedCRT.FirstPass.Derived.PlanarBMConePoints.Holds
import MatedCRT.FirstPass.Derived.PeanosphereTriplePoints.PeanosphereTriplePointsHolds

/-!
# The phase periods of the polygonal observables

For the mating-of-trees coupling `D`, the law clause of Lemma A.4 of Gwynne-Miller-Sheffield (arXiv:1705.11161v5)
gives `ZeroConePolygonalPhasePeriods D hγ H₀`: the exact rerooting identity at the uniform roots of capped squares
(`zeroConePairSquareIdentity`) gives the two-clock equality
(`zeroConeTiltPhaseEquality_of_pairSquareIdentity'`), whose consequence for the phase is
`zeroConePolygonalPhasePeriods_of_tiltPhaseEquality`; the polygonal configuration of the contour data is the
configuration of the shifted curve because the triple points of the Peanosphere curves contain no continuum
(`ae_polygonalConfig_eq_curveConfig`, with `correlatedBMPeanosphereTriplePointsNoContinuum_holds`).
-/

set_option autoImplicit false

open MeasureTheory Set

noncomputable section

namespace MatedCRT.ZeroConePolygonal

open ReflectedGMS.GMS MatedCRTHarmonic MatedCRTHarmonic.MatedCRT MatedCRTHarmonic.GMS4b
open scoped NNReal

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {X X₀ hIG₀ : Ω → Field} {B B' B₀ B₀' : ℝ≥0 → Ω → ℝ} {U : Ω → ℝ}
  {ηL η η₀ : Ω → C(ℝ, ℂ)} {bm : Ω → Path2}

/-- **The phase periods of the polygonal observables from the law clause of Lemma A.4.** For the mating-of-trees
coupling `D`, every bounded measurable similarity-invariant observable of the polygonal configuration of the zero-cone
curve is, almost surely, periodic in the phase with arbitrarily small periods
(Gwynne-Miller-Sheffield, arXiv:1705.11161v5, proof of Proposition 3.1, p. 23). -/
theorem zeroConePolygonalPhasePeriods_of_lemmaA4Law
    (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm) (hγ : γ ∈ Ioo (0 : ℝ) 2)
    (hLaw : ZeroConeUniformRootLemmaA4Law γ hγ) (H₀ : GMSSpace) : ZeroConePolygonalPhasePeriods D hγ H₀ := by
  have hK : Measurable (polygonalConfig H₀) :=
    measurable_polygonalConfig_of_measurableSet_record H₀ measurableSet_record_eq
  have h1 : ZeroConePairSquareIdentity D hγ :=
    zeroConePairSquareIdentity D hγ (zeroConeUniformRootLemmaA4_of_law γ hγ hLaw) (spaceFillingSLESimilarityLaw D hγ)
  refine zeroConePolygonalPhasePeriods_of_tiltPhaseEquality D hγ H₀ (fun G hG => ?_)
    (zeroConeTiltPhaseEquality_of_pairSquareIdentity' D hγ H₀ hK h1)
  filter_upwards [ae_polygonalConfig_eq_curveConfig correlatedBMNoCommonLocalMin_holds
    PeanosphereTriplePoints.correlatedBMPeanosphereTriplePointsNoContinuum_holds D hγ H₀ hG] with p hp
  rw [hp]
  have : phaseShiftedCurve 1 p.2 (η₀ p.1) = curveTimeTranslate p.2 (η₀ p.1) := by
    ext t
    simp [phaseShiftedCurve]
  rw [this]
  rfl

end MatedCRT.ZeroConePolygonal
