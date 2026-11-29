import MatedCRT.FirstPass.Derived.ZeroConePolygonalErgodic
import MatedCRT.FirstPass.Derived.ZeroConePolygonalEdgeCode
import MatedCRT.FirstPass.Derived.ZeroConePolygonalSimilarity
import MatedCRT.FirstPass.Derived.ZeroConePolygonalBorelValid
import MatedCRT.FirstPass.Derived.ZeroConePolygonalDataAe
import MatedCRT.FirstPass.Derived.ZeroConeAreaCoordinateChangeProof
import MatedCRT.FirstPass.Derived.PlanarBMConePoints.Holds
import MatedCRT.FirstPass.Derived.PeanosphereTriplePoints.PeanosphereTriplePointsHolds

/-!
# The zero-cone polygonal configuration as a covariant function of field, curve and phase

Gwynne–Miller–Sheffield (arXiv:1705.11161v5, proof of Proposition 3.1, p. 22) use that the
configuration is a measurable function of `(h, η̂, θ)` with the coordinate change identity (3.2). For the polygonal
configuration `Φ_G p = polygonalConfig H₀ (phaseShiftedData η₀ G 1 p)` this file proves the analogue
`ZeroConePolygonalConfigCovariance` (`zeroConePolygonalConfigCovariance`) in the way main proves
`ZeroConeConfigCovariance` (`zeroConeConfigCovariance`):

* the code of a curve is `curveConfig H₀ q`, the polygonal configuration of the curve with the frontier-side
  multiplicities read off the curve; it is covariant under positive similarities and integer time shifts on the
  valid curves `validCurves` (`isSimilar_polygonalConfig_curveCode`, the similarity covariance of the polygonal
  construction);
* almost surely `Φ_G = curveConfig H₀ (η₀(· + θ))` and `η₀(· + θ)` is valid, by the identification of the
  contour edge counts with the multiplicities (`ae_phaseShiftedData_eq_curveDatum`) and the validity of the shifted data
  (`ae_unitMeshValid_phaseShifted`);
* the quantum-time curve is a Borel function `qc` of the field and the Lebesgue-parametrized curve with the LQG
  coordinate change (`zeroConeQuantumCurveCovariance`), and `Cfg((h, e), θ) = curveConfig H₀ (qc(h, e)(· + θ))`.
-/

set_option autoImplicit false

noncomputable section

namespace MatedCRT.ZeroConePolygonal

open MeasureTheory ProbabilityTheory Set Filter Topology ReflectedGMS.GMS MatedCRTHarmonic
open MatedCRTHarmonic.MatedCRT MatedCRTHarmonic.GMS4b MatedCRT.GMS310Transfer
open scoped NNReal ENNReal

theorem phaseShiftedCurve_one_eq_curveTimeTranslate (θ : ℝ) (q : C(ℝ, ℂ)) :
    phaseShiftedCurve 1 θ q = curveTimeTranslate θ q := by
  ext t
  simp [phaseShiftedCurve]

/-- The valid curves: those whose datum with the multiplicities read off the curve is a valid unit-mesh datum. -/
def validCurves : Set C(ℝ, ℂ) := {q | UnitMeshValid (curveDatum q)}

theorem measurableSet_validCurves : MeasurableSet validCurves :=
  measurableSet_unitMeshValid.preimage measurable_curveDatum

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {X X₀ hIG₀ : Ω → Field} {B B' B₀ B₀' : ℝ≥0 → Ω → ℝ} {U : Ω → ℝ}
  {ηL η η₀ : Ω → C(ℝ, ℂ)} {bm : Ω → Path2}

/-- **Almost surely the polygonal configuration is the code of the shifted curve**, and the shifted curve is
valid. -/
theorem ae_polygonalConfig_eq_code (hcone : CorrelatedBMNoCommonLocalMin)
    (htriple : CorrelatedBMPeanosphereTriplePointsNoContinuum)
    (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm) (hγ : γ ∈ Ioo (0 : ℝ) 2)
    (H₀ : GMSSpace) {G : Ω → Path2} (hG : IsZeroConeBoundaryPair D hγ G) :
    ∀ᵐ p ∂P.prod zeroConePhase,
      polygonalConfig H₀ (phaseShiftedData η₀ G 1 p) =
          curveConfig H₀ (curveTimeTranslate p.2 (η₀ p.1)) ∧
        curveTimeTranslate p.2 (η₀ p.1) ∈ validCurves := by
  filter_upwards [ae_phaseShiftedData_eq_curveDatum hcone htriple D hγ hG,
    ae_unitMeshValid_phaseShifted D hγ hG] with p hp hv
  rw [phaseShiftedCurve_one_eq_curveTimeTranslate] at hp
  refine ⟨by rw [hp]; rfl, ?_⟩
  show UnitMeshValid (curveDatum (curveTimeTranslate p.2 (η₀ p.1)))
  rw [← hp]
  exact hv

/-- **The configuration covariance of the polygonal configuration** (arXiv:1705.11161v5, p. 22, (3.2)),
from the similarity covariance of the code `curveConfig H₀` on the valid curves
(`isSimilar_polygonalConfig_curveCode`),
the measurability of the polygonal configuration, the identification of the contour edge counts, and the Borel
quantum-time curve with its LQG coordinate change (the proof of `zeroConeConfigCovariance`). -/
theorem zeroConePolygonalConfigCovariance (hcone : CorrelatedBMNoCommonLocalMin)
    (htriple : CorrelatedBMPeanosphereTriplePointsNoContinuum)
    (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm) (hγ : γ ∈ Ioo (0 : ℝ) 2)
    (H₀ : GMSSpace) (hK : Measurable (polygonalConfig H₀))
    {G₀ : Ω → Path2} (hG₀ : IsZeroConeBoundaryPair D hγ G₀) :
    ZeroConePolygonalConfigCovariance D hγ H₀ := by
  have : IsProbabilityMeasure P := D.isProbabilityMeasure
  obtain ⟨qc, hqcm, hqca, hqcov⟩ := zeroConeQuantumCurveCovariance D hγ (zeroConeAreaCoordinateChange γ hγ)
  obtain ⟨H, hHm, hHind, hHeq⟩ := exists_zeroConeField_version_indepFun_igCurve D hγ
  have hηm : Measurable ηL := D.measurable_curves.1
  have hKm : Measurable (curveConfig H₀) := measurable_curveConfig hK
  have hsupp : ∀ᵐ ω ∂P, ∀ᵐ θ ∂zeroConePhase, curveTimeTranslate θ (η₀ ω) ∈ validCurves := by
    have h := ae_polygonalConfig_eq_code hcone htriple D hγ H₀ hG₀
    filter_upwards [Measure.ae_ae_of_ae_prod h] with ω hω
    filter_upwards [hω] with θ hθ
    exact hθ.2
  have hA := measurableSet_ae_curveTimeTranslate_mem hqcm measurableSet_validCurves
  have hxy : ∀ᵐ ω ∂P, (zeroConeFieldOf γ X₀ B₀ B₀' ω, ηL ω) ∈
      {x : Field × C(ℝ, ℂ) | ∀ᵐ θ ∂zeroConePhase, curveTimeTranslate θ (qc x) ∈ validCurves} := by
    filter_upwards [hsupp, hqca] with ω h1 h2
    show ∀ᵐ θ ∂zeroConePhase, curveTimeTranslate θ (qc (zeroConeFieldOf γ X₀ B₀ B₀' ω, ηL ω)) ∈ validCurves
    rw [h2]
    exact h1
  have hsupp' := ae_ae_mem_of_indepFun_version hHm hηm hHind hHeq hA hxy
  refine ⟨fun x => curveConfig H₀ (curveTimeTranslate x.2 (qc x.1)),
    hKm.comp (measurable_curveTimeTranslate.comp ((hqcm.comp measurable_fst).prodMk measurable_snd)),
    ?_, ?_⟩
  · intro G hG
    have h2 : ∀ᵐ p ∂P.prod zeroConePhase, qc (zeroConeFieldOf γ X₀ B₀ B₀' p.1, ηL p.1) = η₀ p.1 :=
      Measure.quasiMeasurePreserving_fst.ae hqca
    filter_upwards [ae_polygonalConfig_eq_code hcone htriple D hγ H₀ hG, h2] with p hp1 hp2
    show polygonalConfig H₀ (phaseShiftedData η₀ G 1 p) =
      curveConfig H₀ (curveTimeTranslate p.2 (qc (zeroConeFieldOf γ X₀ B₀ B₀' p.1, ηL p.1)))
    rw [hp2]
    exact hp1.1
  · filter_upwards [hqcov, hsupp'] with h hh1 hh2
    filter_upwards [hh1, hh2] with e he1 he2
    intro C hC z
    obtain ⟨τ, hτ⟩ := he1 C hC z
    have he2' : ∀ᵐ θ ∂zeroConePhase, curveTimeTranslate θ (qc (h, e)) ∈ validCurves := he2
    refine ⟨-τ, ?_⟩
    filter_upwards [he2'] with θ hθ
    have hk : toIcoMod (zero_lt_one' ℝ) 0 (θ + -τ) =
        θ + -τ - (toIcoDiv (zero_lt_one' ℝ) 0 (θ + -τ) : ℝ) := by
      rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, mul_one]
    have key : curveTimeTranslate (toIcoMod (zero_lt_one' ℝ) 0 (θ + -τ))
        (qc (lqgSimilarityField γ C z h, affineReroot z C 0 e)) =
        curveSimilarityPullback C z (curveTimeTranslate
          ((-toIcoDiv (zero_lt_one' ℝ) 0 (θ + -τ) : ℤ) : ℝ) (curveTimeTranslate θ (qc (h, e)))) := by
      rw [hτ]
      ext t
      simp only [curveTimeTranslate_apply, curveSimilarityPullback_apply]
      have harg : t + toIcoMod (zero_lt_one' ℝ) 0 (θ + -τ) + τ =
          t + ((-toIcoDiv (zero_lt_one' ℝ) 0 (θ + -τ) : ℤ) : ℝ) + θ := by
        rw [hk]
        push_cast
        ring
      rw [harg]
    show IsSimilar C⁻¹ (Complex.orthonormalBasisOneI.repr z) (inv_pos.2 hC)
      (curveConfig H₀ (curveTimeTranslate θ (qc (h, e))))
      (curveConfig H₀ (curveTimeTranslate (toIcoMod (zero_lt_one' ℝ) 0 (θ + -τ))
        (qc (lqgSimilarityField γ C z h, affineReroot z C 0 e))))
    rw [key]
    exact isSimilar_polygonalConfig_curveCode H₀ hθ _ hC z

/-- **Ergodicity modulo scaling of the zero-cone polygonal configuration** (hypothesis 2 of
Gwynne–Miller–Sheffield, arXiv:1705.11161v5, Theorem 1.7, for the law of `Φ_G`), from the measurability of the
polygonal configuration, Lemma A.1 for the zero cone, the
similarity law of the space-filling SLE, Lemma A.4 at uniform roots and the phase periods (the inputs of the
identification of the contour edge counts are proved: `correlatedBMNoCommonLocalMin_holds`,
`correlatedBMPeanosphereTriplePointsNoContinuum_holds`). -/
theorem ergodicModuloScaling_polygonalConfig_of_measurable
    (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm) (hγ : γ ∈ Ioo (0 : ℝ) 2)
    (H₀ : GMSSpace) (hK : Measurable (polygonalConfig H₀))
    (hA1 : ZeroConeCircleAverageLemmaA1 γ hγ) (hlaw : SpaceFillingSLESimilarityLaw D hγ)
    (hA4 : ZeroConeUniformRootLemmaA4 γ hγ) (hper : ZeroConePolygonalPhasePeriods D hγ H₀)
    {G : Ω → Path2} (hG : IsZeroConeBoundaryPair D hγ G) :
    ErgodicModuloScaling ((P.prod zeroConePhase).map
      fun p => polygonalConfig H₀ (phaseShiftedData η₀ G 1 p)) :=
  ergodicModuloScaling_polygonalConfig D hγ H₀ hA1 hlaw hA4
    (zeroConePolygonalConfigCovariance correlatedBMNoCommonLocalMin_holds
      PeanosphereTriplePoints.correlatedBMPeanosphereTriplePointsNoContinuum_holds D hγ H₀ hK hG) hper hG
    (hK.comp (measurable_phaseShiftedData D.measurable_curves.2.2.1 hG.1 one_pos)).aemeasurable

end MatedCRT.ZeroConePolygonal
