import MatedCRT.External.DMSIntrinsicPastFutureIndependenceLaw
import MatedCRT.FirstPass.Derived.FieldCurveJointLawOfCoupling
import LatticeProb.Bonanno.MatedCRTHarmonic.GMSCase.Defs

/-!
# The law clause of the past and future independence from one coupling

`DMSIntrinsicPastFutureIndependenceLaw ν` is the statement of Duplantier–Miller–Sheffield, Theorem 1.9, for every
mating-of-trees coupling whose Lebesgue-area curve has the rational-time code law `ν (16 / γ²)` and for every pair of
measurable versions of the cone field and of the area-parametrized curve. The joint law of such a pair depends only on
`γ` and on the code law (`identDistrib_distribution_curveVersion_of_coupling`), and both clauses of the statement are
properties of that joint law. Hence the statement for one coupling of the family, with one pair of versions, gives the
statement for all of them.

## Main statements

* `MatedCRT.measurable_lqgAreaTimeRecentre`: the area-time recentring is a measurable map of pairs
  (field, curve).
* `MatedCRT.dmsIntrinsicPastFutureIndependenceLaw_of_coupling`: `DMSIntrinsicPastFutureIndependenceLaw ν` from, for
  every `0 < γ < 2`, one coupling with code law `ν (16 / γ²)` and one pair of versions satisfying the two clauses.
-/

set_option autoImplicit false

namespace MatedCRT

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-- The shift by `t` units of LQG area time and recentring of (1.9) is a measurable map of pairs (field, curve). -/
theorem measurable_lqgAreaTimeRecentre (t : ℝ) : Measurable (lqgAreaTimeRecentre t) := by
  have hev : ∀ s : ℝ, Measurable fun p : LQGMetric.DistC × C(ℝ, ℂ) => p.2 s := fun s =>
    (continuous_eval_const s).measurable.comp measurable_snd
  unfold lqgAreaTimeRecentre
  refine Measurable.prodMk ?_ ?_
  · exact (MatedCRTHarmonic.GMSCase.measurable_affineComp_center 1).comp (measurable_fst.prodMk (hev t))
  · exact ContinuousMap.measurable_iff_eval.2 fun u => (hev (u + t)).sub (hev t)

/-- **The law clause of the past and future independence from one coupling per `γ`.** If for every `0 < γ < 2` there is
a mating-of-trees coupling whose Lebesgue-area curve has the code law `ν (16 / γ²)`, with one pair `(H, η')` of
measurable versions of the cone field and of the area-parametrized curve for which the stationarity (1.9) and the
independence of the past and future intrinsic curve-decorated wedges hold, then
`DMSIntrinsicPastFutureIndependenceLaw ν` holds. -/
theorem dmsIntrinsicPastFutureIndependenceLaw_of_coupling {ν : ℝ → Measure SLEPathCode}
    (hD : ∀ γ : ℝ, 0 < γ → γ < 2 →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (X X₀ hIG₀ : Ω → MatedCRTHarmonic.MatedCRT.Field) (B B' B₀ B₀' : ℝ≥0 → Ω → ℝ) (U : Ω → ℝ)
        (ηL η η₀ : Ω → C(ℝ, ℂ)) (bm : Ω → MatedCRTHarmonic.MatedCRT.Path2),
        MatedCRTHarmonic.MatedCRT.IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm ∧
        P.map (fun ω => slePathCode (ηL ω)) = ν (16 / γ ^ 2) ∧
        ∃ (H : Ω → LQGMetric.DistC) (η' : Ω → C(ℝ, ℂ)), Measurable H ∧
          (∀ᵐ ω ∂P, ∀ φ : LQGMetric.TestC, MatedCRTHarmonic.MatedCRT.coneField (X ω)
            (MatedCRTHarmonic.MatedCRT.coneRadial γ γ (fun u => B u ω) (fun u => B' u ω)) φ = H ω φ) ∧
          Measurable η' ∧ (∀ᵐ ω ∂P, η' ω = η ω) ∧
          (∀ t : ℝ, ∀ A : Set (LQGMetric.DistC × C(ℝ, ℂ)), MeasurableSet[curveDecoratedSurfaceSigma γ univ] A →
            P ((fun ω => (H ω, η' ω)) ⁻¹' A) = P ((fun ω => lqgAreaTimeRecentre t (H ω, η' ω)) ⁻¹' A)) ∧
          Indep (MeasurableSpace.comap (fun ω => (H ω, η' ω)) (intrinsicCurveDecoratedSurfaceSigma γ (Iic 0)))
            (MeasurableSpace.comap (fun ω => (H ω, η' ω)) (intrinsicCurveDecoratedSurfaceSigma γ (Ici 0))) P) :
    DMSIntrinsicPastFutureIndependenceLaw ν := by
  intro γ hγ0 hγ2 Ω' inst' P' Y Y₀ kIG₀ C C' C₀ C₀' V ζL ζ ζ₀ bm' D' hlaw' H' hH' hHae' η'' hη''m hη''ae
  obtain ⟨Ω, _, P, X, X₀, hIG₀, B, B', B₀, B₀', U, ηL, η, η₀, bm, D, hν, H, η', hHm, hHae, hη'm, hη'ae, hstat,
    hindep⟩ := hD γ hγ0 hγ2
  have hlaw : P.map (fun ω => slePathCode (ηL ω)) = P'.map (fun ω => slePathCode (ζL ω)) :=
    hν.trans hlaw'.symm
  have hid := FirstPass.Derived.identDistrib_distribution_curveVersion_of_coupling hγ0 hγ2 D D' hlaw hHm hHae
    hH' hHae' hη'm hη'ae hη''m hη''ae
  refine ⟨fun t A hA => ?_, ?_⟩
  · calc P' ((fun ω => (H' ω, η'' ω)) ⁻¹' A) = P ((fun ω => (H ω, η' ω)) ⁻¹' A) :=
        (hid.measure_mem_eq hA.1).symm
      _ = P ((fun ω => lqgAreaTimeRecentre t (H ω, η' ω)) ⁻¹' A) := hstat t A hA
      _ = P' ((fun ω => lqgAreaTimeRecentre t (H' ω, η'' ω)) ⁻¹' A) :=
        (hid.comp (measurable_lqgAreaTimeRecentre t)).measure_mem_eq hA.1
  · rw [Indep_iff_IndepSets, IndepSets_iff]
    rw [Indep_iff_IndepSets, IndepSets_iff] at hindep
    intro s s' hs hs'
    have hs₁ : MeasurableSet[MeasurableSpace.comap (fun ω => (H' ω, η'' ω))
        (intrinsicCurveDecoratedSurfaceSigma γ (Iic 0))] s := hs
    have hs₂ : MeasurableSet[MeasurableSpace.comap (fun ω => (H' ω, η'' ω))
        (intrinsicCurveDecoratedSurfaceSigma γ (Ici 0))] s' := hs'
    obtain ⟨A, hA, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs₁
    obtain ⟨B₁, hB₁, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs₂
    have hAm : MeasurableSet A := hA.1
    have hBm : MeasurableSet B₁ := hB₁.1
    have hmA : (fun ω => (H ω, η' ω)) ⁻¹' A ∈
        {s | MeasurableSet[MeasurableSpace.comap (fun ω => (H ω, η' ω))
          (intrinsicCurveDecoratedSurfaceSigma γ (Iic 0))] s} :=
      MeasurableSpace.measurableSet_comap.2 ⟨A, hA, rfl⟩
    have hmB : (fun ω => (H ω, η' ω)) ⁻¹' B₁ ∈
        {s | MeasurableSet[MeasurableSpace.comap (fun ω => (H ω, η' ω))
          (intrinsicCurveDecoratedSurfaceSigma γ (Ici 0))] s} :=
      MeasurableSpace.measurableSet_comap.2 ⟨B₁, hB₁, rfl⟩
    calc P' ((fun ω => (H' ω, η'' ω)) ⁻¹' A ∩ (fun ω => (H' ω, η'' ω)) ⁻¹' B₁)
        = P' ((fun ω => (H' ω, η'' ω)) ⁻¹' (A ∩ B₁)) := by rw [preimage_inter]
      _ = P ((fun ω => (H ω, η' ω)) ⁻¹' (A ∩ B₁)) := (hid.measure_mem_eq (hAm.inter hBm)).symm
      _ = P ((fun ω => (H ω, η' ω)) ⁻¹' A ∩ (fun ω => (H ω, η' ω)) ⁻¹' B₁) := by rw [preimage_inter]
      _ = P ((fun ω => (H ω, η' ω)) ⁻¹' A) * P ((fun ω => (H ω, η' ω)) ⁻¹' B₁) := hindep _ _ hmA hmB
      _ = P' ((fun ω => (H' ω, η'' ω)) ⁻¹' A) * P' ((fun ω => (H' ω, η'' ω)) ⁻¹' B₁) := by
        rw [(hid.measure_mem_eq hAm), (hid.measure_mem_eq hBm)]

end MatedCRT
