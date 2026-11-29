import MatedCRT.FirstPass.Derived.FieldCurveJointLaw
import MatedCRT.FirstPass.Derived.CouplingReferenceConeAllTests
import MatedCRT.FirstPass.Derived.ConeSpatialCircleFubini
import HarmonicBalls.FirstPass.LPBridge.M4
import LatticeProb.Bonanno.MatedCRTHarmonic.LQGCoord.Transform
import LatticeProb.Bonanno.MatedCRTHarmonic.MesoModel.FrozenIdentities
import LatticeProb.LQG.ConeAreaRandomMeasure

/-!
# The joint law of the cone field and the curve of a mating-of-trees coupling

Two mating-of-trees couplings (`IsMatingOfTreesCoupling`, `0 < γ < 2`) on arbitrary probability spaces whose
Lebesgue-parametrized curves have the same rational-time code law give the same joint law of the cone field `H` and
the area-parametrized curve `η'`. This is the statement of `identDistrib_distribution_curveVersion_of_valid` for
couplings without an environment: the area measure is `lqgArea γ H`, and its existence is the almost sure vague
convergence of the area approximations of the cone field of the coupling.

The proof imitates the case of valid environments.

* The reference cone of the coupling (`MatedCRT.Sec1.exists_reference_cone_observables_with_all_test_pairings`) is a
  `γ`-quantum cone with the pairings of the cone field, so the cone field has the same law for both couplings
  (`IsQuantumCone.distribution_law_eq`).
* The circle averages of the reference cone are the distributional circle versions of the cone field
  (`ae_distributionCircleVersion_eq_of_isQuantumCone`), and the area measure is a limit of the circle-average
  approximations (`ae_isLQGLimit_lqgArea_of_coupling`).
* The triple (cone field, circle averages, area measure) has the same law for both couplings, and is independent of
  the Lebesgue-parametrized curve.
* The area-parametrized curve is the Borel function `areaParam` of the area measure and the Lebesgue-parametrized
  curve.

## Main results

* `identDistrib_distribution_curveVersion_of_coupling`: the joint law of `(H, η')`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set HarmonicBalls
open scoped NNReal ENNReal

namespace MatedCRT.FirstPass.Derived

/-- The reference cone of a mating-of-trees coupling: a `γ`-quantum cone on the carrier of the coupling whose pairings
are almost surely those of any measurable version of the cone field. -/
theorem exists_isQuantumCone_of_coupling {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X X₀ hIG₀ : Ω → MatedCRTHarmonic.MatedCRT.Field} {B B' B₀ B₀' : ℝ≥0 → Ω → ℝ} {U : Ω → ℝ}
    {ηL η η₀ : Ω → C(ℝ, ℂ)} {bm : Ω → MatedCRTHarmonic.MatedCRT.Path2}
    (h : MatedCRTHarmonic.MatedCRT.IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm)
    {H : Ω → LQGMetric.DistC}
    (hHae : ∀ᵐ ω ∂P, ∀ φ : LQGMetric.TestC, MatedCRTHarmonic.MatedCRT.coneField (X ω)
      (MatedCRTHarmonic.MatedCRT.coneRadial γ γ (fun u => B u ω) (fun u => B' u ω)) φ = H ω φ) :
    ∃ (hC : Ω → (ℂ → ℝ) → ℝ) (a : Ω → ℝ → ℂ → ℝ), IsQuantumCone γ P hC a ∧
      ∀ᵐ ω ∂P, ∀ φ : LQGMetric.TestC, hC ω φ = H ω φ := by
  obtain ⟨R, W, F, hC, c, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcone, hobs⟩ :=
    MatedCRT.Sec1.exists_reference_cone_observables_with_all_test_pairings h hγ0 hγ2
  refine ⟨_, _, hcone, ?_⟩
  filter_upwards [hobs, hHae] with ω ho hω φ
  obtain ⟨-, -, -, -, -, hall⟩ := ho
  have e := matedCRT_coneField_coneRadial_eq γ (X ω) (fun t => B t ω) (fun t => B' t ω)
  have hφ : MatedCRTHarmonic.CellScaling.coneFieldOf γ (X ω) (fun t => B t ω) (fun t => B' t ω) φ =
      H ω φ := by
    rw [← e]
    exact hω φ
  exact (hall φ).trans hφ

/-- At every positive radius and center, the distributional circle version of a measurable field represented by a
quantum cone is the circle average of the cone, on one almost sure event. -/
theorem ae_distributionCircleVersion_eq_of_isQuantumCone {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {γ : ℝ} {hC : Ω → (ℂ → ℝ) → ℝ} {hcirc : Ω → ℝ → ℂ → ℝ} (hQ : IsQuantumCone γ P hC hcirc)
    {H : Ω → LQGMetric.DistC} (hH : ∀ᵐ ω ∂P, ∀ φ : LQGMetric.TestC, hC ω φ = H ω φ) :
    ∀ᵐ ω ∂P, ∀ r : ℝ, 0 < r → ∀ z : ℂ,
      MatedCRT.Sec1.distributionCircleVersion (H ω) r z = hcirc ω r z := by
  have hgrid : ∀ᵐ ω ∂P, ∀ n m : ℕ, ∀ k a b : ℤ, 0 < k →
      LQGMetric.circleAvg (H ω) ((k : ℝ) / 2 ^ n) (FieldCircle.gridPt m a b) =
        hcirc ω ((k : ℝ) / 2 ^ n) (FieldCircle.gridPt m a b) := by
    simp only [ae_all_iff]
    intro n m k a b hk
    have hr : (0 : ℝ) < (k : ℝ) / 2 ^ n := div_pos (Int.cast_pos.mpr hk) (by positivity)
    filter_upwards [hH, CirclePairing.ae_tendsto_circBump_of_isQuantumCone hQ hr
      (MatedCRT.Sec1.norm_gridPt_ne_dyadic m n a b k)] with ω hω ht
    have ht' : Tendsto (fun j => Real.circleAverage (fun x => H ω (LQGMetric.bumpTest j x))
        (FieldCircle.gridPt m a b) ((k : ℝ) / 2 ^ n)) atTop
        (𝓝 (hcirc ω ((k : ℝ) / 2 ^ n) (FieldCircle.gridPt m a b))) := by
      apply ht.congr
      intro j
      rw [LQGMetric.CircleAvg.circleAverage_pairing]
      exact hω _
    exact ht'.limUnder_eq
  filter_upwards [hgrid, hQ.ae_continuousOn_circle] with ω hg hc
  exact MatedCRT.Sec1.distributionCircleVersion_eq_of_grid (H ω) (hcirc ω) hc hg

/-- Almost surely the area approximations of the cone field of a coupling, with the cone field represented by a
measurable `H`, converge vaguely. -/
theorem ae_exists_isVagueLimitC_of_coupling {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X X₀ hIG₀ : Ω → MatedCRTHarmonic.MatedCRT.Field} {B B' B₀ B₀' : ℝ≥0 → Ω → ℝ} {U : Ω → ℝ}
    {ηL η η₀ : Ω → C(ℝ, ℂ)} {bm : Ω → MatedCRTHarmonic.MatedCRT.Path2}
    (h : MatedCRTHarmonic.MatedCRT.IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm)
    {H : Ω → LQGMetric.DistC}
    (hHae : ∀ᵐ ω ∂P, ∀ φ : LQGMetric.TestC, MatedCRTHarmonic.MatedCRT.coneField (X ω)
      (MatedCRTHarmonic.MatedCRT.coneRadial γ γ (fun u => B u ω) (fun u => B' u ω)) φ = H ω φ) :
    ∀ᵐ ω ∂P, ∃ μ, MatedCRTHarmonic.CellScaling.IsVagueLimitC
      (MatedCRTHarmonic.CellScaling.lqgAreaApprox γ (H ω)) μ := by
  filter_upwards [MatedCRTHarmonic.MesoModel.FrozenIdentities.ae_exists_isVagueLimitC_cone h ⟨hγ0, hγ2⟩,
    hHae] with ω ⟨μ, hμ⟩ hω
  have he : MatedCRTHarmonic.MatedCRT.coneField (X ω)
      (MatedCRTHarmonic.MatedCRT.coneRadial γ γ (fun u => B u ω) (fun u => B' u ω)) = H ω := by
    ext φ
    exact hω φ
  have hμ' : MatedCRTHarmonic.MatedCRT.IsVagueLimitC (MatedCRTHarmonic.MatedCRT.lqgAreaApprox γ (H ω)) μ := by
    rw [← he]
    exact hμ
  exact ⟨μ, hμ'⟩

/-- The area measure of the cone field is a dyadic limit of the circle averages of the reference cone. -/
theorem ae_isLQGLimit_lqgArea_of_isQuantumCone {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    {γ : ℝ} {hC : Ω → (ℂ → ℝ) → ℝ} {hcirc : Ω → ℝ → ℂ → ℝ} (hQ : IsQuantumCone γ P hC hcirc)
    {H : Ω → LQGMetric.DistC} (hHm : Measurable H)
    (hH : ∀ᵐ ω ∂P, ∀ φ : LQGMetric.TestC, hC ω φ = H ω φ)
    (hlim : ∀ᵐ ω ∂P, ∃ μ, MatedCRTHarmonic.CellScaling.IsVagueLimitC
      (MatedCRTHarmonic.CellScaling.lqgAreaApprox γ (H ω)) μ) :
    ∀ᵐ ω ∂P, IsLQGLimit γ (hcirc ω) (MatedCRTHarmonic.CellScaling.lqgArea γ (H ω)) := by
  filter_upwards [hlim, ae_cone_circleAvg_eq_spatial hQ hHm hH LatticeProb.LQG.dyadicScale
    (fun n => by unfold LatticeProb.LQG.dyadicScale; positivity)] with ω ⟨μ, hμ⟩ hc
  rw [MatedCRTHarmonic.LQGCoord.lqgArea_eq_of_isVagueLimitC hμ,
    HarmonicBalls.LPBridge.isLQGLimit_iff]
  have hs (k : ℕ) : MatedCRTHarmonic.CellScaling.dyadicScale k = LatticeProb.LQG.dyadicScale k := by
    simp [MatedCRTHarmonic.CellScaling.dyadicScale, LatticeProb.LQG.dyadicScale, zpow_neg, zpow_natCast]
  have ha (k : ℕ) : MatedCRTHarmonic.CellScaling.lqgAreaApprox γ (H ω) k =
      LatticeProb.LQG.lqgApprox γ (hcirc ω) (LatticeProb.LQG.dyadicScale k) := by
    simp only [MatedCRTHarmonic.CellScaling.lqgAreaApprox, LatticeProb.LQG.lqgApprox, hs]
    apply withDensity_congr_ae
    filter_upwards [hc k] with z hz
    rw [hz]
  have : IsFiniteMeasureOnCompacts μ := ⟨hμ.1⟩
  refine ⟨inferInstance, fun f hf hfc => ?_⟩
  simpa only [ha] using hμ.2 f hf hfc

/-- The cone data of a coupling: a reference quantum cone representing the cone field and the area measure as a
dyadic limit of its circle averages, which is a random measure. -/
theorem exists_coneData_of_coupling {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X X₀ hIG₀ : Ω → MatedCRTHarmonic.MatedCRT.Field} {B B' B₀ B₀' : ℝ≥0 → Ω → ℝ} {U : Ω → ℝ}
    {ηL η η₀ : Ω → C(ℝ, ℂ)} {bm : Ω → MatedCRTHarmonic.MatedCRT.Path2}
    (h : MatedCRTHarmonic.MatedCRT.IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm)
    {H : Ω → LQGMetric.DistC} (hHm : Measurable H)
    (hHae : ∀ᵐ ω ∂P, ∀ φ : LQGMetric.TestC, MatedCRTHarmonic.MatedCRT.coneField (X ω)
      (MatedCRTHarmonic.MatedCRT.coneRadial γ γ (fun u => B u ω) (fun u => B' u ω)) φ = H ω φ) :
    ∃ (hC : Ω → (ℂ → ℝ) → ℝ) (a : Ω → ℝ → ℂ → ℝ), IsQuantumCone γ P hC a ∧
      (∀ᵐ ω ∂P, ∀ φ : LQGMetric.TestC, hC ω φ = H ω φ) ∧
      (∀ᵐ ω ∂P, IsLQGLimit γ (a ω) (MatedCRTHarmonic.CellScaling.lqgArea γ (H ω))) ∧
      AEMeasurable (fun ω => MatedCRTHarmonic.CellScaling.lqgArea γ (H ω)) P := by
  have := h.isProbabilityMeasure
  obtain ⟨hC, a, hQ, hrep⟩ := exists_isQuantumCone_of_coupling hγ0 hγ2 h hHae
  have hlim := ae_exists_isVagueLimitC_of_coupling hγ0 hγ2 h hHae
  exact ⟨hC, a, hQ, hrep, ae_isLQGLimit_lqgArea_of_isQuantumCone hQ hHm hrep hlim,
    LatticeProb.aemeasurable_lqgArea_of_ae_vagueLimit hHm.aemeasurable hlim⟩

/-- **The triple (distribution, circle averages, area measure) has the same law for two quantum cones** with
represented fields and area measures that are dyadic limits of their circle averages. -/
theorem identDistrib_distribution_circleProcess_lqgMeasure_of_isQuantumCone {γ : ℝ}
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {hC : Ω → (ℂ → ℝ) → ℝ} {a : Ω → ℝ → ℂ → ℝ} {hC' : Ω' → (ℂ → ℝ) → ℝ} {a' : Ω' → ℝ → ℂ → ℝ}
    (hQ : IsQuantumCone γ P hC a) (hQ' : IsQuantumCone γ P' hC' a')
    {H : Ω → LQGMetric.DistC} {H' : Ω' → LQGMetric.DistC} (hH : Measurable H) (hH' : Measurable H')
    (hrep : ∀ᵐ ω ∂P, ∀ φ : LQGMetric.TestC, hC ω φ = H ω φ)
    (hrep' : ∀ᵐ ω ∂P', ∀ φ : LQGMetric.TestC, hC' ω φ = H' ω φ)
    {μ : Ω → Measure ℂ} {μ' : Ω' → Measure ℂ}
    (hμ : ∀ᵐ ω ∂P, IsLQGLimit γ (a ω) (μ ω)) (hμ' : ∀ᵐ ω ∂P', IsLQGLimit γ (a' ω) (μ' ω))
    (hmμ : AEMeasurable μ P) (hmμ' : AEMeasurable μ' P') :
    IdentDistrib (fun ω => (H ω, circleProcess (a ω), μ ω))
      (fun ω => (H' ω, circleProcess (a' ω), μ' ω)) P P' := by
  have hlaw : P.map H = P'.map H' := MatedCRT.Sec1.IsQuantumCone.distribution_law_eq hQ hQ' hrep hrep'
  have hc : Measurable fun ω => circleProcess (a ω) :=
    measurable_pi_iff.2 fun p => hQ.measurable_circle p.1 p.2 p.1.2
  have hc' : Measurable fun ω => circleProcess (a' ω) :=
    measurable_pi_iff.2 fun p => hQ'.measurable_circle p.1 p.2 p.1.2
  have hleft : (fun ω => (H ω, MatedCRT.Sec1.distributionCircleCode (H ω))) =ᵐ[P]
      fun ω => (H ω, circleProcess (a ω)) := by
    filter_upwards [ae_distributionCircleVersion_eq_of_isQuantumCone hQ hrep] with ω hω
    congr 1
    funext p
    exact hω p.1 p.1.property p.2
  have hright : (fun ω => (H' ω, MatedCRT.Sec1.distributionCircleCode (H' ω))) =ᵐ[P']
      fun ω => (H' ω, circleProcess (a' ω)) := by
    filter_upwards [ae_distributionCircleVersion_eq_of_isQuantumCone hQ' hrep'] with ω hω
    congr 1
    funext p
    exact hω p.1 p.1.property p.2
  have hjoint : P.map (fun ω => (H ω, circleProcess (a ω))) =
      P'.map (fun ω => (H' ω, circleProcess (a' ω))) := by
    rw [← Measure.map_congr hleft, ← Measure.map_congr hright]
    exact MatedCRT.Sec1.map_distribution_circleCode_eq_of_map_eq hH hH' hlaw
  have hpair : IdentDistrib (fun ω => (H ω, circleProcess (a ω)))
      (fun ω => (H' ω, circleProcess (a' ω))) P P' :=
    ⟨hH.aemeasurable.prodMk hc.aemeasurable, hH'.aemeasurable.prodMk hc'.aemeasurable, hjoint⟩
  refine LatticeProb.identDistrib_prodMk_of_forall_restrict hH hH' fun A hA => ?_
  exact identDistrib_circleProcess_lqgMeasure_of_identDistrib
    (ae_restrict_of_ae hQ.ae_continuousOn_circle) (ae_restrict_of_ae hQ'.ae_continuousOn_circle)
    (ae_restrict_of_ae hμ) (ae_restrict_of_ae hμ') hmμ.restrict hmμ'.restrict
    (LatticeProb.identDistrib_restrict_preimage_of_prodMk hH hH' hpair hA)

/-- **The field, its circle averages and its area measure are independent of the curve of a coupling.** -/
theorem indepFun_circleProcess_lqgMeasure_distribution_igCurve_of_coupling_cone {γ : ℝ}
    (hγ0 : 0 < γ) (hγ2 : γ < 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X X₀ hIG₀ : Ω → MatedCRTHarmonic.MatedCRT.Field} {B B' B₀ B₀' : ℝ≥0 → Ω → ℝ} {U : Ω → ℝ}
    {ηL η η₀ : Ω → C(ℝ, ℂ)} {bm : Ω → MatedCRTHarmonic.MatedCRT.Path2}
    (h : MatedCRTHarmonic.MatedCRT.IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm)
    {hC : Ω → (ℂ → ℝ) → ℝ} {hcirc : Ω → ℝ → ℂ → ℝ} (hQ : IsQuantumCone γ P hC hcirc)
    {H : Ω → LQGMetric.DistC}
    (hHae : ∀ᵐ ω ∂P, ∀ φ : LQGMetric.TestC, MatedCRTHarmonic.MatedCRT.coneField (X ω)
      (MatedCRTHarmonic.MatedCRT.coneRadial γ γ (fun u => B u ω) (fun u => B' u ω)) φ = H ω φ)
    (hHrep : ∀ᵐ ω ∂P, ∀ φ : LQGMetric.TestC, hC ω φ = H ω φ)
    {μ : Ω → Measure ℂ} (hlim : ∀ᵐ ω ∂P, IsLQGLimit γ (hcirc ω) (μ ω)) :
    IndepFun (fun ω => (circleProcess (hcirc ω), μ ω, H ω)) ηL P := by
  obtain ⟨Hc, -, hind, hHc⟩ := exists_coneField_version_indepFun_igCurve h hγ0 hγ2
  have hHH : ∀ᵐ ω ∂P, H ω = Hc ω := by
    filter_upwards [hHae, hHc] with ω h1 h2
    ext φ
    rw [← h1 φ, h2]
  have hpair : ∀ᵐ ω ∂P, ∀ φ : LQGMetric.TestC, hC ω φ = Hc ω φ := by
    filter_upwards [hHrep, hHH] with ω h1 h2 φ
    rw [h1 φ, h2]
  have hcirc' := ae_distributionCircleVersion_eq_of_isQuantumCone hQ hpair
  obtain ⟨V, hV, hgen⟩ := exists_countable_openMass_generation
  obtain ⟨F, hFm, hF⟩ := exists_measurable_openMass_decoder γ V hV
  have hcont := hQ.ae_continuousOn_circle
  let e : (Set.Ioi (0 : ℝ) × ℂ → ℝ) × Measure ℂ × LQGMetric.DistC →
      (Set.Ioi (0 : ℝ) × ℂ → ℝ) × (ℕ → ℝ≥0∞) × LQGMetric.DistC := fun q =>
    (q.1, fun n => q.2.1 (V n), q.2.2)
  let Z : Ω → (Set.Ioi (0 : ℝ) × ℂ → ℝ) × Measure ℂ × LQGMetric.DistC := fun ω =>
    (circleProcess (hcirc ω), μ ω, H ω)
  let g : LQGMetric.DistC → (Set.Ioi (0 : ℝ) × ℂ → ℝ) × (ℕ → ℝ≥0∞) × LQGMetric.DistC := fun k =>
    (MatedCRT.Sec1.distributionCircleCode k, F (MatedCRT.Sec1.distributionCircleCode k), k)
  have hgm : Measurable g := MatedCRT.Sec1.measurable_distributionCircleCode.prodMk
    ((hFm.comp MatedCRT.Sec1.measurable_distributionCircleCode).prodMk measurable_id)
  have hcp : ∀ᵐ ω ∂P, MatedCRT.Sec1.distributionCircleCode (Hc ω) = circleProcess (hcirc ω) := by
    filter_upwards [hcirc'] with ω hω
    funext p
    exact hω p.1 p.1.2 p.2
  have hae : (e ∘ Z) =ᵐ[P] g ∘ Hc := by
    filter_upwards [hlim, hcont, hcp, hHH] with ω hl hc hp hh
    simp only [Function.comp_apply, e, Z, g]
    rw [hp, hF _ _ hc hl, hh]
  have hind' : IndepFun (e ∘ Z) ηL P :=
    (hind.comp hgm measurable_id).congr hae.symm (ae_eq_refl _)
  have hL : ∀ᵐ ω ∂P, Z ω ∈ {q : (Set.Ioi (0 : ℝ) × ℂ → ℝ) × Measure ℂ × LQGMetric.DistC |
      IsLocallyFiniteMeasure q.2.1} := by
    filter_upwards [hlim] with ω hl
    exact hl.isLocallyFiniteMeasure
  exact indepFun_of_embedding_ae e _ hL (hcomap_prod_openMass V hgen) hind'

/-- A curve parametrized by the area of the vague limit of the area approximations, from the clause `areaParam` of a
coupling: the interval-area identity and the order isomorphism fixing `0` give the area parametrization. -/
theorem isAreaParametrized_of_areaParam {μ : Measure ℂ} {ηL ηc : C(ℝ, ℂ)}
    (hs : Function.Surjective ηL) (h0 : ηL 0 = 0) (φ : ℝ ≃o ℝ) (hφ0 : φ 0 = 0)
    (hφ : ∀ t, ηc t = ηL (φ t)) (harea : ∀ s t : ℝ, s ≤ t → μ (ηc '' Icc s t) = ENNReal.ofReal (t - s)) :
    IsAreaParametrized μ ⇑ηc := by
  refine ⟨ηc.continuous, ?_, ?_, fun a b hab => harea a b hab.le⟩
  · rw [hφ, hφ0, h0]
  · intro z
    obtain ⟨t, ht⟩ := hs z
    exact ⟨φ.symm t, by rw [hφ, OrderIso.apply_symm_apply, ht]⟩

/-- **The area-parametrized curve of a coupling** is the area parametrization of its Lebesgue-parametrized curve by
the area measure of the cone field. -/
theorem ae_areaParam_lqgArea_eq_of_coupling {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X X₀ hIG₀ : Ω → MatedCRTHarmonic.MatedCRT.Field} {B B' B₀ B₀' : ℝ≥0 → Ω → ℝ} {U : Ω → ℝ}
    {ηL η η₀ : Ω → C(ℝ, ℂ)} {bm : Ω → MatedCRTHarmonic.MatedCRT.Path2}
    (h : MatedCRTHarmonic.MatedCRT.IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm)
    {H : Ω → LQGMetric.DistC}
    (hHae : ∀ᵐ ω ∂P, ∀ φ : LQGMetric.TestC, MatedCRTHarmonic.MatedCRT.coneField (X ω)
      (MatedCRTHarmonic.MatedCRT.coneRadial γ γ (fun u => B u ω) (fun u => B' u ω)) φ = H ω φ) :
    ∀ᵐ ω ∂P, areaParam (MatedCRTHarmonic.CellScaling.lqgArea γ (H ω)) (ηL ω) = ⇑(η ω) := by
  have hlim := ae_exists_isVagueLimitC_of_coupling hγ0 hγ2 h hHae
  filter_upwards [hlim, hHae, h.spaceFilling, h.areaParam] with ω ⟨μ, hμ⟩ hω hsf hap
  obtain ⟨hsurj, hprop, h0, hvol⟩ := hsf
  obtain ⟨⟨φ, hφ0, hφ⟩, harea⟩ := hap
  have he : MatedCRTHarmonic.MatedCRT.coneField (X ω)
      (MatedCRTHarmonic.MatedCRT.coneRadial γ γ (fun u => B u ω) (fun u => B' u ω)) = H ω := by
    ext φ
    exact hω φ
  have hv : MatedCRTHarmonic.MatedCRT.IsVagueLimitC (MatedCRTHarmonic.MatedCRT.lqgAreaApprox γ
      (MatedCRTHarmonic.MatedCRT.coneField (X ω)
        (MatedCRTHarmonic.MatedCRT.coneRadial γ γ (fun u => B u ω) (fun u => B' u ω)))) μ := by
    rw [he]
    exact hμ
  have hareaeq : MatedCRTHarmonic.CellScaling.lqgArea γ (H ω) = μ :=
    MatedCRTHarmonic.LQGCoord.lqgArea_eq_of_isVagueLimitC hμ
  have hpar : IsAreaParametrized μ ⇑(η ω) :=
    isAreaParametrized_of_areaParam hsurj h0 φ hφ0 hφ (harea μ hv)
  have : IsFiniteMeasureOnCompacts μ := ⟨hμ.1⟩
  rw [hareaeq]
  exact areaParam_eq_of_isLebesgueRepresentative hpar ⟨h0, hsurj, hprop, hvol, φ, hφ0, hφ⟩

/-- **The joint law of the cone field and the area-parametrized curve of a mating-of-trees coupling** depends only on
`γ` and on the law of the rational-time code of the Lebesgue-parametrized curve: for two couplings, `0 < γ < 2`, with
the same code law, measurable versions `H, H'` of the cone fields and measurable versions `η', ζ'` of the
area-parametrized curves, the pairs `(H, η')` and `(H', ζ')` are identically distributed. -/
theorem identDistrib_distribution_curveVersion_of_coupling {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2)
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {X X₀ hIG₀ : Ω → MatedCRTHarmonic.MatedCRT.Field} {B B' B₀ B₀' : ℝ≥0 → Ω → ℝ} {U : Ω → ℝ}
    {ηL η η₀ : Ω → C(ℝ, ℂ)} {bm : Ω → MatedCRTHarmonic.MatedCRT.Path2}
    {Y Y₀ kIG₀ : Ω' → MatedCRTHarmonic.MatedCRT.Field} {C C' C₀ C₀' : ℝ≥0 → Ω' → ℝ} {V : Ω' → ℝ}
    {ζL ζ ζ₀ : Ω' → C(ℝ, ℂ)} {bm' : Ω' → MatedCRTHarmonic.MatedCRT.Path2}
    (h : MatedCRTHarmonic.MatedCRT.IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm)
    (k : MatedCRTHarmonic.MatedCRT.IsMatingOfTreesCoupling γ P' Y Y₀ kIG₀ C C' C₀ C₀' V ζL ζ ζ₀ bm')
    (hlaw : P.map (fun ω => slePathCode (ηL ω)) = P'.map (fun ω => slePathCode (ζL ω)))
    {H : Ω → LQGMetric.DistC} (hH : Measurable H)
    (hHae : ∀ᵐ ω ∂P, ∀ φ : LQGMetric.TestC, MatedCRTHarmonic.MatedCRT.coneField (X ω)
      (MatedCRTHarmonic.MatedCRT.coneRadial γ γ (fun u => B u ω) (fun u => B' u ω)) φ = H ω φ)
    {H' : Ω' → LQGMetric.DistC} (hH' : Measurable H')
    (hHae' : ∀ᵐ ω ∂P', ∀ φ : LQGMetric.TestC, MatedCRTHarmonic.MatedCRT.coneField (Y ω)
      (MatedCRTHarmonic.MatedCRT.coneRadial γ γ (fun u => C u ω) (fun u => C' u ω)) φ = H' ω φ)
    {η' : Ω → C(ℝ, ℂ)} (hη'm : Measurable η') (hη' : ∀ᵐ ω ∂P, η' ω = η ω)
    {ζ' : Ω' → C(ℝ, ℂ)} (hζ'm : Measurable ζ') (hζ' : ∀ᵐ ω ∂P', ζ' ω = ζ ω) :
    IdentDistrib (fun ω => (H ω, η' ω)) (fun ω => (H' ω, ζ' ω)) P P' := by
  have := h.isProbabilityMeasure
  have := k.isProbabilityMeasure
  obtain ⟨hC, a, hQ, hrep, hlq, hmμ⟩ := exists_coneData_of_coupling hγ0 hγ2 h hH hHae
  obtain ⟨hC', a', hQ', hrep', hlq', hmμ'⟩ := exists_coneData_of_coupling hγ0 hγ2 k hH' hHae'
  have hLm := h.measurable_curves.1
  have kLm := k.measurable_curves.1
  have hLL : IdentDistrib ηL ζL P P' := by
    refine ⟨hLm.aemeasurable, kLm.aemeasurable, measurableEmbedding_slePathCode.map_injective ?_⟩
    rw [Measure.map_map measurableEmbedding_slePathCode.measurable hLm,
      Measure.map_map measurableEmbedding_slePathCode.measurable kLm]
    exact hlaw
  have htrip := identDistrib_distribution_circleProcess_lqgMeasure_of_isQuantumCone hQ hQ' hH hH' hrep
    hrep' hlq hlq' hmμ hmμ'
  have hind := indepFun_circleProcess_lqgMeasure_distribution_igCurve_of_coupling_cone hγ0 hγ2 h hQ hHae
    hrep hlq
  have kind := indepFun_circleProcess_lqgMeasure_distribution_igCurve_of_coupling_cone hγ0 hγ2 k hQ' hHae'
    hrep' hlq'
  have hperm : Measurable fun q : (Set.Ioi (0 : ℝ) × ℂ → ℝ) × Measure ℂ × LQGMetric.DistC =>
      (q.2.2, q.1, q.2.1) :=
    (measurable_snd.comp measurable_snd).prodMk (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hind' : IndepFun (fun ω => (H ω, circleProcess (a ω), MatedCRTHarmonic.CellScaling.lqgArea γ (H ω)))
      ηL P := hind.comp hperm measurable_id
  have kind' : IndepFun (fun ω => (H' ω, circleProcess (a' ω),
      MatedCRTHarmonic.CellScaling.lqgArea γ (H' ω))) ζL P' := kind.comp hperm measurable_id
  have hpair := htrip.prodMk hLL hind' kind'
  have hm : Measurable fun p : (LQGMetric.DistC × (Set.Ioi (0 : ℝ) × ℂ → ℝ) × Measure ℂ) × C(ℝ, ℂ) =>
      (p.1.1, fun q : ℚ => areaParam p.1.2.2 p.2 (q : ℝ)) :=
    (measurable_fst.comp measurable_fst).prodMk
      (measurable_pi_iff.2 fun q => (measurable_pi_apply (q : ℝ)).comp
        (measurable_areaParam_curve.comp
          ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)))
  have h3 := hpair.comp hm
  have e1 := ae_areaParam_lqgArea_eq_of_coupling hγ0 hγ2 h hHae
  have e2 := ae_areaParam_lqgArea_eq_of_coupling hγ0 hγ2 k hHae'
  have hcode : IdentDistrib (fun ω => (H ω, slePathCode (η' ω))) (fun ω => (H' ω, slePathCode (ζ' ω)))
      P P' := by
    refine (IdentDistrib.of_ae_eq
      (hH.prodMk (measurableEmbedding_slePathCode.measurable.comp hη'm)).aemeasurable ?_).trans
      (h3.trans (IdentDistrib.of_ae_eq h3.aemeasurable_snd ?_))
    · filter_upwards [hη', e1] with ω h1 h2
      simp only [Function.comp_apply]
      rw [slePathCode_eq_restrict (congrArg DFunLike.coe h1), h2]
    · filter_upwards [hζ', e2] with ω h1 h2
      simp only [Function.comp_apply]
      rw [slePathCode_eq_restrict (congrArg DFunLike.coe h1), h2]
  have hemb : MeasurableEmbedding (Prod.map (id : LQGMetric.DistC → LQGMetric.DistC) slePathCode) :=
    MeasurableEmbedding.id.prodMap measurableEmbedding_slePathCode
  refine ⟨(hH.prodMk hη'm).aemeasurable, (hH'.prodMk hζ'm).aemeasurable, hemb.map_injective ?_⟩
  rw [Measure.map_map hemb.measurable (hH.prodMk hη'm), Measure.map_map hemb.measurable (hH'.prodMk hζ'm)]
  exact hcode.map_eq

end MatedCRT.FirstPass.Derived
