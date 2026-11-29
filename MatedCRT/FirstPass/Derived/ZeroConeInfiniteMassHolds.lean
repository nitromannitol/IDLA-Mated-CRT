import MatedCRT.FirstPass.Derived.ZeroConeInfiniteMassProof
import MatedCRT.FirstPass.Derived.ZeroConeScaleInvariance
import MatedCRT.FirstPass.Derived.ZeroConeMassScaling
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4Existence
import LatticeProb.Bonanno.MatedCRTHarmonic.LQGCone.OpenSupport
import LatticeProb.Bonanno.MatedCRTHarmonic.MesoModel.FrozenIdentities

/-!
# The area measure of the `0`-quantum cone has infinite total mass

`zeroConeInfiniteMass_holds` proves `ZeroConeInfiniteMass`: almost surely the γ-LQG area measure of the circle-average
embedding `h` of the `0`-quantum cone has infinite total mass, as stated for every `α`-quantum cone by
Gwynne–Miller–Sheffield (arXiv:1705.11161, Section 2.3.1, p. 17). It uses the case `α = 0` of the scaling invariance
of the `α`-quantum cone (Duplantier–Miller–Sheffield, arXiv:1409.7055, Proposition 4.13 (i), stated for every
`α < Q`): the field
`h_{b₀} = h(R_{b₀} ·) + Q log R_{b₀} - γ⁻¹ log b₀` rescaled at the last time `R_{b₀}` its radial part reaches the level
`γ⁻¹ log b₀` has the law of `h` (`map_coneRescaleField_zeroConeFieldOf`), and almost surely
`b₀ · M(h_{b₀})(B_1(0)) ≤ M h(ℂ)` (`ae_ofReal_mul_measure_ball_le_univ`). With `b₀ = n + 1` the total mass dominates
`(n + 1)` times a copy of the unit-disc mass, which is almost surely positive (the area of a nonempty open set is
positive, `LQGCone.ae_lqgArea_coneField_open_pos`), so it is infinite (`ae_eq_top_of_forall_mul_le`).
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology MatedCRTHarmonic MatedCRTHarmonic.MatedCRT
open scoped NNReal ENNReal

namespace MatedCRT

/-- **The area measure of the `0`-quantum cone has infinite total mass.** -/
theorem zeroConeInfiniteMass_holds (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) : ZeroConeInfiniteMass γ hγ := by
  intro Ω' mΩ' P' X₀' b b' hP hX hb hb' hXbb hbb' M hM hMv
  have hZm : AEMeasurable (zeroConeFieldOf γ X₀' b b') P' :=
    ZeroConeRoot.aemeasurable_zeroConeFieldOf γ hX hb hb' hbb'
  set H : ℕ → Ω' → Field := fun n ω => coneRescaleField γ
    (coneScale γ 0 (fun t => b t ω) (fun t => b' t ω) ((n : ℝ) + 1)) ((n : ℝ) + 1) (zeroConeFieldOf γ X₀' b b' ω)
    with hH
  have hA : ∀ n : ℕ, AEMeasurable (H n) P' ∧ P'.map (H n) = P'.map (zeroConeFieldOf γ X₀' b b') := fun n =>
    map_coneRescaleField_zeroConeFieldOf hγ.1 hX hb hb' ⟨hXbb, hbb'⟩ ((n : ℝ) + 1)
  have hmU : Measurable fun x : Field => M x univ := (Measure.measurable_coe MeasurableSet.univ).comp hM
  have hmB : Measurable fun x : Field => M x (Metric.ball 0 1) :=
    (Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp hM
  rw [ae_map_iff hZm (measurableSet_eq_fun hmU measurable_const)]
  refine ae_eq_top_of_forall_mul_le (P := P') (F := fun ω => M (zeroConeFieldOf γ X₀' b b' ω) univ)
    (G := fun ω => M (zeroConeFieldOf γ X₀' b b' ω) (Metric.ball 0 1))
    (fun n ω => M (H n ω) (Metric.ball 0 1)) (hmU.comp_aemeasurable hZm) (hmB.comp_aemeasurable hZm)
    (fun n => hmB.comp_aemeasurable (hA n).1) (fun n => ?_) (fun n => ?_) ?_
  · -- the rescaled unit-disc mass has the law of the unit-disc mass
    have h1 := AEMeasurable.map_map_of_aemeasurable hmB.aemeasurable (hA n).1
    have h2 := AEMeasurable.map_map_of_aemeasurable (hmB.aemeasurable) hZm
    rw [(hA n).2] at h1
    exact h1.symm.trans h2
  · -- domination of the rescaled copies
    filter_upwards [ae_ofReal_mul_measure_ball_le_univ hγ hX hb hb' M hMv
      (b₀ := (n : ℝ) + 1) (by positivity) (hA n)] with ω hω
    have hcast : ENNReal.ofReal ((n : ℝ) + 1) = (n : ℝ≥0∞) + 1 := by
      rw [ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    rw [← hcast]
    exact hω
  · -- the unit-disc mass is positive
    have hQc : 0 < QuantumZipper.Qc γ := by
      unfold QuantumZipper.Qc
      have := hγ.1
      positivity
    have hXA := MesoModel.FrozenIdentities.indepFun_motConeRadial_of_indep γ 0 hb hb' hXbb
    filter_upwards [LQGCone.ae_lqgArea_coneField_open_pos hγ.1 hγ.2 hQc hX hb hb' hbb' hXA,
      ae_of_ae_map hZm hMv] with ω hpos hv
    rw [← MatedCRTHarmonic.LQGCoord.lqgArea_eq_of_isVagueLimitC hv]
    exact hpos _ Metric.isOpen_ball ⟨0, Metric.mem_ball_self one_pos⟩

end MatedCRT
