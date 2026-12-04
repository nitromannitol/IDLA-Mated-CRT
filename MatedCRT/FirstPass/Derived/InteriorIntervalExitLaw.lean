import MatedCRT.FirstPass.Derived.InteriorIntervalRecord
import MatedCRT.FirstPass.Derived.WindowChartBGDiscreteLawIntrinsic

/-!
# Discrete lifetime laws from interior mesh records

The recorded walk exits when it first visits a label whose recorded
representative is outside the test disk. The lifetime is measured in the
same median-clock units as the interpolated walk.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MatedCRT

/-- A cell has a retained representative inside the test disk. -/
def InteriorMeshCode.inside (C : InteriorMeshCode) (ε r : ℝ) (j : ℤ) : Prop :=
  C.covers (ε * ((j : ℝ) - 1)) (ε * j) ∧ C.eval (ε * j) ∈ Metric.ball 0 r

theorem measurableSet_interiorMeshCode_inside (ε r : ℝ) (j : ℤ) :
    MeasurableSet {C : InteriorMeshCode | C.inside ε r j} := by
  refine (measurableSet_interiorMeshCode_covers _ _).inter ?_
  exact (measurable_interiorMeshCode_eval.comp (measurable_id.prodMk measurable_const))
    Metric.isOpen_ball.measurableSet

/-- The lifetime through retained labels, divided by the deterministic mesh speed.
There is infinite lifetime for a nonpositive speed or a path that never exits. -/
noncomputable def InteriorMeshCode.exitTime (C : InteriorMeshCode) (ε r speed : ℝ)
    (walk : ℕ → ℤ) : ℝ≥0∞ := by
  classical
  exact if 0 < speed then
    ⨅ n : ℕ, if C.inside ε r (walk n) then ⊤ else (n : ℝ≥0∞) / ENNReal.ofReal speed
  else ⊤

/-- The lifetime is jointly measurable in the record and the label path. -/
theorem measurable_interiorMeshCode_exitTime (ε r speed : ℝ) :
    Measurable fun q : InteriorMeshCode × (ℕ → ℤ) => q.1.exitTime ε r speed q.2 := by
  classical
  by_cases hs : 0 < speed
  · simp only [InteriorMeshCode.exitTime, hs, ite_true]
    refine Measurable.iInf fun n => ?_
    have hn : Measurable fun q : InteriorMeshCode × (ℕ → ℤ) => q.1.inside ε r (q.2 n) :=
      measurable_mem_of (A := fun (C : InteriorMeshCode) => {j | C.inside ε r j})
        (measurableSet_interiorMeshCode_inside ε r) n
    exact Measurable.ite (measurableSet_setOfPred.2 hn) measurable_const measurable_const
  · simp only [InteriorMeshCode.exitTime, hs, ite_false]
    exact measurable_const

/-- The distribution of the lifetime from a specified label uses the record's weights. -/
noncomputable def InteriorMeshCode.exitLaw (C : InteriorMeshCode) (ε r speed : ℝ) (j : ℤ) :
    ProbabilityMeasure ℝ≥0∞ :=
  ⟨(srwLaw C.2.2 j).map (C.exitTime ε r speed),
    (Measure.isProbabilityMeasure_map_iff
      ((measurable_interiorMeshCode_exitTime ε r speed).comp measurable_prodMk_left).aemeasurable).2
      inferInstance⟩

/-- The exit law is measurable jointly with the starting label. -/
theorem measurable_interiorMeshCode_exitLaw (ε r speed : ℝ) :
    Measurable fun q : InteriorMeshCode × ℤ => q.1.exitLaw ε r speed q.2 := by
  refine measurable_from_prod_countable_left fun j => ?_
  unfold InteriorMeshCode.exitLaw
  refine Measurable.subtype_mk ?_
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hcovered := measurable_interiorMeshCode_exitTime ε r speed hs
  have hweights : Measurable fun C : InteriorMeshCode => C.2.2 :=
    measurable_snd.comp measurable_snd
  convert (frozenWalkKernel hweights j).measurable_kernel_prodMk_left hcovered using 1
  funext C
  exact Measure.map_apply
    ((measurable_interiorMeshCode_exitTime ε r speed).comp measurable_prodMk_left) hs

end MatedCRT
