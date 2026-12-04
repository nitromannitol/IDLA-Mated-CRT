import MatedCRT.FirstPass.Derived.InteriorIntervalRecord
import MatedCRT.FirstPass.Derived.WindowChartBGDiscreteLawIntrinsic
import MatedCRT.FirstPass.Derived.IdentificationTransfer
import MatedCRT.FirstPass.Derived.GMS21AnnulusLocality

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
    (vExitTime {j | C.inside ε r j} walk : ℝ≥0∞) / ENNReal.ofReal speed
  else ⊤

/-- The lifetime is jointly measurable in the record and the label path. -/
theorem measurable_interiorMeshCode_exitTime (ε r speed : ℝ) :
    Measurable fun q : InteriorMeshCode × (ℕ → ℤ) => q.1.exitTime ε r speed q.2 := by
  classical
  by_cases hs : 0 < speed
  · simp only [InteriorMeshCode.exitTime, hs, ite_true]
    have h := FirstPass.Derived.measurable_vExitTime_param
      (A := fun (C : InteriorMeshCode) => {j | C.inside ε r j})
      (measurableSet_interiorMeshCode_inside ε r)
    exact ((measurable_of_countable ENat.toENNReal).comp h).div_const _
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


open Classical in
private theorem map_srwLaw_lifetime_eq_of_rows {A : Set ℤ} {m m' : ℤ → ℤ → ℕ}
    (hrows : ∀ j ∈ A, m j = m' j) (j : ℤ) (speed : ℝ) :
    let F (x : ℕ → ℤ) : ℝ≥0∞ := if 0 < speed then
      (vExitTime A x : ℝ≥0∞) / ENNReal.ofReal speed else ⊤
    (srwLaw m j).map F = (srwLaw m' j).map F := by
  let g (n : ℕ∞) : ℝ≥0∞ := if 0 < speed then
    (n : ℝ≥0∞) / ENNReal.ofReal speed else ⊤
  let F := g ∘ vExitTime A
  have hF : Measurable F := (measurable_of_countable g).comp (measurable_vExitTime A)
  have hstop : F ∘ ExitDecomposition.stoppedPath A = F :=
    funext fun x => congrArg g (ExitDecomposition.vExitTime_stoppedPath A x)
  have hm := srwLaw_map_stoppedPath_eq_of_rows hrows j
  have hmap (W : ℤ → ℤ → ℕ) : (srwLaw W j).map F =
      ((srwLaw W j).map (ExitDecomposition.stoppedPath A)).map F := by
    rw [Measure.map_map hF (ExitDecomposition.measurable_stoppedPath A), hstop]
  exact (hmap m).trans ((congrArg (Measure.map F) hm).trans (hmap m').symm)

/-- Matching the transition rows for all inside labels identifies the recorded exit law
with the law computed using the full weights. -/
theorem InteriorMeshCode.exitLaw_eq_of_rows (C : InteriorMeshCode) (ε r speed : ℝ)
    (m : ℤ → ℤ → ℕ) (hrows : ∀ j, C.inside ε r j → C.2.2 j = m j) (j : ℤ) :
    (C.exitLaw ε r speed j : Measure ℝ≥0∞) = (srwLaw m j).map (C.exitTime ε r speed) :=
  map_srwLaw_lifetime_eq_of_rows (A := {j | C.inside ε r j}) hrows j speed

end MatedCRT
