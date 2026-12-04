import MatedCRT.FirstPass.Derived.InteriorIntervalLimitLaw
import MatedCRT.FirstPass.Derived.InteriorIntervalRecord

/-!
# The chart orientation from the interval record

The forward chart uses the same first rational mark as the inverse recorded in
the mesh code. The orientation is a Borel function of the original curve.
-/

set_option autoImplicit false

open MeasureTheory Metric Set
open _root_.MatedCRTHarmonic.MatedCRT

namespace MatedCRT

private theorem measurableSet_interiorWindowMark (a u b : ℝ) (n : ℕ) :
    MeasurableSet {η : C(ℝ, ℂ) | interiorWindowMark a u b η n} := by
  have he : Measurable (fun η : C(ℝ, ℂ) => η (ratEnum n : ℝ)) := (continuous_eval_const _).measurable
  have hu : Measurable (fun η : C(ℝ, ℂ) => η u) := (continuous_eval_const u).measurable
  change MeasurableSet {η : C(ℝ, ℂ) | ((ratEnum n : ℝ) ∈ Ioo a b ∧
    η (ratEnum n : ℝ) ∈ windowDomain η a u b) ∧ η (ratEnum n : ℝ) ≠ η u}
  exact ((MeasurableSet.const _).inter (measurableSet_setOf_mem_windowDomain a u b he)).inter
    (measurableSet_eq_fun he hu).compl

/-- The rotation taking the first eligible rational chart visit to the positive ray. -/
noncomputable def interiorWindowRotation (a u b : ℝ) (η : C(ℝ, ℂ)) : ℂ :=
  unitRotation (openWindowDiscInv a u b η (η (ratEnum (sInf {n | interiorWindowMark a u b η n}) : ℝ)))

theorem measurable_interiorWindowRotation (a u b : ℝ) :
    Measurable (interiorWindowRotation a u b) := by
  apply measurable_unitRotation.comp
  exact measurable_comp_sInf_index (E := fun η n => interiorWindowMark a u b η n)
    (measurableSet_interiorWindowMark a u b)
    (f := fun n η => openWindowDiscInv a u b η (η (ratEnum n : ℝ)))
    (fun n => measurable_openWindowDiscInv_eval a u b (ratEnum n : ℝ))

open Classical in
theorem interiorWindowRotation_eq {a u b : ℝ} {η : C(ℝ, ℂ)} (h : interiorWindowGood a u b η) :
    interiorWindowRotation a u b η =
      unitRotation (openWindowDiscInv a u b η (η (ratEnum (Nat.find h.2) : ℝ))) := by
  have hidx : sInf {n | interiorWindowMark a u b η n} = Nat.find h.2 :=
    le_antisymm (Nat.sInf_le (Nat.find_spec h.2))
      (Nat.find_min' h.2 (Nat.sInf_mem h.2))
  rw [interiorWindowRotation, hidx]

/-- The forward chart code in the orientation used by the interval record. -/
noncomputable def interiorMarkedDiscCode (a u b : ℝ) (η : C(ℝ, ℂ)) : C(ℂ, ℂ) :=
  (openWindowDiscCode a u b η).comp
    ⟨fun z => (interiorWindowRotation a u b η)⁻¹ * z, continuous_const.mul continuous_id⟩

theorem measurable_interiorMarkedDiscCode (a u b : ℝ) :
    Measurable (interiorMarkedDiscCode a u b) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro z
  have he : Continuous (fun q : C(ℂ, ℂ) × ℂ => q.1 q.2) := continuous_eval
  exact he.measurable.comp ((measurable_openWindowDiscCode a u b).prodMk
    (((measurable_interiorWindowRotation a u b).inv).mul_const z))

theorem interiorMarkedDiscCode_comp_discToPlane (a u b : ℝ) (η : C(ℝ, ℂ)) (w : ℂ) :
    interiorMarkedDiscCode a u b η (discToPlane w) =
      openWindowDiscMap a u b η ((interiorWindowRotation a u b η)⁻¹ * w) := by
  let c := (interiorWindowRotation a u b η)⁻¹
  have hc : ‖c‖ = 1 := norm_inv_unitRotation _
  change openWindowDiscCode a u b η (c * discToPlane w) =
    openWindowDiscCode a u b η (discToPlane (c * w))
  congr 1
  rw [discToPlane, discToPlane, norm_mul, hc, one_mul, mul_smul_comm]

theorem isOpenDiscMap_interiorMarkedDiscCode {a u b : ℝ} {η : C(ℝ, ℂ)}
    (h : interiorWindowGood a u b η) :
    IsOpenDiscMap (windowDomain η a u b) (interiorMarkedDiscCode a u b η ∘ discToPlane) := by
  have he := fun w => interiorMarkedDiscCode_comp_discToPlane a u b η w
  have hEq : interiorMarkedDiscCode a u b η ∘ discToPlane =
      fun w => openWindowDiscMap a u b η ((interiorWindowRotation a u b η)⁻¹ * w) := funext he
  rw [hEq]
  exact (isNormalizedOpenDiscMap_openWindowDiscMap h.1).isOpenDiscMap.comp_mul (norm_inv_unitRotation _)

/-- Evaluating the marked forward disk map inverts the recovered chart coordinate. -/
theorem interiorMarkedDiscCode_eval_interval {a u b ε t : ℝ} {η : C(ℝ, ℂ)}
    {m : ℤ → ℤ → ℕ} (h : interiorWindowGood a u b η) (ht : t ∈ interiorWindowTimes a u b η) :
    interiorMarkedDiscCode a u b η (discToPlane ((interiorIntervalObs a u b ε η m).eval t)) = η t := by
  have hc : interiorWindowRotation a u b η ≠ 0 := unitRotation_ne_zero _
  rw [interiorMarkedDiscCode_comp_discToPlane, interiorIntervalObs_eval_of_mem_times h ht,
    ← interiorWindowRotation_eq h, ← mul_assoc,
    inv_mul_cancel₀ hc, one_mul]
  exact openWindowDiscMap_openWindowDiscInv h.1 ht.2

end MatedCRT
