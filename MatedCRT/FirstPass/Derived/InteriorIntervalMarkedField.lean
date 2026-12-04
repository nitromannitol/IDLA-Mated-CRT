import MatedCRT.FirstPass.Derived.WindowChartBGFieldIntrinsic
import MatedCRT.FirstPass.Derived.InteriorIntervalMarkedReembedding
import MatedCRT.FirstPass.Derived.WindowInteriorIntervalInput

/-!
# The chart field of the marked open window chart is intrinsic

The analogue of `windowFieldIntr` (`WindowChartBGFieldIntrinsic.lean`) for the chart of the window `(a, u, b)`
normalized at the first rational interior mark (`interiorWindowGood`, `InteriorIntervalMarkedChart.lean`), which needs
no entry convergence. With `φ = w ↦ interiorMarkedDiscCode (discToPlane w)` the conformal map of the open disc onto
the window domain `U` and `ψ = interiorWindowRotation * openWindowDiscInv` its inverse,
`interiorMarkedField γ a u b (h, η) ρ = ⟨h, 1_U (ρ ∘ ψ) |ψ'|²⟩ + Q ∫ ρ log |φ'|` when `interiorWindowGood a u b η`
(`0` otherwise).

* it is a Borel function of (field, curve) (`measurable_interiorMarkedField`);
* it is invariant under intrinsic re-embedding over times `T ⊇ [a, b]`
  (`IsIntrinsicCurveDecoratedReembedding.interiorMarkedField_eq`), hence measurable for
  `intrinsicCurveDecoratedSurfaceSigma γ T` (`measurable_intrinsicSigma_interiorMarkedField`);
* when an inverse chart `ψ` of the window domain agrees with the marked inverse chart on `U`, it is the generic
  chart field `chartFieldPairing γ h U (η u) ψ` (`chartFieldPairing_eq_interiorMarkedField`).
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric MarkovProcess
open _root_.HarmonicBalls _root_.MatedCRTHarmonic.MatedCRT
open scoped NNReal ENNReal BoundedContinuousFunction Distributions

namespace MatedCRT

/-! ### The marked chart and its inverse -/

/-- The marked inverse chart `x ↦ (rotation at the first interior mark) * (inverse of the open disc map) x`. -/
noncomputable def interiorMarkedChart (a u b : ℝ) (η : C(ℝ, ℂ)) (x : ℂ) : ℂ :=
  interiorWindowRotation a u b η * openWindowDiscInv a u b η x

/-- The marked conformal map of the open disc `w ↦ interiorMarkedDiscCode (discToPlane w)`. -/
noncomputable def interiorMarkedDiscMap (a u b : ℝ) (η : C(ℝ, ℂ)) (w : ℂ) : ℂ :=
  interiorMarkedDiscCode a u b η (discToPlane w)

theorem interiorMarkedChart_mem_ball (a u b : ℝ) (η : C(ℝ, ℂ)) (x : ℂ) :
    interiorMarkedChart a u b η x ∈ ball (0 : ℂ) 1 := by
  have h1 : ‖interiorWindowRotation a u b η‖ = 1 := norm_unitRotation _
  have h2 := mem_ball_zero_iff.1 (openWindowDiscInv_mem_ball a u b η x)
  rw [mem_ball_zero_iff, interiorMarkedChart, norm_mul, h1, one_mul]
  exact h2

section Window

variable {a u b : ℝ} {η : C(ℝ, ℂ)}

theorem interiorWindowGood.isOpenDiscMap (hG : interiorWindowGood a u b η) :
    IsOpenDiscMap (windowDomain η a u b) (interiorMarkedDiscMap a u b η) :=
  isOpenDiscMap_interiorMarkedDiscCode hG

theorem interiorWindowGood.interiorMarkedDiscMap_interiorMarkedChart (hG : interiorWindowGood a u b η) {x : ℂ}
    (hx : x ∈ windowDomain η a u b) :
    interiorMarkedDiscMap a u b η (interiorMarkedChart a u b η x) = x := by
  have hc : interiorWindowRotation a u b η ≠ 0 := unitRotation_ne_zero _
  unfold interiorMarkedDiscMap interiorMarkedChart
  rw [interiorMarkedDiscCode_comp_discToPlane, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  exact openWindowDiscMap_openWindowDiscInv hG.1 hx

theorem interiorWindowGood.interiorMarkedChart_interiorMarkedDiscMap (hG : interiorWindowGood a u b η) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) :
    interiorMarkedChart a u b η (interiorMarkedDiscMap a u b η w) = w := by
  have hc : interiorWindowRotation a u b η ≠ 0 := unitRotation_ne_zero _
  have hw' : (interiorWindowRotation a u b η)⁻¹ * w ∈ ball (0 : ℂ) 1 := by
    have h1 : ‖(interiorWindowRotation a u b η)⁻¹‖ = 1 := norm_inv_unitRotation _
    rw [mem_ball_zero_iff, norm_mul, h1, one_mul]
    exact mem_ball_zero_iff.1 hw
  unfold interiorMarkedChart interiorMarkedDiscMap
  rw [interiorMarkedDiscCode_comp_discToPlane]
  change interiorWindowRotation a u b η *
    openWindowDiscInv a u b η (openWindowDiscMap a u b η ((interiorWindowRotation a u b η)⁻¹ * w)) = w
  rw [openWindowDiscInv_openWindowDiscMap hG.1 hw', mul_inv_cancel_left₀ hc]

theorem interiorWindowGood.differentiableOn_interiorMarkedChart (hG : interiorWindowGood a u b η) :
    DifferentiableOn ℂ (interiorMarkedChart a u b η) (windowDomain η a u b) :=
  hG.isOpenDiscMap.differentiableOn_of_leftInverse
    (fun _ hx => hG.interiorMarkedDiscMap_interiorMarkedChart hx)
    (fun x _ => interiorMarkedChart_mem_ball a u b η x)

theorem interiorWindowGood.contDiff_interiorMarkedTest (hG : interiorWindowGood a u b η)
    (ρ : 𝓓(unitDiscOpens, ℝ)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (openChartTestFun (windowDomain η a u b) (interiorMarkedChart a u b η) ρ) :=
  contDiff_openChartTestFun hG.isOpenDiscMap (fun _ hx => hG.interiorMarkedDiscMap_interiorMarkedChart hx)
    (fun x _ => interiorMarkedChart_mem_ball a u b η x) ρ

theorem interiorWindowGood.hasCompactSupport_interiorMarkedTest (hG : interiorWindowGood a u b η)
    (ρ : 𝓓(unitDiscOpens, ℝ)) :
    HasCompactSupport (openChartTestFun (windowDomain η a u b) (interiorMarkedChart a u b η) ρ) :=
  hasCompactSupport_openChartTestFun hG.isOpenDiscMap
    (fun _ hx => hG.interiorMarkedDiscMap_interiorMarkedChart hx) ρ

end Window

open Classical in
/-- **The transported test function `1_U (ρ ∘ ψ) |ψ'|²` of the window for the marked inverse chart `ψ`**, a test
function on the plane supported in the window domain `U` when `interiorWindowGood` holds (`0` otherwise). -/
noncomputable def interiorMarkedTest (a u b : ℝ) (η : C(ℝ, ℂ)) (ρ : 𝓓(unitDiscOpens, ℝ)) : LQGMetric.TestC :=
  if hG : interiorWindowGood a u b η then
    ⟨openChartTestFun (windowDomain η a u b) (interiorMarkedChart a u b η) ρ,
      hG.contDiff_interiorMarkedTest ρ, hG.hasCompactSupport_interiorMarkedTest ρ, fun _ _ => trivial⟩
  else 0

theorem interiorMarkedTest_apply {a u b : ℝ} {η : C(ℝ, ℂ)} (hG : interiorWindowGood a u b η)
    (ρ : 𝓓(unitDiscOpens, ℝ)) (x : ℂ) :
    interiorMarkedTest a u b η ρ x =
      openChartTestFun (windowDomain η a u b) (interiorMarkedChart a u b η) ρ x := by
  unfold interiorMarkedTest
  rw [dite_eq_left hG]
  rfl

open Classical in
/-- **The chart field of the marked open window chart**: `ρ ↦ ⟨h, 1_U (ρ ∘ ψ) |ψ'|²⟩ + Q ∫ log |φ'| ρ` for the marked
inverse chart `ψ` and its conformal map `φ = w ↦ interiorMarkedDiscCode (discToPlane w)` of the open disc onto the
window domain `U`, when `interiorWindowGood` holds (`0` otherwise). -/
noncomputable def interiorMarkedField (γ a u b : ℝ) (p : LQGMetric.DistC × C(ℝ, ℂ))
    (ρ : 𝓓(unitDiscOpens, ℝ)) : ℝ :=
  if interiorWindowGood a u b p.2 then
    p.1 (interiorMarkedTest a u b p.2 ρ) +
      MatedCRTHarmonic.MatedCRT.lqgQ γ *
        ∫ w, Real.log ‖deriv (fun w => interiorMarkedDiscCode a u b p.2 (discToPlane w)) w‖ * ρ w
  else 0

theorem interiorMarkedField_of_good {γ a u b : ℝ} {h : LQGMetric.DistC} {η : C(ℝ, ℂ)}
    (hG : interiorWindowGood a u b η) (ρ : 𝓓(unitDiscOpens, ℝ)) :
    interiorMarkedField γ a u b (h, η) ρ = h (interiorMarkedTest a u b η ρ) +
      MatedCRTHarmonic.MatedCRT.lqgQ γ * ∫ w, Real.log ‖deriv (interiorMarkedDiscMap a u b η) w‖ * ρ w := by
  unfold interiorMarkedField
  exact ite_eq_left hG

theorem interiorMarkedField_of_not {γ a u b : ℝ} {h : LQGMetric.DistC} {η : C(ℝ, ℂ)}
    (hG : ¬interiorWindowGood a u b η) (ρ : 𝓓(unitDiscOpens, ℝ)) :
    interiorMarkedField γ a u b (h, η) ρ = 0 := by
  unfold interiorMarkedField
  exact ite_eq_right hG

namespace IsIntrinsicCurveDecoratedReembedding

variable {γ : ℝ} {T : Set ℝ} {h₁ h₂ : LQGMetric.DistC} {η₁ η₂ : C(ℝ, ℂ)} {f : ℂ → ℂ} {a u b : ℝ}

/-- On the open disc, the marked conformal maps of two re-embedded curves differ by `f`. -/
theorem interiorMarkedDiscMap_eq (hf : IsIntrinsicCurveDecoratedReembedding γ T h₁ η₁ h₂ η₂ f)
    (hJ : Icc a b ⊆ T) (hu : u ∈ Icc a b) (hG₂ : interiorWindowGood a u b η₂) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) :
    interiorMarkedDiscMap a u b η₁ w = f (interiorMarkedDiscMap a u b η₂ w) :=
  hf.interiorMarkedDiscCode_eq hJ hu hG₂ hw

end IsIntrinsicCurveDecoratedReembedding

/-! ### Invariance under intrinsic re-embedding -/

namespace IsIntrinsicCurveDecoratedReembedding

variable {γ : ℝ} {T : Set ℝ} {h₁ h₂ : LQGMetric.DistC} {η₁ η₂ : C(ℝ, ℂ)} {f : ℂ → ℂ} {a u b : ℝ}

/-- **The intrinsic chart field of a window is invariant under intrinsic re-embedding** over times `T ⊇ [a, b]`
(Berestycki–Gwynne (2020), (2.1) and (7.34)). -/
theorem interiorMarkedField_eq (hf : IsIntrinsicCurveDecoratedReembedding γ T h₁ η₁ h₂ η₂ f) (hJ : Icc a b ⊆ T)
    (hu : u ∈ Icc a b) : interiorMarkedField γ a u b (h₂, η₂) = interiorMarkedField γ a u b (h₁, η₁) := by
  funext ρ
  by_cases hG₂ : interiorWindowGood a u b η₂
  swap
  · rw [interiorMarkedField_of_not hG₂, interiorMarkedField_of_not (mt (hf.interiorWindowGood_iff hJ hu).1 hG₂)]
  have hG₁ := (hf.interiorWindowGood_iff hJ hu).2 hG₂
  have hW := hf.image_windowDomain hJ hu
  have hφeq : ∀ w ∈ ball (0 : ℂ) 1, interiorMarkedDiscMap a u b η₁ w = f (interiorMarkedDiscMap a u b η₂ w) :=
    fun w hw => hf.interiorMarkedDiscMap_eq hJ hu hG₂ hw
  have hUint : windowDomain η₂ a u b ⊆ interior (η₂ '' T) := windowDomain_subset hJ η₂ u
  have h3 : InjOn f (interior (η₂ '' T)) := hf.2.2.1
  have h4 : DifferentiableOn ℂ f (interior (η₂ '' T)) := hf.2.2.2.1
  have h6 := hf.2.2.2.2.2
  have hφ₂ := hG₂.isOpenDiscMap
  have hψd₁ := hG₁.differentiableOn_interiorMarkedChart
  have hψd₂ := hG₂.differentiableOn_interiorMarkedChart
  have hcomp : ∀ x ∈ windowDomain η₂ a u b, interiorMarkedChart a u b η₁ (f x) = interiorMarkedChart a u b η₂ x := by
    intro x hx
    have hw := interiorMarkedChart_mem_ball a u b η₂ x
    have h1 : f x = interiorMarkedDiscMap a u b η₁ (interiorMarkedChart a u b η₂ x) := by
      rw [hφeq _ hw, hG₂.interiorMarkedDiscMap_interiorMarkedChart hx]
    rw [h1, hG₁.interiorMarkedChart_interiorMarkedDiscMap hw]
  -- the coordinate change `h₂ = h₁ ∘ f + Q log |f'|` on the transported test function
  have hKD : tsupport ρ ⊆ ball (0 : ℂ) 1 := ρ.tsupport_subset
  have hK₂ : IsCompact (interiorMarkedDiscMap a u b η₂ '' tsupport ρ) :=
    (ρ.hasCompactSupport : IsCompact (tsupport ρ)).image_of_continuousOn (hφ₂.continuousOn.mono hKD)
  have hKU₂ : interiorMarkedDiscMap a u b η₂ '' tsupport ρ ⊆ windowDomain η₂ a u b :=
    (image_mono hKD).trans hφ₂.image_ball.subset
  have hsupp : tsupport (interiorMarkedTest a u b η₂ ρ : ℂ → ℝ) ⊆ interior (η₂ '' T) := by
    unfold tsupport
    refine (closure_minimal (fun x hx => ?_) hK₂.isClosed).trans (hKU₂.trans hUint)
    by_contra hxK
    exact hx ((interiorMarkedTest_apply hG₂ ρ x).trans (openChartTestFun_eq_zero_of_notMem
      (φ := interiorMarkedDiscMap a u b η₂) (fun _ hy => hG₂.interiorMarkedDiscMap_interiorMarkedChart hy) _ hxK))
  have hcoord : ∀ x ∈ interior (η₂ '' T),
      (interiorMarkedTest a u b η₁ ρ) (f x) * ‖deriv f x‖ ^ 2 = (interiorMarkedTest a u b η₂ ρ) x := by
    intro x hx
    rw [interiorMarkedTest_apply hG₁, interiorMarkedTest_apply hG₂]
    unfold openChartTestFun
    by_cases hxU : x ∈ windowDomain η₂ a u b
    · have hfx : f x ∈ windowDomain η₁ a u b := hW ▸ mem_image_of_mem f hxU
      simp only [indicator_of_mem hfx, indicator_of_mem hxU]
      rw [hcomp x hxU]
      have hfd : DifferentiableAt ℂ f x := h4.differentiableAt (isOpen_interior.mem_nhds hx)
      have hψ₁d : DifferentiableAt ℂ (interiorMarkedChart a u b η₁) (f x) :=
        hψd₁.differentiableAt (hG₁.isOpenDiscMap.isOpen.mem_nhds hfx)
      have hd : deriv (interiorMarkedChart a u b η₂) x = deriv (interiorMarkedChart a u b η₁) (f x) * deriv f x := by
        rw [← deriv_comp x hψ₁d hfd]
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [hφ₂.isOpen.mem_nhds hxU] with y hy
        exact (hcomp y hy).symm
      rw [hd, norm_mul, mul_pow]
      ring
    · have hfx : f x ∉ windowDomain η₁ a u b := by
        rw [← hW]
        rintro ⟨y, hy, hfy⟩
        obtain rfl : y = x := h3 (hUint hy) hx hfy
        exact hxU hy
      simp only [indicator_of_notMem hfx, indicator_of_notMem hxU, zero_mul]
  have hzero : ∀ y, y ∉ f '' interior (η₂ '' T) → (interiorMarkedTest a u b η₁ ρ) y = 0 := by
    intro y hy
    rw [interiorMarkedTest_apply hG₁]
    unfold openChartTestFun
    refine indicator_of_notMem (fun hyU => hy ?_) _
    rw [← hW] at hyU
    exact image_mono hUint hyU
  have hpair := h6 _ _ hsupp hcoord hzero
  -- the change of variables `x = φ₂(w)` and `φ₁ = f ∘ φ₂`
  have hf'0 : ∀ w ∈ ball (0 : ℂ) 1, deriv f (interiorMarkedDiscMap a u b η₂ w) ≠ 0 := fun w hw =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_interior h4 h3 (hUint (hφ₂.apply_mem hw))
  have hI1 : ∫ x, Real.log ‖deriv f x‖ * (interiorMarkedTest a u b η₂ ρ) x =
      ∫ w, Real.log ‖deriv f (interiorMarkedDiscMap a u b η₂ w)‖ * ρ w := by
    simp only [interiorMarkedTest_apply hG₂]
    exact integral_mul_openChartTestFun hφ₂ (fun w hw => hG₂.interiorMarkedChart_interiorMarkedDiscMap hw) hψd₂
      (fun x => Real.log ‖deriv f x‖) ρ
  have hI3 : ∫ w, Real.log ‖deriv (interiorMarkedDiscMap a u b η₁) w‖ * ρ w =
      ∫ w, (Real.log ‖deriv f (interiorMarkedDiscMap a u b η₂ w)‖ * ρ w +
        Real.log ‖deriv (interiorMarkedDiscMap a u b η₂) w‖ * ρ w) := by
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    by_cases hw : w ∈ ball (0 : ℂ) 1
    · have hfd : DifferentiableAt ℂ f (interiorMarkedDiscMap a u b η₂ w) :=
        h4.differentiableAt (isOpen_interior.mem_nhds (hUint (hφ₂.apply_mem hw)))
      have hφd : DifferentiableAt ℂ (interiorMarkedDiscMap a u b η₂) w :=
        hφ₂.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hw)
      have hev : interiorMarkedDiscMap a u b η₁ =ᶠ[𝓝 w] f ∘ interiorMarkedDiscMap a u b η₂ := by
        filter_upwards [isOpen_ball.mem_nhds hw] with w' hw'
        exact hφeq w' hw'
      dsimp only
      rw [hev.deriv_eq, deriv_comp w hfd hφd, norm_mul,
        Real.log_mul (norm_ne_zero_iff.2 (hf'0 w hw)) (norm_ne_zero_iff.2 (hφ₂.deriv_ne_zero hw)), add_mul]
    · simp only [testFunction_eq_zero_of_notMem_ball ρ hw, mul_zero, add_zero]
  have hA : Integrable fun w => Real.log ‖deriv f (interiorMarkedDiscMap a u b η₂ w)‖ * ρ w :=
    integrable_log_norm_mul_test (g := fun w => deriv f (interiorMarkedDiscMap a u b η₂ w))
      ((h4.deriv isOpen_interior).continuousOn.comp hφ₂.continuousOn fun w hw => hUint (hφ₂.apply_mem hw))
      hf'0 ρ
  have hB : Integrable fun w => Real.log ‖deriv (interiorMarkedDiscMap a u b η₂) w‖ * ρ w :=
    integrable_log_norm_mul_test (hφ₂.differentiableOn.deriv isOpen_ball).continuousOn
      (fun w hw => hφ₂.deriv_ne_zero hw) ρ
  rw [interiorMarkedField_of_good hG₂, interiorMarkedField_of_good hG₁, hpair, hI1, hI3, integral_add hA hB]
  ring

end IsIntrinsicCurveDecoratedReembedding

/-! ### Measurability -/

theorem measurableSet_interiorWindowMark' (a u b : ℝ) (n : ℕ) :
    MeasurableSet {η : C(ℝ, ℂ) | interiorWindowMark a u b η n} := by
  have he : Measurable (fun η : C(ℝ, ℂ) => η (ratEnum n : ℝ)) := (continuous_eval_const _).measurable
  have hu : Measurable (fun η : C(ℝ, ℂ) => η u) := (continuous_eval_const u).measurable
  change MeasurableSet {η : C(ℝ, ℂ) | ((ratEnum n : ℝ) ∈ Ioo a b ∧
    η (ratEnum n : ℝ) ∈ windowDomain η a u b) ∧ η (ratEnum n : ℝ) ≠ η u}
  exact ((MeasurableSet.const _).inter (measurableSet_setOf_mem_windowDomain a u b he)).inter
    (measurableSet_eq_fun he hu).compl

theorem measurableSet_setOf_interiorWindowGood (a u b : ℝ) :
    MeasurableSet {η : C(ℝ, ℂ) | interiorWindowGood a u b η} := by
  have h : {η : C(ℝ, ℂ) | interiorWindowGood a u b η} =
      {η | HasOpenWindowDiscMap a u b η} ∩ ⋃ n, {η | interiorWindowMark a u b η n} := by
    ext η
    simp only [interiorWindowGood, mem_ofPred_eq, mem_inter_iff, mem_iUnion]
  rw [h]
  exact (measurableSet_setOf_hasOpenWindowDiscMap a u b).inter
    (MeasurableSet.iUnion fun n => measurableSet_interiorWindowMark' a u b n)

theorem measurable_interiorMarkedChart (a u b : ℝ) :
    Measurable fun p : C(ℝ, ℂ) × ℂ => interiorMarkedChart a u b p.1 p.2 :=
  ((measurable_interiorWindowRotation a u b).comp measurable_fst).mul (measurable_openWindowDiscInv a u b)

theorem measurable_interiorMarkedChart_apply (a u b : ℝ) (x : ℂ) :
    Measurable fun η : C(ℝ, ℂ) => interiorMarkedChart a u b η x := by
  have h := (measurable_interiorMarkedChart a u b).comp
    (measurable_id'.prodMk (measurable_const : Measurable fun _ : C(ℝ, ℂ) => x))
  simp only [Function.comp_def] at h
  exact h

theorem measurable_diffQuot_interiorMarkedChart (a u b : ℝ) (x : ℂ) (n : ℕ) :
    Measurable fun η : C(ℝ, ℂ) => diffQuot (interiorMarkedChart a u b η) x n :=
  measurable_const.mul
    ((measurable_interiorMarkedChart_apply a u b _).sub (measurable_interiorMarkedChart_apply a u b x))

theorem measurable_interiorMarkedDiscMap (a u b : ℝ) :
    Measurable fun p : C(ℝ, ℂ) × ℂ => interiorMarkedDiscMap a u b p.1 p.2 := by
  have hev : Measurable fun q : C(ℂ, ℂ) × ℂ => q.1 q.2 := continuous_eval.measurable
  have h := hev.comp (((measurable_interiorMarkedDiscCode a u b).comp measurable_fst).prodMk
    (measurable_discToPlane.comp measurable_snd))
  exact h

theorem measurable_diffQuot_interiorMarkedDiscMap (a u b : ℝ) (n : ℕ) :
    Measurable fun p : C(ℝ, ℂ) × ℂ => diffQuot (interiorMarkedDiscMap a u b p.1) p.2 n := by
  have h0 := measurable_interiorMarkedDiscMap a u b
  have h1 : Measurable fun p : C(ℝ, ℂ) × ℂ => interiorMarkedDiscMap a u b p.1 (p.2 + seqStep n) := by
    have h := h0.comp (measurable_fst.prodMk (measurable_snd.add_const (seqStep n)))
    simp only [Function.comp_def] at h
    exact h
  exact measurable_const.mul (h1.sub h0)

/-- The curves for which the intrinsic construction of the window succeeds and whose segment `η([a, b])` lies in the
closed disc of radius `R`. -/
def interiorGoodR (a u b : ℝ) (R : ℕ) : Set C(ℝ, ℂ) :=
  {η | interiorWindowGood a u b η} ∩ {η | ∀ t ∈ Icc a b, η t ∈ closedBall (0 : ℂ) R}

theorem measurableSet_interiorGoodR (a u b : ℝ) (R : ℕ) : MeasurableSet (interiorGoodR a u b R) := by
  refine (measurableSet_setOf_interiorWindowGood a u b).inter ?_
  have hc : IsClosed {η : C(ℝ, ℂ) | ∀ t ∈ Icc a b, η t ∈ closedBall (0 : ℂ) R} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_closedBall.preimage (continuous_eval_const t)
  exact hc.measurableSet

theorem interiorGoodR_windowDomain_subset_closedBall {a u b : ℝ} {R : ℕ} {η : C(ℝ, ℂ)} (hη : η ∈ interiorGoodR a u b R) :
    windowDomain η a u b ⊆ closedBall (0 : ℂ) R := fun x hx => by
  obtain ⟨t, ht, rfl⟩ := windowDomain_subset_image η a u b hx
  exact hη.2 t ht

/-- The curves of `interiorGoodR a u b R` whose window domain contains `x`. -/
def interiorGoodRAt (a u b : ℝ) (R : ℕ) (x : ℂ) : Set C(ℝ, ℂ) :=
  interiorGoodR a u b R ∩ {η | x ∈ windowDomain η a u b}

theorem measurableSet_interiorGoodRAt (a u b : ℝ) (R : ℕ) (x : ℂ) :
    MeasurableSet (interiorGoodRAt a u b R x) :=
  (measurableSet_interiorGoodR a u b R).inter
    (measurableSet_setOf_mem_windowDomain a u b (f := fun _ => x) measurable_const)

open Classical in
/-- The values of the transported test function are Borel functions of the curve: limits of the difference quotients
of the Borel map `η ↦ ψ_η(x)`. -/
theorem measurable_interiorMarkedTestValue (a u b : ℝ) {g : ℂ → ℝ} (hg : Continuous g) (R : ℕ) (x : ℂ) :
    Measurable fun η : C(ℝ, ℂ) => if η ∈ interiorGoodR a u b R then
      openChartTestFun (windowDomain η a u b) (interiorMarkedChart a u b η) g x else 0 := by
  have hm := measurableSet_interiorGoodRAt a u b R x
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) (η : C(ℝ, ℂ)) =>
      if η ∈ interiorGoodRAt a u b R x then
        g (interiorMarkedChart a u b η x) * ‖diffQuot (interiorMarkedChart a u b η) x n‖ ^ 2 else 0)
    (fun n => Measurable.ite hm ((hg.measurable.comp (measurable_interiorMarkedChart_apply a u b x)).mul
      ((measurable_diffQuot_interiorMarkedChart a u b x n).norm.pow_const 2)) measurable_const)
    (tendsto_pi_nhds.2 fun η => ?_)
  by_cases hη : η ∈ interiorGoodRAt a u b R x
  · have hR : η ∈ interiorGoodR a u b R := hη.1
    have hG : interiorWindowGood a u b η := hR.1
    have hxU : x ∈ windowDomain η a u b := hη.2
    have hd : DifferentiableAt ℂ (interiorMarkedChart a u b η) x :=
      hG.differentiableOn_interiorMarkedChart.differentiableAt (hG.isOpenDiscMap.isOpen.mem_nhds hxU)
    simp only [ite_eq_left hη, ite_eq_left hR]
    unfold openChartTestFun
    rw [indicator_of_mem hxU]
    exact tendsto_const_nhds.mul ((tendsto_diffQuot hd).norm.pow 2)
  · simp only [ite_eq_right hη]
    by_cases hR : η ∈ interiorGoodR a u b R
    · have hxU : x ∉ windowDomain η a u b := fun h => hη ⟨hR, h⟩
      simp only [ite_eq_left hR]
      unfold openChartTestFun
      rw [indicator_of_notMem hxU]
      exact tendsto_const_nhds
    · simp only [ite_eq_right hR]
      exact tendsto_const_nhds

open Classical in
/-- **The transported test function of the window as an element of `𝓓_{K_R}`** on the curves of
`interiorGoodR a u b R` (and `0` otherwise). -/
noncomputable def interiorMarkedTestK (a u b : ℝ) (ρ : 𝓓(unitDiscOpens, ℝ)) (R : ℕ) (η : C(ℝ, ℂ)) :
    𝓓^{⊤}_{closedBallCompacts R}(ℂ, ℝ) :=
  if hη : η ∈ interiorGoodR a u b R then
    { toFun := openChartTestFun (windowDomain η a u b) (interiorMarkedChart a u b η) ρ
      contDiff' := interiorWindowGood.contDiff_interiorMarkedTest hη.1 ρ
      zero_on_compl' := fun _ hx =>
        indicator_of_notMem (fun hxU => hx (interiorGoodR_windowDomain_subset_closedBall hη hxU)) _ }
  else 0

open Classical in
theorem interiorMarkedTestK_apply (a u b : ℝ) (ρ : 𝓓(unitDiscOpens, ℝ)) (R : ℕ) (η : C(ℝ, ℂ)) (x : ℂ) :
    interiorMarkedTestK a u b ρ R η x = if η ∈ interiorGoodR a u b R then
      openChartTestFun (windowDomain η a u b) (interiorMarkedChart a u b η) ρ x else 0 := by
  by_cases hη : η ∈ interiorGoodR a u b R
  · rw [ite_eq_left hη]
    unfold interiorMarkedTestK
    rw [dite_eq_left hη]
    rfl
  · rw [ite_eq_right hη]
    unfold interiorMarkedTestK
    rw [dite_eq_right hη]
    rfl

open Classical in
theorem measurable_interiorMarkedTestK (a u b : ℝ) (ρ : 𝓓(unitDiscOpens, ℝ)) (R : ℕ) :
    Measurable (interiorMarkedTestK a u b ρ R) := by
  refine (measurable_testK_iff (closedBallCompacts R)).2 fun x => ?_
  have heq : (fun η => interiorMarkedTestK a u b ρ R η x) = fun η => if η ∈ interiorGoodR a u b R then
      openChartTestFun (windowDomain η a u b) (interiorMarkedChart a u b η) ρ x else 0 :=
    funext fun η => interiorMarkedTestK_apply a u b ρ R η x
  rw [heq]
  exact measurable_interiorMarkedTestValue a u b ρ.contDiff.continuous R x

theorem measurable_interiorMarkedPairingK (a u b : ℝ) (ρ : 𝓓(unitDiscOpens, ℝ)) (R : ℕ) :
    Measurable fun p : LQGMetric.DistC × C(ℝ, ℂ) =>
      p.1 (testKToTestC (closedBallCompacts R) (interiorMarkedTestK a u b ρ R p.2)) :=
  (measurable_distC_apply_testK (closedBallCompacts R)).comp
    (((measurable_interiorMarkedTestK a u b ρ R).comp measurable_snd).prodMk measurable_fst)

/-- The pairs (curve, point of the open disc) for which the intrinsic construction of the window succeeds. -/
def interiorGoodBall (a u b : ℝ) : Set (C(ℝ, ℂ) × ℂ) :=
  {p | interiorWindowGood a u b p.1 ∧ p.2 ∈ ball (0 : ℂ) 1}

theorem measurableSet_interiorGoodBall (a u b : ℝ) : MeasurableSet (interiorGoodBall a u b) :=
  (measurable_fst (measurableSet_setOf_interiorWindowGood a u b)).inter (measurable_snd measurableSet_ball)

open Classical in
/-- The term `∫ log |φ'| ρ` of the intrinsic chart field, with the integrand set to `0` off `interiorGoodBall`, is a
Borel function of the curve (Fubini; the integrand is a limit of difference quotients). -/
theorem measurable_interiorMarkedLogDeriv (a u b : ℝ) (ρ : 𝓓(unitDiscOpens, ℝ)) :
    Measurable fun η : C(ℝ, ℂ) => ∫ w, (if (η, w) ∈ interiorGoodBall a u b then
      Real.log ‖deriv (interiorMarkedDiscMap a u b η) w‖ * ρ w else 0) := by
  have hj : Measurable fun p : C(ℝ, ℂ) × ℂ => if p ∈ interiorGoodBall a u b then
      Real.log ‖deriv (interiorMarkedDiscMap a u b p.1) p.2‖ * ρ p.2 else 0 := by
    refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) (p : C(ℝ, ℂ) × ℂ) =>
        if p ∈ interiorGoodBall a u b then
          Real.log ‖diffQuot (interiorMarkedDiscMap a u b p.1) p.2 n‖ * ρ p.2 else 0)
      (fun n => Measurable.ite (measurableSet_interiorGoodBall a u b)
        ((Real.measurable_log.comp (measurable_diffQuot_interiorMarkedDiscMap a u b n).norm).mul
          (ρ.contDiff.continuous.measurable.comp measurable_snd)) measurable_const)
      (tendsto_pi_nhds.2 fun p => ?_)
    by_cases hp : p ∈ interiorGoodBall a u b
    · have hG : interiorWindowGood a u b p.1 := hp.1
      have hw : p.2 ∈ ball (0 : ℂ) 1 := hp.2
      have hφ := hG.isOpenDiscMap
      have hd : DifferentiableAt ℂ (interiorMarkedDiscMap a u b p.1) p.2 :=
        hφ.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hw)
      simp only [ite_eq_left hp]
      exact (((tendsto_diffQuot hd).norm).log (norm_ne_zero_iff.2 (hφ.deriv_ne_zero hw))).mul tendsto_const_nhds
    · simp only [ite_eq_right hp]
      exact tendsto_const_nhds
  exact (hj.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

open Classical in
theorem integral_logDeriv_interiorMarkedDiscMap {a u b : ℝ} {η : C(ℝ, ℂ)} (hG : interiorWindowGood a u b η)
    (ρ : 𝓓(unitDiscOpens, ℝ)) :
    ∫ w, Real.log ‖deriv (interiorMarkedDiscMap a u b η) w‖ * ρ w =
      ∫ w, (if (η, w) ∈ interiorGoodBall a u b then Real.log ‖deriv (interiorMarkedDiscMap a u b η) w‖ * ρ w else 0) := by
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  by_cases hw : w ∈ ball (0 : ℂ) 1
  · have hp : (η, w) ∈ interiorGoodBall a u b := ⟨hG, hw⟩
    exact (ite_eq_left hp).symm
  · simp only [testFunction_eq_zero_of_notMem_ball ρ hw, mul_zero, ite_self]

open Classical in
/-- **The intrinsic chart field is measurable, tested against a test function on the disc.** -/
theorem measurable_interiorMarkedField_apply (γ a u b : ℝ) (ρ : 𝓓(unitDiscOpens, ℝ)) :
    Measurable fun p : LQGMetric.DistC × C(ℝ, ℂ) => interiorMarkedField γ a u b p ρ := by
  have hL := measurable_interiorMarkedLogDeriv a u b ρ
  refine measurable_of_tendsto_metrizable (f := fun (R : ℕ) (p : LQGMetric.DistC × C(ℝ, ℂ)) =>
      if p.2 ∈ interiorGoodR a u b R then
        p.1 (testKToTestC (closedBallCompacts R) (interiorMarkedTestK a u b ρ R p.2)) +
          MatedCRTHarmonic.MatedCRT.lqgQ γ * ∫ w, (if (p.2, w) ∈ interiorGoodBall a u b then
            Real.log ‖deriv (interiorMarkedDiscMap a u b p.2) w‖ * ρ w else 0)
      else 0)
    (fun R => Measurable.ite (measurable_snd (measurableSet_interiorGoodR a u b R))
      ((measurable_interiorMarkedPairingK a u b ρ R).add ((hL.comp measurable_snd).const_mul _)) measurable_const)
    (tendsto_pi_nhds.2 fun p => ?_)
  obtain ⟨h, η⟩ := p
  dsimp only
  by_cases hG : interiorWindowGood a u b η
  · obtain ⟨r, hr⟩ := (isCompact_Icc.image η.continuous).isBounded.subset_closedBall (0 : ℂ)
    refine tendsto_atTop_of_eventually_const (i₀ := ⌈r⌉₊) fun R hR => ?_
    have hηR : η ∈ interiorGoodR a u b R := ⟨hG, fun t ht =>
      closedBall_subset_closedBall ((Nat.le_ceil r).trans (Nat.cast_le.2 hR)) (hr (mem_image_of_mem _ ht))⟩
    have htest : testKToTestC (closedBallCompacts R) (interiorMarkedTestK a u b ρ R η) = interiorMarkedTest a u b η ρ := by
      ext x
      rw [testKToTestC_apply, interiorMarkedTestK_apply, ite_eq_left hηR, interiorMarkedTest_apply hG]
    rw [ite_eq_left hηR, interiorMarkedField_of_good hG, integral_logDeriv_interiorMarkedDiscMap hG ρ, htest]
  · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun R _ => ?_
    rw [ite_eq_right fun hR => hG hR.1, interiorMarkedField_of_not hG]

/-- **The intrinsic chart field of a window is a Borel function of (field, curve).** -/
theorem measurable_interiorMarkedField (γ a u b : ℝ) : Measurable (interiorMarkedField γ a u b) :=
  measurable_pi_iff.2 fun ρ => measurable_interiorMarkedField_apply γ a u b ρ

/-- **The intrinsic chart field is a function of the intrinsic curve-decorated surface over `T ⊇ [a, b]`.** -/
theorem measurable_intrinsicSigma_interiorMarkedField {γ : ℝ} {T : Set ℝ} {a u b : ℝ} (hJ : Icc a b ⊆ T)
    (hu : u ∈ Icc a b) : Measurable[intrinsicCurveDecoratedSurfaceSigma γ T] (interiorMarkedField γ a u b) := by
  refine measurable_intrinsicCurveDecoratedSurfaceSigma_of_forall_eq (measurable_interiorMarkedField γ a u b) ?_
  rintro ⟨h₁, η₁⟩ ⟨h₂, η₂⟩ ⟨f, hf⟩
  exact (hf.interiorMarkedField_eq hJ hu).symm

/-! ### The marked chart field is the generic chart field -/

/-- When `ψ` is an inverse chart of the window domain `U` at `η(u)` agreeing with the marked inverse chart on `U`, the
generic chart field `chartFieldPairing γ h U (η u) ψ` is the marked chart field. -/
theorem chartFieldPairing_eq_interiorMarkedField {γ a u b : ℝ} {η : C(ℝ, ℂ)} {ψ : C(ℂ, ℂ)}
    (hG : interiorWindowGood a u b η) (hψ : IsInverseChart (windowDomain η a u b) (η u) ψ)
    (heq : ∀ x ∈ windowDomain η a u b, ψ x = interiorMarkedChart a u b η x) (h : LQGMetric.DistC) :
    chartFieldPairing γ h (windowDomain η a u b) (η u) ψ = interiorMarkedField γ a u b (h, η) := by
  have hU : IsOpen (windowDomain η a u b) := isOpen_windowDomain η a u b
  have hc : IsInverseChart (windowDomain η a u b) (η u) ψ ∧ IsOpen (windowDomain η a u b) ∧
      Bornology.IsBounded (windowDomain η a u b) := ⟨hψ, hU, isBounded_windowDomain η a u b⟩
  funext ρ
  rw [interiorMarkedField_of_good hG, chartFieldPairing_eq_of_isInverseChart hc]
  have htest : chartTest hc.1 hc.2.1 hc.2.2 ρ = interiorMarkedTest a u b η ρ := by
    ext x
    rw [chartTest_apply, interiorMarkedTest_apply hG]
    unfold chartTestFun openChartTestFun
    by_cases hx : x ∈ windowDomain η a u b
    · have hd : deriv ψ x = deriv (interiorMarkedChart a u b η) x :=
        Filter.EventuallyEq.deriv_eq (by
          filter_upwards [hU.mem_nhds hx] with y hy
          exact heq y hy)
      simp only [indicator_of_mem hx, heq x hx, hd]
    · simp only [indicator_of_notMem hx]
  have hmap : ∀ w ∈ ball (0 : ℂ) 1,
      chartMap (windowDomain η a u b) ψ w = interiorMarkedDiscMap a u b η w := by
    intro w hw
    have hφU : interiorMarkedDiscMap a u b η w ∈ windowDomain η a u b := hG.isOpenDiscMap.apply_mem hw
    have hψw : ψ (interiorMarkedDiscMap a u b η w) = w := by
      rw [heq _ hφU, hG.interiorMarkedChart_interiorMarkedDiscMap hw]
    have hex : ∃ x ∈ windowDomain η a u b, ψ x = w := ⟨_, hφU, hψw⟩
    exact hψ.injOn (subset_closure (Function.invFunOn_mem hex)) (subset_closure hφU)
      ((Function.invFunOn_eq hex).trans hψw.symm)
  have hint : ∀ w, Real.log ‖deriv (chartMap (windowDomain η a u b) ψ) w‖ * ρ w =
      Real.log ‖deriv (interiorMarkedDiscMap a u b η) w‖ * ρ w := by
    intro w
    by_cases hw : w ∈ ball (0 : ℂ) 1
    · have hd : deriv (chartMap (windowDomain η a u b) ψ) w = deriv (interiorMarkedDiscMap a u b η) w :=
        Filter.EventuallyEq.deriv_eq (by
          filter_upwards [isOpen_ball.mem_nhds hw] with w' hw'
          exact hmap w' hw')
      rw [hd]
    · rw [testFunction_eq_zero_of_notMem_ball ρ hw, mul_zero, mul_zero]
  simp only [htest, integral_congr_ae (Eventually.of_forall hint)]

end MatedCRT
