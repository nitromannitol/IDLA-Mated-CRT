import MatedCRT.FirstPass.Derived.InteriorIntervalMarkedField
import MatedCRT.FirstPass.Derived.InteriorIntervalSubchart

/-!
# A Borel inverse chart of a concentric subdisk of the marked window chart

For a window `(a, u, b)` with `interiorWindowGood a u b η` let `φ = interiorMarkedDiscMap a u b η` be the marked
conformal map of the open disc onto the window domain `U` and `χ = interiorMarkedChart a u b η` its inverse. For
`0 < r < 1` the subdisk `V = φ '' ball 0 r` has the explicit inverse chart
`x ↦ s(‖χ x‖) * (χ x / r)` on `U` (`0` off `U`), where the cutoff `s` is `1` on `[0, r]`, `0` on `[(1 + r)/2, ∞)` and
linear in between (`interiorSubdiskChart`). It is continuous because `‖χ x‖ → 1` at the frontier of `U`, and it is a
Borel function of the curve (`measurable_interiorSubdiskChart`).

* `isInverseChart_interiorSubdiskChart`: it is an inverse chart of `V` at `η u`;
* `chartFieldPairing_interiorSubdiskChart`: the chart field of `V` for this chart is the marked chart field tested
  against the rescaled test function, plus `Q log r ∫ ρ` (`φ_V w = φ (r w)`, `log |φ_V'| = log r + log |φ'(r ·)|`);
* `measurable_interiorSubdiskChartField`, `measurable_intrinsicSigma_interiorSubdiskChartField`: the chart field of
  the subdisk is Borel, and measurable for the intrinsic sigma algebra over times `T ⊇ [a, b]`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric MarkovProcess
open _root_.HarmonicBalls _root_.MatedCRTHarmonic.MatedCRT
open scoped NNReal ENNReal BoundedContinuousFunction Distributions

namespace MatedCRT

/-! ### The cutoff -/

/-- The continuous cutoff `s` with `s = 1` on `(-∞, r]`, `s = 0` on `[(1 + r)/2, ∞)` and linear in between. -/
noncomputable def subdiskCutoff (r t : ℝ) : ℝ := max 0 (min 1 (((1 + r) / 2 - t) / ((1 - r) / 2)))

theorem continuous_subdiskCutoff (r : ℝ) : Continuous (subdiskCutoff r) :=
  continuous_const.max (continuous_const.min ((continuous_const.sub continuous_id).div_const _))

theorem subdiskCutoff_of_le {r t : ℝ} (hr : r < 1) (ht : t ≤ r) : subdiskCutoff r t = 1 := by
  have h0 : 0 < (1 - r) / 2 := by linarith
  have h1 : 1 ≤ ((1 + r) / 2 - t) / ((1 - r) / 2) := by
    rw [le_div_iff₀ h0]
    linarith
  unfold subdiskCutoff
  rw [min_eq_left h1, max_eq_right zero_le_one]

theorem subdiskCutoff_of_ge {r t : ℝ} (hr : r < 1) (ht : (1 + r) / 2 ≤ t) : subdiskCutoff r t = 0 := by
  have h0 : 0 < (1 - r) / 2 := by linarith
  have h1 : ((1 + r) / 2 - t) / ((1 - r) / 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) h0.le
  unfold subdiskCutoff
  rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1]

/-! ### The inverse chart of the subdisk -/

open Classical in
/-- The underlying function of the inverse chart of the subdisk: `x ↦ s(‖χ x‖) * (χ x / r)` on the window domain
`U`, and `0` off `U`, for the marked inverse chart `χ` and the cutoff `s = subdiskCutoff r`. -/
noncomputable def interiorSubdiskFun (a u b r : ℝ) (η : C(ℝ, ℂ)) (x : ℂ) : ℂ :=
  if x ∈ windowDomain η a u b then
    (subdiskCutoff r ‖interiorMarkedChart a u b η x‖ : ℂ) * (interiorMarkedChart a u b η x / (r : ℂ))
  else 0

theorem continuous_interiorSubdiskFun {a u b r : ℝ} {η : C(ℝ, ℂ)} (hG : interiorWindowGood a u b η) (hr1 : r < 1) :
    Continuous (interiorSubdiskFun a u b r η) := by
  have hφ := hG.isOpenDiscMap
  have hU : IsOpen (windowDomain η a u b) := hφ.isOpen
  have hρ : (1 + r) / 2 < 1 := by linarith
  have hKc : IsCompact (interiorMarkedDiscMap a u b η '' closedBall (0 : ℂ) ((1 + r) / 2)) :=
    (isCompact_closedBall _ _).image_of_continuousOn (hφ.continuousOn.mono (closedBall_subset_ball hρ))
  have hKU : interiorMarkedDiscMap a u b η '' closedBall (0 : ℂ) ((1 + r) / 2) ⊆ windowDomain η a u b := by
    rintro _ ⟨w, hw, rfl⟩
    exact hφ.apply_mem (closedBall_subset_ball hρ hw)
  have hzero : ∀ y, y ∉ interiorMarkedDiscMap a u b η '' closedBall (0 : ℂ) ((1 + r) / 2) →
      interiorSubdiskFun a u b r η y = 0 := by
    intro y hy
    unfold interiorSubdiskFun
    by_cases hyU : y ∈ windowDomain η a u b
    · rw [ite_eq_left hyU]
      have hge : (1 + r) / 2 ≤ ‖interiorMarkedChart a u b η y‖ := by
        by_contra hlt
        refine hy ⟨interiorMarkedChart a u b η y, ?_, hG.interiorMarkedDiscMap_interiorMarkedChart hyU⟩
        rw [mem_closedBall_zero_iff]
        exact (not_le.1 hlt).le
      rw [subdiskCutoff_of_ge hr1 hge]
      simp
    · rw [ite_eq_right hyU]
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ windowDomain η a u b
  · have hχ : ContinuousAt (interiorMarkedChart a u b η) x :=
      hG.differentiableOn_interiorMarkedChart.continuousOn.continuousAt (hU.mem_nhds hx)
    have hev : (fun y => ((subdiskCutoff r ‖interiorMarkedChart a u b η y‖ : ℝ) : ℂ) *
        (interiorMarkedChart a u b η y / (r : ℂ))) =ᶠ[𝓝 x] interiorSubdiskFun a u b r η := by
      filter_upwards [hU.mem_nhds hx] with y hy
      unfold interiorSubdiskFun
      rw [ite_eq_left hy]
    refine ContinuousAt.congr ?_ hev
    exact (Complex.continuous_ofReal.continuousAt.comp
      ((continuous_subdiskCutoff r).continuousAt.comp hχ.norm)).mul (hχ.div_const _)
  · have hxK : x ∉ interiorMarkedDiscMap a u b η '' closedBall (0 : ℂ) ((1 + r) / 2) := fun h => hx (hKU h)
    have hev : (fun _ : ℂ => (0 : ℂ)) =ᶠ[𝓝 x] interiorSubdiskFun a u b r η := by
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hxK] with y hy
      exact (hzero y hy).symm
    exact continuousAt_const.congr hev

open Classical in
/-- **The inverse chart of the subdisk `φ '' ball 0 r` of the marked window chart**, as a continuous map of `ℂ`
on the good event (`interiorWindowGood a u b η` and `r < 1`; the zero map otherwise):
`x ↦ s(‖χ x‖) * (χ x / r)` on the window domain, `0` off it. -/
noncomputable def interiorSubdiskChart (a u b r : ℝ) (η : C(ℝ, ℂ)) : C(ℂ, ℂ) :=
  if h : interiorWindowGood a u b η ∧ r < 1 then
    ⟨interiorSubdiskFun a u b r η, continuous_interiorSubdiskFun h.1 h.2⟩
  else 0

theorem interiorSubdiskChart_apply {a u b r : ℝ} {η : C(ℝ, ℂ)} (hG : interiorWindowGood a u b η) (hr1 : r < 1)
    (x : ℂ) : interiorSubdiskChart a u b r η x = interiorSubdiskFun a u b r η x := by
  unfold interiorSubdiskChart
  have hgood : interiorWindowGood a u b η ∧ r < 1 := ⟨hG, hr1⟩
  rw [dite_eq_left hgood]
  rfl

theorem interiorMarkedDiscMap_zero {a u b : ℝ} {η : C(ℝ, ℂ)} (hG : interiorWindowGood a u b η) :
    interiorMarkedDiscMap a u b η 0 = η u := by
  unfold interiorMarkedDiscMap
  rw [interiorMarkedDiscCode_comp_discToPlane, mul_zero]
  exact (isNormalizedOpenDiscMap_openWindowDiscMap hG.1).apply_zero

/-- On the image of the closed subdisk the subdisk chart is `χ / r`, in the disc coordinate `w`. -/
theorem interiorSubdiskFun_apply_image {a u b r : ℝ} {η : C(ℝ, ℂ)} (hG : interiorWindowGood a u b η)
    (hr1 : r < 1) {w : ℂ} (hw : ‖w‖ ≤ r) :
    interiorSubdiskFun a u b r η (interiorMarkedDiscMap a u b η w) = w / (r : ℂ) := by
  have hw1 : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hw.trans_lt hr1)
  unfold interiorSubdiskFun
  rw [ite_eq_left (hG.isOpenDiscMap.apply_mem hw1), hG.interiorMarkedChart_interiorMarkedDiscMap hw1,
    subdiskCutoff_of_le hr1 hw]
  simp

/-- An inverse chart of `U` at `z` is an inverse chart for every continuous map agreeing with it on `closure U`. -/
theorem IsInverseChart.congr_closure {U : Set ℂ} {z : ℂ} {ψ ψ' : C(ℂ, ℂ)} (h : IsInverseChart U z ψ)
    (he : EqOn ψ ψ' (closure U)) : IsInverseChart U z ψ' :=
  ⟨h.mem, (he (subset_closure h.mem)).symm.trans h.apply_point, h.injOn.congr he,
    h.differentiableOn.congr fun _ hx => (he (subset_closure hx)).symm,
    ((he.mono subset_closure).image_eq.symm).trans h.image_eq,
    ((he.mono frontier_subset_closure).image_eq.symm).trans h.image_frontier⟩

/-- **The subdisk chart is an inverse chart of the subdisk `φ '' ball 0 r` at `η u`.** -/
theorem isInverseChart_interiorSubdiskChart {a u b r : ℝ} {η : C(ℝ, ℂ)} (hG : interiorWindowGood a u b η)
    (hr0 : 0 < r) (hr1 : r < 1) :
    IsInverseChart (interiorMarkedDiscMap a u b η '' Metric.ball 0 r) (η u) (interiorSubdiskChart a u b r η) := by
  have hφ := hG.isOpenDiscMap
  obtain ⟨ψ₀, hψ₀, hEq⟩ := hφ.exists_inverseChart_subdisk hr0 hr1
  rw [interiorMarkedDiscMap_zero hG] at hψ₀
  refine hψ₀.congr_closure fun x hx => ?_
  have hD := hφ.isDiscMap_subdisk hr0 hr1
  rw [← hD.image_closedBall] at hx
  obtain ⟨w', hw', rfl⟩ := hx
  have hwb : (r : ℂ) * w' ∈ closedBall (0 : ℂ) r := by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact mul_le_of_le_one_right hr0.le (mem_closedBall_zero_iff.1 hw')
  have hw1 : (r : ℂ) * w' ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hwb).trans_lt hr1)
  change ψ₀ (interiorMarkedDiscMap a u b η ((r : ℂ) * w')) =
    interiorSubdiskChart a u b r η (interiorMarkedDiscMap a u b η ((r : ℂ) * w'))
  rw [hEq (mem_image_of_mem _ hwb), interiorSubdiskChart_apply hG hr1,
    interiorSubdiskFun_apply_image hG hr1 (mem_closedBall_zero_iff.1 hwb)]
  change (r : ℂ)⁻¹ * Function.invFunOn (interiorMarkedDiscMap a u b η) (ball 0 1)
    (interiorMarkedDiscMap a u b η ((r : ℂ) * w')) = _
  rw [hφ.injOn.leftInvOn_invFunOn hw1, div_eq_inv_mul]

/-! ### Measurability -/

open Classical in
/-- **The subdisk chart is a Borel function of the curve**, with values in `C(ℂ, ℂ)`. -/
theorem measurable_interiorSubdiskChart (a u b r : ℝ) : Measurable (interiorSubdiskChart a u b r) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun x => ?_
  by_cases hr : r < 1
  swap
  · have h0 : (fun η : C(ℝ, ℂ) => interiorSubdiskChart a u b r η x) = fun _ => 0 := by
      funext η
      unfold interiorSubdiskChart
      have hng : ¬(interiorWindowGood a u b η ∧ r < 1) := fun h => hr h.2
      rw [dite_eq_right hng]
      rfl
    rw [h0]
    exact measurable_const
  have hm : MeasurableSet ({η : C(ℝ, ℂ) | interiorWindowGood a u b η} ∩ {η | x ∈ windowDomain η a u b}) :=
    (measurableSet_setOf_interiorWindowGood a u b).inter
      (measurableSet_setOf_mem_windowDomain a u b (f := fun _ => x) measurable_const)
  have hχ := measurable_interiorMarkedChart_apply a u b x
  have heq : (fun η : C(ℝ, ℂ) => interiorSubdiskChart a u b r η x) = fun η =>
      if η ∈ {η : C(ℝ, ℂ) | interiorWindowGood a u b η} ∩ {η | x ∈ windowDomain η a u b} then
        (subdiskCutoff r ‖interiorMarkedChart a u b η x‖ : ℂ) * (interiorMarkedChart a u b η x / (r : ℂ))
      else 0 := by
    funext η
    by_cases hG : interiorWindowGood a u b η
    · rw [interiorSubdiskChart_apply hG hr]
      unfold interiorSubdiskFun
      by_cases hxU : x ∈ windowDomain η a u b
      · have hmem : η ∈ {η : C(ℝ, ℂ) | interiorWindowGood a u b η} ∩ {η | x ∈ windowDomain η a u b} := ⟨hG, hxU⟩
        rw [ite_eq_left hxU, ite_eq_left hmem]
      · have hmem : η ∉ {η : C(ℝ, ℂ) | interiorWindowGood a u b η} ∩ {η | x ∈ windowDomain η a u b} :=
          fun h => hxU h.2
        rw [ite_eq_right hxU, ite_eq_right hmem]
    · have hmem : η ∉ {η : C(ℝ, ℂ) | interiorWindowGood a u b η} ∩ {η | x ∈ windowDomain η a u b} :=
        fun h => hG h.1
      rw [ite_eq_right hmem]
      unfold interiorSubdiskChart
      have hng : ¬(interiorWindowGood a u b η ∧ r < 1) := fun h => hG h.1
      rw [dite_eq_right hng]
      rfl
  rw [heq]
  exact Measurable.ite hm
    ((Complex.measurable_ofReal.comp ((continuous_subdiskCutoff r).measurable.comp hχ.norm)).mul
      (hχ.div_const _)) measurable_const

/-! ### The rescaled test function -/

theorem contDiff_rescaleTestFun (r : ℝ) (ρ : 𝓓(unitDiscOpens, ℝ)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun v : ℂ => (r⁻¹) ^ 2 * ρ (v / (r : ℂ))) :=
  contDiff_const.mul (ρ.contDiff.comp (contDiff_id.div_const (r : ℂ)))

theorem tsupport_rescaleTestFun_subset {r : ℝ} (hr0 : 0 < r) (ρ : 𝓓(unitDiscOpens, ℝ)) :
    tsupport (fun v : ℂ => (r⁻¹) ^ 2 * ρ (v / (r : ℂ))) ⊆ (fun w : ℂ => (r : ℂ) * w) '' tsupport ρ := by
  have hr0' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hS : IsClosed ((fun w : ℂ => (r : ℂ) * w) '' tsupport ρ) :=
    ((ρ.hasCompactSupport : IsCompact (tsupport ρ)).image (continuous_const.mul continuous_id)).isClosed
  refine closure_minimal (fun v hv => ?_) hS
  have hv' : ρ (v / (r : ℂ)) ≠ 0 := fun h0 => hv (by simp only [h0, mul_zero])
  refine ⟨v / (r : ℂ), subset_tsupport _ hv', ?_⟩
  show (r : ℂ) * (v / r) = v
  field_simp

theorem hasCompactSupport_rescaleTestFun {r : ℝ} (hr0 : 0 < r) (ρ : 𝓓(unitDiscOpens, ℝ)) :
    HasCompactSupport (fun v : ℂ => (r⁻¹) ^ 2 * ρ (v / (r : ℂ))) :=
  IsCompact.of_isClosed_subset
    ((ρ.hasCompactSupport : IsCompact (tsupport ρ)).image (continuous_const.mul continuous_id))
    (isClosed_tsupport _) (tsupport_rescaleTestFun_subset hr0 ρ)

theorem tsupport_rescaleTestFun_subset_ball {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (ρ : 𝓓(unitDiscOpens, ℝ)) :
    tsupport (fun v : ℂ => (r⁻¹) ^ 2 * ρ (v / (r : ℂ))) ⊆ ball (0 : ℂ) 1 := by
  refine (tsupport_rescaleTestFun_subset hr0 ρ).trans ?_
  rintro _ ⟨w, hw, rfl⟩
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 (ρ.tsupport_subset hw)
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  nlinarith

open Classical in
/-- **The test function `v ↦ r⁻² ρ (v / r)` on the unit disc**, for `ρ` a test function on the unit disc and
`0 < r < 1` (`0` otherwise); its support lies in `closedBall 0 r`. -/
noncomputable def rescaleTest (r : ℝ) (ρ : 𝓓(unitDiscOpens, ℝ)) : 𝓓(unitDiscOpens, ℝ) :=
  if h : 0 < r ∧ r < 1 then
    ⟨fun v => (r⁻¹) ^ 2 * ρ (v / (r : ℂ)), contDiff_rescaleTestFun r ρ,
      hasCompactSupport_rescaleTestFun h.1 ρ, tsupport_rescaleTestFun_subset_ball h.1 h.2 ρ⟩
  else 0

theorem rescaleTest_apply {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (ρ : 𝓓(unitDiscOpens, ℝ)) (v : ℂ) :
    rescaleTest r ρ v = (r⁻¹) ^ 2 * ρ (v / (r : ℂ)) := by
  unfold rescaleTest
  have hgood : 0 < r ∧ r < 1 := ⟨hr0, hr1⟩
  rw [dite_eq_left hgood]
  rfl

/-! ### The rescaling identity -/

/-- **The chart field of the subdisk is the marked chart field of the rescaled test function, plus `Q log r ∫ ρ`**
(`ψ_V = χ / r` on `V`, `φ_V w = φ (r w)`, `|ψ_V'|² = r⁻² |χ'|²`, `log |φ_V'(w)| = log r + log |φ'(r w)|`, and the
change of variables `v = r w`). -/
theorem chartFieldPairing_interiorSubdiskChart (γ : ℝ) {a u b r : ℝ} {h : LQGMetric.DistC} {η : C(ℝ, ℂ)}
    (hG : interiorWindowGood a u b η) (hr0 : 0 < r) (hr1 : r < 1) (ρ : 𝓓(unitDiscOpens, ℝ)) :
    chartFieldPairing γ h (interiorMarkedDiscMap a u b η '' Metric.ball 0 r) (η u)
        (interiorSubdiskChart a u b r η) ρ =
      interiorMarkedField γ a u b (h, η) (rescaleTest r ρ) +
        MatedCRTHarmonic.MatedCRT.lqgQ γ * Real.log r * ∫ w, ρ w := by
  have hφ := hG.isOpenDiscMap
  have hr0' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hVU : interiorMarkedDiscMap a u b η '' ball 0 r ⊆ windowDomain η a u b := by
    rw [← hφ.image_ball]
    exact image_mono (ball_subset_ball hr1.le)
  have hVo : IsOpen (interiorMarkedDiscMap a u b η '' ball 0 r) := (hφ.isDiscMap_subdisk hr0 hr1).isOpen
  have hVb : Bornology.IsBounded (interiorMarkedDiscMap a u b η '' ball 0 r) :=
    (isBounded_windowDomain η a u b).subset hVU
  have hψ := isInverseChart_interiorSubdiskChart hG hr0 hr1
  have hc : IsInverseChart (interiorMarkedDiscMap a u b η '' ball 0 r) (η u) (interiorSubdiskChart a u b r η) ∧
      IsOpen (interiorMarkedDiscMap a u b η '' ball 0 r) ∧
      Bornology.IsBounded (interiorMarkedDiscMap a u b η '' ball 0 r) := ⟨hψ, hVo, hVb⟩
  rw [chartFieldPairing_eq_of_isInverseChart hc, interiorMarkedField_of_good hG]
  -- the subdisk chart on the subdisk
  have hψV : ∀ x ∈ interiorMarkedDiscMap a u b η '' ball 0 r,
      interiorSubdiskChart a u b r η x = interiorMarkedChart a u b η x / (r : ℂ) := by
    rintro _ ⟨w, hw, rfl⟩
    rw [interiorSubdiskChart_apply hG hr1,
      interiorSubdiskFun_apply_image hG hr1 (mem_ball_zero_iff.1 hw).le,
      hG.interiorMarkedChart_interiorMarkedDiscMap (ball_subset_ball hr1.le hw)]
  -- the transported test function
  have htest : chartTest hc.1 hc.2.1 hc.2.2 ρ = interiorMarkedTest a u b η (rescaleTest r ρ) := by
    ext x
    rw [chartTest_apply, interiorMarkedTest_apply hG]
    unfold chartTestFun openChartTestFun
    by_cases hxV : x ∈ interiorMarkedDiscMap a u b η '' ball 0 r
    · have hxU := hVU hxV
      rw [indicator_of_mem hxV, indicator_of_mem hxU, rescaleTest_apply hr0 hr1, hψV x hxV]
      have hd : deriv (interiorSubdiskChart a u b r η) x = deriv (interiorMarkedChart a u b η) x / (r : ℂ) := by
        have hev : (interiorSubdiskChart a u b r η : ℂ → ℂ) =ᶠ[𝓝 x]
            fun y => interiorMarkedChart a u b η y / (r : ℂ) := by
          filter_upwards [hVo.mem_nhds hxV] with y hy
          exact hψV y hy
        rw [hev.deriv_eq, deriv_div_const]
      rw [hd, norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      field_simp
    · rw [indicator_of_notMem hxV]
      by_cases hxU : x ∈ windowDomain η a u b
      · rw [indicator_of_mem hxU, rescaleTest_apply hr0 hr1]
        have h0 : ρ (interiorMarkedChart a u b η x / (r : ℂ)) = 0 := by
          refine testFunction_eq_zero_of_notMem_ball ρ fun hb => hxV ⟨interiorMarkedChart a u b η x, ?_,
            hG.interiorMarkedDiscMap_interiorMarkedChart hxU⟩
          rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le, div_lt_one hr0] at hb
          exact mem_ball_zero_iff.2 hb
        rw [h0]
        ring
      · rw [indicator_of_notMem hxU]
  -- the conformal map of the subdisk
  have hrw : ∀ w ∈ ball (0 : ℂ) 1, (r : ℂ) * w ∈ ball (0 : ℂ) r := by
    intro w hw
    have := mem_ball_zero_iff.1 hw
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    nlinarith
  have hmap : ∀ w ∈ ball (0 : ℂ) 1, chartMap (interiorMarkedDiscMap a u b η '' ball 0 r)
      (interiorSubdiskChart a u b r η) w = interiorMarkedDiscMap a u b η ((r : ℂ) * w) := by
    intro w hw
    have hx : interiorMarkedDiscMap a u b η ((r : ℂ) * w) ∈ interiorMarkedDiscMap a u b η '' ball 0 r :=
      mem_image_of_mem _ (hrw w hw)
    have hval : interiorSubdiskChart a u b r η (interiorMarkedDiscMap a u b η ((r : ℂ) * w)) = w := by
      rw [hψV _ hx, hG.interiorMarkedChart_interiorMarkedDiscMap (ball_subset_ball hr1.le (hrw w hw)),
        mul_div_cancel_left₀ _ hr0']
    have := hψ.chartMap_apply hx
    rwa [hval] at this
  have hball : ∀ w ∈ ball (0 : ℂ) 1, (r : ℂ) * w ∈ ball (0 : ℂ) 1 := fun w hw =>
    ball_subset_ball hr1.le (hrw w hw)
  have hderiv : ∀ w ∈ ball (0 : ℂ) 1, deriv (chartMap (interiorMarkedDiscMap a u b η '' ball 0 r)
      (interiorSubdiskChart a u b r η)) w = deriv (interiorMarkedDiscMap a u b η) ((r : ℂ) * w) * r := by
    intro w hw
    have hφd : DifferentiableAt ℂ (interiorMarkedDiscMap a u b η) ((r : ℂ) * w) :=
      hφ.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hball w hw))
    have hev : chartMap (interiorMarkedDiscMap a u b η '' ball 0 r) (interiorSubdiskChart a u b r η) =ᶠ[𝓝 w]
        fun w' => interiorMarkedDiscMap a u b η ((r : ℂ) * w') := by
      filter_upwards [isOpen_ball.mem_nhds hw] with w' hw'
      exact hmap w' hw'
    rw [hev.deriv_eq]
    have := (hφd.hasDerivAt.comp w ((hasDerivAt_id' w).const_mul (r : ℂ))).deriv
    rw [mul_one] at this
    exact this
  have hne : ∀ w ∈ ball (0 : ℂ) 1, deriv (interiorMarkedDiscMap a u b η) ((r : ℂ) * w) ≠ 0 :=
    fun w hw => hφ.deriv_ne_zero (hball w hw)
  have hlog : ∀ w ∈ ball (0 : ℂ) 1, Real.log ‖deriv (chartMap (interiorMarkedDiscMap a u b η '' ball 0 r)
      (interiorSubdiskChart a u b r η)) w‖ =
      Real.log r + Real.log ‖deriv (interiorMarkedDiscMap a u b η) ((r : ℂ) * w)‖ := by
    intro w hw
    rw [hderiv w hw, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      Real.log_mul (norm_ne_zero_iff.2 (hne w hw)) hr0.ne', add_comm]
  have hcont : ContinuousOn (fun w : ℂ => deriv (interiorMarkedDiscMap a u b η) ((r : ℂ) * w)) (ball 0 1) :=
    (hφ.differentiableOn.deriv isOpen_ball).continuousOn.comp (continuous_const.mul continuous_id).continuousOn
      hball
  have hA : Integrable fun w : ℂ => Real.log r * ρ w :=
    (ρ.continuous.integrable_of_hasCompactSupport ρ.hasCompactSupport).const_mul _
  have hB : Integrable fun w : ℂ => Real.log ‖deriv (interiorMarkedDiscMap a u b η) ((r : ℂ) * w)‖ * ρ w :=
    integrable_log_norm_mul_test (g := fun w => deriv (interiorMarkedDiscMap a u b η) ((r : ℂ) * w)) hcont hne ρ
  have hI1 : ∫ w, Real.log ‖deriv (chartMap (interiorMarkedDiscMap a u b η '' ball 0 r)
      (interiorSubdiskChart a u b r η)) w‖ * ρ w =
      Real.log r * (∫ w, ρ w) +
        ∫ w, Real.log ‖deriv (interiorMarkedDiscMap a u b η) ((r : ℂ) * w)‖ * ρ w := by
    rw [← integral_const_mul (Real.log r) (fun w : ℂ => ρ w), ← integral_add hA hB]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    dsimp only
    by_cases hw : w ∈ ball (0 : ℂ) 1
    · rw [hlog w hw, add_mul]
    · simp only [testFunction_eq_zero_of_notMem_ball ρ hw, mul_zero, add_zero]
  -- the change of variables `v = r w`
  have hI2 : ∫ w, Real.log ‖deriv (interiorMarkedDiscMap a u b η) ((r : ℂ) * w)‖ * ρ w =
      ∫ v, Real.log ‖deriv (interiorMarkedDiscMap a u b η) v‖ * (rescaleTest r ρ) v := by
    have hsm := MeasureTheory.Measure.integral_comp_smul (volume : Measure ℂ)
      (fun v : ℂ => Real.log ‖deriv (interiorMarkedDiscMap a u b η) v‖ * (rescaleTest r ρ) v) r
    have e1 : (fun x : ℂ => Real.log ‖deriv (interiorMarkedDiscMap a u b η) (r • x)‖ *
        (rescaleTest r ρ) (r • x)) = fun x : ℂ =>
        (r⁻¹) ^ 2 * (Real.log ‖deriv (interiorMarkedDiscMap a u b η) ((r : ℂ) * x)‖ * ρ x) := by
      funext x
      rw [Complex.real_smul, rescaleTest_apply hr0 hr1, mul_div_cancel_left₀ _ hr0']
      ring
    simp only [e1] at hsm
    rw [integral_const_mul, Complex.finrank_real_complex, abs_of_pos (by positivity), smul_eq_mul,
      ← inv_pow] at hsm
    exact mul_left_cancel₀ (pow_ne_zero 2 (inv_ne_zero hr0.ne')) hsm
  rw [htest, hI1, hI2]
  ring

/-! ### The chart field of the subdisk -/

open Classical in
/-- **The chart field of the subdisk `φ '' ball 0 r` of the marked window chart**, for the chart
`interiorSubdiskChart`: its pairings `ρ ↦ ⟨h, (ρ ∘ ψ_V) |ψ_V'|²⟩ + Q ∫ log |φ_V'| ρ` with the test functions on the
unit disc on the good event, `0` otherwise. -/
noncomputable def interiorSubdiskChartField (γ a u b r : ℝ) (p : LQGMetric.DistC × C(ℝ, ℂ)) :
    𝓓(unitDiscOpens, ℝ) → ℝ :=
  if interiorWindowGood a u b p.2 then
    chartFieldPairing γ p.1 (interiorMarkedDiscMap a u b p.2 '' Metric.ball 0 r) (p.2 u)
      (interiorSubdiskChart a u b r p.2)
  else 0

open Classical in
theorem interiorSubdiskChartField_apply {γ a u b r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (p : LQGMetric.DistC × C(ℝ, ℂ)) (ρ : 𝓓(unitDiscOpens, ℝ)) :
    interiorSubdiskChartField γ a u b r p ρ = if interiorWindowGood a u b p.2 then
      interiorMarkedField γ a u b p (rescaleTest r ρ) +
        MatedCRTHarmonic.MatedCRT.lqgQ γ * Real.log r * ∫ w, ρ w else 0 := by
  unfold interiorSubdiskChartField
  by_cases hG : interiorWindowGood a u b p.2
  · rw [ite_eq_left hG, ite_eq_left hG]
    exact chartFieldPairing_interiorSubdiskChart γ hG hr0 hr1 ρ
  · rw [ite_eq_right hG, ite_eq_right hG]
    rfl

open Classical in
/-- **The chart field of the subdisk is a Borel function of (field, curve).** -/
theorem measurable_interiorSubdiskChartField (γ a u b : ℝ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Measurable (interiorSubdiskChartField γ a u b r) := by
  refine measurable_pi_iff.2 fun ρ => ?_
  have heq : (fun p : LQGMetric.DistC × C(ℝ, ℂ) => interiorSubdiskChartField γ a u b r p ρ) = fun p =>
      if interiorWindowGood a u b p.2 then interiorMarkedField γ a u b p (rescaleTest r ρ) +
        MatedCRTHarmonic.MatedCRT.lqgQ γ * Real.log r * ∫ w, ρ w else 0 :=
    funext fun p => interiorSubdiskChartField_apply hr0 hr1 p ρ
  rw [heq]
  exact Measurable.ite (measurable_snd (measurableSet_setOf_interiorWindowGood a u b))
    ((measurable_interiorMarkedField_apply γ a u b (rescaleTest r ρ)).add_const _) measurable_const

open Classical in
/-- **The chart field of the subdisk is a function of the intrinsic curve-decorated surface** over times `T ⊇ [a, b]`. -/
theorem measurable_intrinsicSigma_interiorSubdiskChartField {γ : ℝ} {T : Set ℝ} {a u b r : ℝ} (hJ : Icc a b ⊆ T)
    (hu : u ∈ Icc a b) (hr0 : 0 < r) (hr1 : r < 1) :
    Measurable[intrinsicCurveDecoratedSurfaceSigma γ T] (interiorSubdiskChartField γ a u b r) := by
  refine measurable_intrinsicCurveDecoratedSurfaceSigma_of_forall_eq (measurable_interiorSubdiskChartField γ a u b hr0
    hr1) ?_
  rintro ⟨h₁, η₁⟩ ⟨h₂, η₂⟩ ⟨f, hf⟩
  funext ρ
  rw [interiorSubdiskChartField_apply hr0 hr1, interiorSubdiskChartField_apply hr0 hr1]
  dsimp only
  by_cases hG₁ : interiorWindowGood a u b η₁
  · have hG₂ := (hf.interiorWindowGood_iff hJ hu).1 hG₁
    rw [ite_eq_left hG₁, ite_eq_left hG₂, congrFun (hf.interiorMarkedField_eq hJ hu) (rescaleTest r ρ)]
  · have hG₂ : ¬interiorWindowGood a u b η₂ := fun h => hG₁ ((hf.interiorWindowGood_iff hJ hu).2 h)
    rw [ite_eq_right hG₁, ite_eq_right hG₂]

end MatedCRT
