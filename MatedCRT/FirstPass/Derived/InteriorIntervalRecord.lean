import MatedCRT.FirstPass.Derived.WindowInteriorIntervalInput
import MatedCRT.FirstPass.Derived.LQGMeasureChartInvariance

/-!
# Time intervals recorded by an interior mesh observation

The rational flags recover the entire open set of visit times, including the
retention test for cells whose endpoints need not be rational.
-/

set_option autoImplicit false

open Filter MeasureTheory Set Topology
open scoped ENNReal Topology

namespace MatedCRT

/-- A closed real interval fits inside an interval flagged by the mesh observation. -/
def InteriorMeshCode.covers (C : InteriorMeshCode) (x y : ℝ) : Prop :=
  ∃ pq : ℚ × ℚ, (pq.1 : ℝ) < x ∧ y < (pq.2 : ℝ) ∧ C.1 pq = true

/-- The interval test is measurable in the mesh observation. -/
theorem measurableSet_interiorMeshCode_covers (x y : ℝ) :
    MeasurableSet {C : InteriorMeshCode | C.covers x y} := by
  classical
  have h : {C : InteriorMeshCode | C.covers x y} =
      ⋃ pq : ℚ × ℚ, {C : InteriorMeshCode |
        (pq.1 : ℝ) < x ∧ y < (pq.2 : ℝ) ∧ C.1 pq = true} := by
    ext C
    simp [InteriorMeshCode.covers]
  rw [h]
  refine MeasurableSet.iUnion fun pq => ?_
  by_cases hp : (pq.1 : ℝ) < x ∧ y < (pq.2 : ℝ)
  · simp only [hp.1, hp.2, true_and]
    exact measurableSet_eq_fun ((measurable_pi_apply pq).comp measurable_fst) measurable_const
  · have hEmpty : {C : InteriorMeshCode |
        (pq.1 : ℝ) < x ∧ y < (pq.2 : ℝ) ∧ C.1 pq = true} = ∅ := by
      ext C
      simp only [mem_ofPred_eq, notMem_empty, iff_false]
      exact fun hC => hp ⟨hC.1, hC.2.1⟩
    rw [hEmpty]
    exact MeasurableSet.empty

/-- For a good window the mesh flags determine containment of every closed real interval. -/
theorem interiorIntervalObs_covers_iff {a u b ε x y : ℝ} {η : C(ℝ, ℂ)}
    {m : ℤ → ℤ → ℕ} (hgood : interiorWindowGood a u b η) (hxy : x ≤ y) :
    (interiorIntervalObs a u b ε η m).covers x y ↔
      Icc x y ⊆ interiorWindowTimes a u b η := by
  classical
  let O := interiorWindowTimes a u b η
  have hopen : IsOpen O := isOpen_Ioo.inter ((isOpen_windowDomain η a u b).preimage η.continuous)
  have hflags : ∀ pq : ℚ × ℚ, (interiorIntervalObs a u b ε η m).1 pq = true ↔
      (pq.1 : ℝ) < (pq.2 : ℝ) ∧ Icc (pq.1 : ℝ) (pq.2 : ℝ) ⊆ O := by
    intro pq
    simp [interiorIntervalObs, hgood, O]
  constructor
  · rintro ⟨pq, hp, hq, hflag⟩
    exact (Icc_subset_Icc hp.le hq.le).trans ((hflags pq).mp hflag).2
  · intro hI
    have hxO : x ∈ O := hI ⟨le_rfl, hxy⟩
    have hyO : y ∈ O := hI ⟨hxy, le_rfl⟩
    obtain ⟨l, r, ⟨hl, hr⟩, hleft⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp (hopen.mem_nhds hxO)
    obtain ⟨s, t, ⟨hs, ht⟩, hright⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp (hopen.mem_nhds hyO)
    obtain ⟨p, hlp, hpx⟩ := exists_rat_btwn hl
    obtain ⟨q, hyq, hqt⟩ := exists_rat_btwn ht
    refine ⟨(p, q), hpx, hyq, (hflags (p, q)).mpr
      ⟨hpx.trans_le (hxy.trans hyq.le), ?_⟩⟩
    intro z hz
    by_cases hzx : z < x
    · exact hleft ⟨hlp.trans_le hz.1, hzx.trans hr⟩
    by_cases hyz : y < z
    · exact hright ⟨hs.trans hyz, hz.2.trans_lt hqt⟩
    exact hI ⟨le_of_not_gt hzx, le_of_not_gt hyz⟩

/-- The record determines the open set of all visit times. -/
theorem interiorIntervalObs_covers_self_iff {a u b ε t : ℝ} {η : C(ℝ, ℂ)}
    {m : ℤ → ℤ → ℕ} (hgood : interiorWindowGood a u b η) :
    (interiorIntervalObs a u b ε η m).covers t t ↔
      t ∈ interiorWindowTimes a u b η := by
  rw [interiorIntervalObs_covers_iff hgood le_rfl, Icc_self, singleton_subset_iff]


/-- The first rational in the enumeration at distance less than `1 / (n + 1)` from `t`. -/
private noncomputable def intervalApproxRat (n : ℕ) (t : ℝ) : ℚ :=
  ratEnum (sInf {k : ℕ | dist (ratEnum k : ℝ) t < 1 / ((n : ℝ) + 1)})

private theorem tendsto_intervalApproxRat (t : ℝ) :
    Tendsto (fun n => (intervalApproxRat n t : ℝ)) atTop (𝓝 t) := by
  have hbound (n : ℕ) : dist (intervalApproxRat n t : ℝ) t < 1 / ((n : ℝ) + 1) := by
    let d : ℝ := 1 / ((n : ℝ) + 1)
    have hd : 0 < d := by dsimp [d]; positivity
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show t - d < t + d by linarith)
    obtain ⟨k, rfl⟩ := ratEnum_surjective q
    have hex : ∃ j : ℕ, j ∈ {k : ℕ | dist (ratEnum k : ℝ) t < d} := by
      refine ⟨k, ?_⟩
      change dist (ratEnum k : ℝ) t < d
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    exact Nat.sInf_mem hex
  refine Metric.tendsto_nhds.2 fun d hd => ?_
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hd]
    with n hn
  exact (hbound n).trans hn

/-- Recover the observed chart coordinate at a real visit time by rational approximation. -/
noncomputable def InteriorMeshCode.eval (C : InteriorMeshCode) (t : ℝ) : ℂ :=
  limUnder atTop fun n => C.2.1 (intervalApproxRat n t)

/-- The recovered chart coordinate is jointly measurable in the record and the time. -/
theorem measurable_interiorMeshCode_eval :
    Measurable fun q : InteriorMeshCode × ℝ => q.1.eval q.2 := by
  refine (StronglyMeasurable.limUnder (l := atTop) fun n => ?_).measurable
  have h : Measurable (fun q : InteriorMeshCode × ℝ => q.1.2.1 (intervalApproxRat n q.2)) := by
    refine measurable_comp_sInf_index
      (E := fun (q : InteriorMeshCode × ℝ) k => dist (ratEnum k : ℝ) q.2 < 1 / ((n : ℝ) + 1))
      (f := fun k q => q.1.2.1 (ratEnum k)) ?_ ?_
    · intro k
      exact measurableSet_lt (measurable_const.dist measurable_snd) measurable_const
    · intro k
      exact (measurable_pi_apply (ratEnum k)).comp (measurable_fst.comp
        (measurable_snd.comp measurable_fst))
  exact h.stronglyMeasurable

/-- The open inverse is continuous on its window component. -/
theorem continuousOn_openWindowDiscInv {a u b : ℝ} {η : C(ℝ, ℂ)}
    (h : HasOpenWindowDiscMap a u b η) :
    ContinuousOn (openWindowDiscInv a u b η) (windowDomain η a u b) := by
  have hφ := (isNormalizedOpenDiscMap_openWindowDiscMap h).isOpenDiscMap
  have hc := LQGMeasureChart.Invariance.continuousOn_invFunOn Metric.isOpen_ball
    hφ.differentiableOn hφ.injOn
  rw [hφ.image_ball] at hc
  refine hc.congr fun x hx => ?_
  rw [← hφ.image_ball] at hx
  obtain ⟨w, hw, rfl⟩ := hx
  exact (openWindowDiscInv_openWindowDiscMap h hw).trans
    ((hφ.injOn.leftInvOn_invFunOn hw).symm)

open Classical in
/-- At each visit the recovered coordinate is the normalized inverse chart of the actual curve. -/
theorem interiorIntervalObs_eval_of_mem_times {a u b ε t : ℝ} {η : C(ℝ, ℂ)}
    {m : ℤ → ℤ → ℕ} (hgood : interiorWindowGood a u b η)
    (ht : t ∈ interiorWindowTimes a u b η) :
    (interiorIntervalObs a u b ε η m).eval t =
      unitRotation (openWindowDiscInv a u b η (η (ratEnum (Nat.find hgood.2) : ℝ))) *
        openWindowDiscInv a u b η (η t) := by
  classical
  let O := interiorWindowTimes a u b η
  let ψ := openWindowDiscInv a u b η
  let rot := unitRotation (ψ (η (ratEnum (Nat.find hgood.2) : ℝ)))
  have hψ := continuousOn_openWindowDiscInv hgood.1
  have hopen : IsOpen O := isOpen_Ioo.inter ((isOpen_windowDomain η a u b).preimage η.continuous)
  have hpath : ContinuousWithinAt (fun s => rot * ψ (η s)) O t :=
    (continuousOn_const.mul (hψ.comp η.continuous.continuousOn (fun _ hs => hs.2))) t ht
  have hrat := tendsto_intervalApproxRat t
  have hmem : ∀ᶠ n in atTop, (intervalApproxRat n t : ℝ) ∈ O :=
    hrat.eventually (hopen.mem_nhds ht)
  have hwithin : Tendsto (fun n => (intervalApproxRat n t : ℝ)) atTop (𝓝[O] t) :=
    tendsto_nhdsWithin_iff.2 ⟨hrat, hmem⟩
  have hlim := hpath.tendsto.comp hwithin
  apply Tendsto.limUnder_eq
  refine hlim.congr' ?_
  filter_upwards [hmem] with n hn
  simp [interiorIntervalObs, hgood, rot, ψ, O, hn]


/-- The recovered path is continuous on all the recorded visit times. -/
theorem continuousOn_interiorIntervalObs_eval {a u b ε : ℝ} {η : C(ℝ, ℂ)}
    {m : ℤ → ℤ → ℕ} (hgood : interiorWindowGood a u b η) :
    ContinuousOn (interiorIntervalObs a u b ε η m).eval (interiorWindowTimes a u b η) := by
  classical
  let ψ := openWindowDiscInv a u b η
  let rot := unitRotation (ψ (η (ratEnum (Nat.find hgood.2) : ℝ)))
  have hpath : ContinuousOn (fun t => rot * ψ (η t)) (interiorWindowTimes a u b η) :=
    continuousOn_const.mul ((continuousOn_openWindowDiscInv hgood.1).comp
      η.continuous.continuousOn (fun _ h => h.2))
  exact hpath.congr fun _ ht => interiorIntervalObs_eval_of_mem_times hgood ht

/-- Membership in the recorded open time set is jointly measurable. -/
theorem measurableSet_interiorMeshCode_visit :
    MeasurableSet {q : InteriorMeshCode × ℝ | q.1.covers q.2 q.2} := by
  have h : {q : InteriorMeshCode × ℝ | q.1.covers q.2 q.2} =
      ⋃ pq : ℚ × ℚ, {q : InteriorMeshCode × ℝ |
        (pq.1 : ℝ) < q.2 ∧ q.2 < (pq.2 : ℝ) ∧ q.1.1 pq = true} := by
    ext q
    simp [InteriorMeshCode.covers]
  rw [h]
  exact MeasurableSet.iUnion fun pq =>
    (measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_lt measurable_snd measurable_const).inter
        (measurableSet_eq_fun
          ((measurable_pi_apply pq).comp (measurable_fst.comp measurable_fst)) measurable_const))

/-- The charted area recorded by a mesh observation uses all its visit times. -/
noncomputable def InteriorMeshCode.visitMeasure (C : InteriorMeshCode) : Measure ℂ :=
  Measure.map C.eval ((volume : Measure ℝ).restrict {t | C.covers t t})

/-- The charted area is a measurable function of the record. -/
theorem measurable_interiorMeshCode_visitMeasure :
    Measurable InteriorMeshCode.visitMeasure := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  let A : Set (InteriorMeshCode × ℝ) := {q | q.1.eval q.2 ∈ s ∧ q.1.covers q.2 q.2}
  have hA : MeasurableSet A :=
    (measurable_interiorMeshCode_eval hs).inter measurableSet_interiorMeshCode_visit
  have hsection (C : InteriorMeshCode) : Measurable C.eval :=
    measurable_interiorMeshCode_eval.comp measurable_prodMk_left
  have hmeasure (C : InteriorMeshCode) :
      C.visitMeasure s = ∫⁻ t : ℝ, A.indicator (fun _ => (1 : ℝ≥0∞)) (C, t) := by
    rw [InteriorMeshCode.visitMeasure, Measure.map_apply (hsection C) hs,
      Measure.restrict_apply (hsection C hs)]
    have h : C.eval ⁻¹' s ∩ {t | C.covers t t} = Prod.mk C ⁻¹' A := rfl
    rw [h, ← lintegral_indicator_one (measurable_prodMk_left hA)]
    rfl
  simp_rw [hmeasure]
  exact (measurable_const.indicator hA).lintegral_prod_right'

open Classical in
/-- The recorded measure equals the pushforward of time over the actual visits. -/
theorem interiorIntervalObs_visitMeasure_eq {a u b ε : ℝ} {η : C(ℝ, ℂ)}
    {m : ℤ → ℤ → ℕ} (hgood : interiorWindowGood a u b η) :
    (interiorIntervalObs a u b ε η m).visitMeasure =
      Measure.map (fun t =>
        unitRotation (openWindowDiscInv a u b η (η (ratEnum (Nat.find hgood.2) : ℝ))) *
          openWindowDiscInv a u b η (η t))
        ((volume : Measure ℝ).restrict (interiorWindowTimes a u b η)) := by
  have h : {t | (interiorIntervalObs a u b ε η m).covers t t} =
      interiorWindowTimes a u b η :=
    Set.ext fun _ => interiorIntervalObs_covers_self_iff hgood
  unfold InteriorMeshCode.visitMeasure
  rw [h]
  apply Measure.map_congr
  have hopen : IsOpen (interiorWindowTimes a u b η) :=
    isOpen_Ioo.inter ((isOpen_windowDomain η a u b).preimage η.continuous)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) hopen.measurableSet] with t ht
  exact interiorIntervalObs_eval_of_mem_times hgood ht


end MatedCRT
