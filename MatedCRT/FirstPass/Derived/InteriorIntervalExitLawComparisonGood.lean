import MatedCRT.FirstPass.Derived.InteriorIntervalExitLawComparisonDet
import MatedCRT.FirstPass.Derived.MaxCellDiamTendsto

/-!
# A measurable buffer event for the interior test disc

For the closed test disc of radius `r` in the chart of a good window, a buffer consists of integers `R`, `q` such that
the chart image of a slightly larger closed disc lies in `B̄_R` and contains the `2 / (q + 1)`-thickening of the chart
image of the test disc. The existence of a buffer for every good window and the Borel measurability of the set of
curves with a given buffer are proved here; together with the maximal cell diameter this gives a measurable event, on
which the deterministic comparison of the exit laws holds and which almost surely holds for all small mesh sizes.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace MatedCRT

/-- The plane image of the closed disc of radius `r` of the disc chart. -/
def interiorInnerSet (r : ℝ) : Set ℂ := discToPlane '' closedBall 0 r

/-- The plane image of the closed disc of radius `(1 + r) / 2` of the disc chart. -/
def interiorOuterSet (r : ℝ) : Set ℂ := discToPlane '' closedBall 0 ((1 + r) / 2)

theorem isCompact_interiorInnerSet {r : ℝ} (hr1 : r < 1) : IsCompact (interiorInnerSet r) :=
  (isCompact_closedBall (0 : ℂ) r).image_of_continuousOn
    (continuousOn_discToPlane.mono (closedBall_subset_ball (by simpa using hr1)))

theorem isCompact_interiorOuterSet {r : ℝ} (hr1 : r < 1) : IsCompact (interiorOuterSet r) :=
  (isCompact_closedBall (0 : ℂ) ((1 + r) / 2)).image_of_continuousOn
    (continuousOn_discToPlane.mono (closedBall_subset_ball (by simpa using (by linarith : (1 + r) / 2 < 1))))

theorem interiorInnerSet_nonempty {r : ℝ} (hr : 0 < r) : (interiorInnerSet r).Nonempty :=
  ⟨discToPlane 0, 0, mem_closedBall_self hr.le, rfl⟩

theorem interiorOuterSet_nonempty {r : ℝ} (hr : 0 < r) : (interiorOuterSet r).Nonempty :=
  ⟨discToPlane 0, 0, mem_closedBall_self (by linarith), rfl⟩

/-- A buffer of level `(R, q)` for the chart `Φ` of the window: `Φ` maps the outer set into `B̄_R` and the
`2 / (q + 1)`-thickening of the image of the inner set lies in the image of the outer set. -/
def InteriorBuffer (r : ℝ) (R q : ℕ) (Φ : C(ℂ, ℂ)) : Prop :=
  (∀ w ∈ interiorOuterSet r, ‖Φ w‖ ≤ R) ∧
    thickening (2 / ((q : ℝ) + 1)) (Φ '' interiorInnerSet r) ⊆ Φ '' interiorOuterSet r

theorem measurableSet_interiorBuffer {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (R q : ℕ) :
    MeasurableSet {Φ : C(ℂ, ℂ) | InteriorBuffer r R q Φ} := by
  have hc : (0 : ℝ) < 2 / ((q : ℝ) + 1) := by positivity
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℂ
  have h1 : MeasurableSet {Φ : C(ℂ, ℂ) | ∀ w ∈ interiorOuterSet r, ‖Φ w‖ ≤ R} := by
    have : IsClosed {Φ : C(ℂ, ℂ) | ∀ w ∈ interiorOuterSet r, ‖Φ w‖ ≤ R} := by
      have : {Φ : C(ℂ, ℂ) | ∀ w ∈ interiorOuterSet r, ‖Φ w‖ ≤ R} =
          ⋂ w ∈ interiorOuterSet r, {Φ : C(ℂ, ℂ) | ‖Φ w‖ ≤ R} := by
        ext Φ
        simp
      rw [this]
      exact isClosed_biInter fun w _ => isClosed_le ((continuous_eval_const w).norm) continuous_const
    exact this.measurableSet
  have h2 : MeasurableSet {Φ : C(ℂ, ℂ) | thickening (2 / ((q : ℝ) + 1)) (Φ '' interiorInnerSet r) ⊆
      Φ '' interiorOuterSet r} := by
    have heq : {Φ : C(ℂ, ℂ) | thickening (2 / ((q : ℝ) + 1)) (Φ '' interiorInnerSet r) ⊆
        Φ '' interiorOuterSet r} = ⋂ z ∈ D, {Φ : C(ℂ, ℂ) |
          ¬ infDist z (Φ '' interiorInnerSet r) < 2 / ((q : ℝ) + 1) ∨
            infDist z (Φ '' interiorOuterSet r) = 0} := by
      ext Φ
      have hne1 : (Φ '' interiorInnerSet r).Nonempty := (interiorInnerSet_nonempty hr).image Φ
      have hne2 : (Φ '' interiorOuterSet r).Nonempty := (interiorOuterSet_nonempty hr).image Φ
      have hcl : IsClosed (Φ '' interiorOuterSet r) :=
        ((isCompact_interiorOuterSet hr1).image Φ.continuous).isClosed
      simp only [mem_ofPred_eq, mem_iInter]
      constructor
      · intro h z _
        by_cases hz : infDist z (Φ '' interiorInnerSet r) < 2 / ((q : ℝ) + 1)
        · right
          exact (hcl.mem_iff_infDist_zero hne2).1
            (h ((mem_thickening_iff_infDist_lt hne1).2 hz))
        · left
          exact hz
      · intro h z hz
        have hopen : IsOpen (thickening (2 / ((q : ℝ) + 1)) (Φ '' interiorInnerSet r)) := isOpen_thickening
        have hcls := Dense.open_subset_closure_inter hDd hopen hz
        refine closure_minimal ?_ hcl hcls
        rintro y ⟨hy, hyD⟩
        refine (hcl.mem_iff_infDist_zero hne2).2 ?_
        rcases h y hyD with h' | h'
        · exact absurd ((mem_thickening_iff_infDist_lt hne1).1 hy) h'
        · exact h'
    rw [heq]
    refine MeasurableSet.biInter hDc fun z _ => ?_
    have hf := (continuous_infDist_image (isCompact_interiorInnerSet hr1)
      (interiorInnerSet_nonempty hr) z).measurable
    have hg := (continuous_infDist_image (isCompact_interiorOuterSet hr1)
      (interiorOuterSet_nonempty hr) z).measurable
    exact (measurableSet_lt hf measurable_const).compl.union (measurableSet_eq_fun hg measurable_const)
  exact h1.inter h2

/-- The set of curves whose window chart code has a buffer of level `(R, q)`. -/
theorem measurableSet_setOf_interiorBuffer (a u b : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (R q : ℕ) :
    MeasurableSet {η : C(ℝ, ℂ) | InteriorBuffer r R q (openWindowDiscCode a u b η)} :=
  (measurable_openWindowDiscCode a u b) (measurableSet_interiorBuffer hr hr1 R q)

/-- Every good window has a buffer of some level. -/
theorem exists_interiorBuffer {a u b r : ℝ} {η : C(ℝ, ℂ)} (hgood : interiorWindowGood a u b η)
    (hr : 0 < r) (hr1 : r < 1) : ∃ R q : ℕ, InteriorBuffer r R q (openWindowDiscCode a u b η) := by
  set Φ := openWindowDiscCode a u b η with hΦ
  set ρ : ℝ := (1 + r) / 2 with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  have hdisc := (isNormalizedOpenDiscMap_openWindowDiscMap hgood.1).isOpenDiscMap
  have hsub := hdisc.isDiscMap_subdisk hρ0 hρ1
  have hO : IsOpen ((Φ ∘ discToPlane) '' ball 0 ρ) := hsub.isOpen
  have hK : IsCompact (Φ '' interiorInnerSet r) := (isCompact_interiorInnerSet hr1).image Φ.continuous
  have hKO : Φ '' interiorInnerSet r ⊆ (Φ ∘ discToPlane) '' ball 0 ρ := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, mem_ball_zero_iff.2 (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hw) (by rw [hρ]; linarith)), rfl⟩
  obtain ⟨c, hc, hthick⟩ := hK.exists_thickening_subset_open hO hKO
  have hOB : (Φ ∘ discToPlane) '' ball 0 ρ ⊆ Φ '' interiorOuterSet r := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨discToPlane w, ⟨w, ball_subset_closedBall hw, rfl⟩, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ∀ w ∈ interiorOuterSet r, ‖Φ w‖ ≤ R := by
    obtain ⟨M, hM⟩ := ((isCompact_interiorOuterSet hr1).image Φ.continuous).isBounded.subset_closedBall 0
    obtain ⟨R, hR⟩ := exists_nat_ge M
    exact ⟨R, fun w hw => (mem_closedBall_zero_iff.1 (hM ⟨w, hw, rfl⟩)).trans hR⟩
  obtain ⟨q, hq⟩ := exists_nat_gt (2 / c)
  refine ⟨R, q, hR, ?_⟩
  refine (thickening_mono ?_ _).trans (hthick.trans hOB)
  have hq' : 2 / c < (q : ℝ) + 1 := by linarith
  rw [div_lt_iff₀ hc] at hq'
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **The deterministic hypotheses of the exit law comparison from a buffer and small cells.** -/
theorem exists_buffer_of_interiorBuffer {a u b r ε : ℝ} {η : C(ℝ, ℂ)} (hgood : interiorWindowGood a u b η)
    {R q : ℕ} (hbuf : InteriorBuffer r R q (openWindowDiscCode a u b η))
    (hdiam : FirstPass.Derived.maxCellDiam ε η R ≤ ENNReal.ofReal (1 / (2 * ((q : ℝ) + 1)))) :
    ∃ (K : Set ℂ) (δ : ℝ), 0 < δ ∧ interiorMarkedDiscMap a u b η '' ball 0 r ⊆ K ∧
      thickening (2 * δ) K ⊆ windowDomain η a u b ∧
      ∀ j : ℤ, (cell ε η j ∩ thickening δ K).Nonempty → diam (cell ε η j) < δ := by
  set Φ := openWindowDiscCode a u b η with hΦ
  have hq : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  refine ⟨Φ '' interiorInnerSet r, 1 / ((q : ℝ) + 1), by positivity, ?_, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    have hc : ‖(interiorWindowRotation a u b η)⁻¹‖ = 1 := norm_inv_unitRotation _
    refine ⟨discToPlane ((interiorWindowRotation a u b η)⁻¹ * w),
      ⟨(interiorWindowRotation a u b η)⁻¹ * w, ?_, rfl⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_mul, hc, one_mul]
      exact (mem_ball_zero_iff.1 hw).le
    · exact (interiorMarkedDiscCode_comp_discToPlane a u b η w).symm
  · have h2 : 2 * (1 / ((q : ℝ) + 1)) = 2 / ((q : ℝ) + 1) := by field_simp
    rw [h2]
    refine hbuf.2.trans ?_
    rw [← range_openWindowDiscCode hgood.1]
    exact image_subset_range _ _
  · intro j hj
    obtain ⟨z, hzc, hzt⟩ := hj
    have hz2 : z ∈ thickening (2 * (1 / ((q : ℝ) + 1))) (Φ '' interiorInnerSet r) :=
      thickening_mono (by nlinarith [one_div_pos.2 hq]) _ hzt
    have h2 : 2 * (1 / ((q : ℝ) + 1)) = 2 / ((q : ℝ) + 1) := by field_simp
    rw [h2] at hz2
    obtain ⟨w', hw, hwz⟩ := hbuf.2 hz2
    have hball : z ∈ ball (0 : ℂ) (R + 1) := by
      rw [mem_ball_zero_iff, ← hwz]
      exact lt_of_le_of_lt (hbuf.1 _ hw) (by linarith)
    have hdj := (le_iSup₂ (f := fun k (_ : (cell ε η k ∩ ball (0 : ℂ) (R + 1)).Nonempty) =>
      ENNReal.ofReal (diam (cell ε η k))) j ⟨z, hzc, hball⟩).trans hdiam
    refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hdj).trans_lt ?_
    rw [one_div_lt_one_div (by positivity) hq]
    linarith

/-- At the mesh size `ε`, a buffer of some level together with a bound of the cell diameters near the buffer. -/
def InteriorGoodMesh (a u b r ε : ℝ) (η : C(ℝ, ℂ)) : Prop :=
  ∃ R q : ℕ, InteriorBuffer r R q (openWindowDiscCode a u b η) ∧
    FirstPass.Derived.maxCellDiam ε η R ≤ ENNReal.ofReal (1 / (2 * ((q : ℝ) + 1)))

theorem measurableSet_interiorGoodMesh (a u b : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (ε : ℝ) :
    MeasurableSet {η : C(ℝ, ℂ) | InteriorGoodMesh a u b r ε η} := by
  have heq : {η : C(ℝ, ℂ) | InteriorGoodMesh a u b r ε η} =
      ⋃ R : ℕ, ⋃ q : ℕ, ({η : C(ℝ, ℂ) | InteriorBuffer r R q (openWindowDiscCode a u b η)} ∩
        {η : C(ℝ, ℂ) | ENNReal.ofReal (1 / (2 * ((q : ℝ) + 1))) <
          FirstPass.Derived.maxCellDiam ε η R}ᶜ) := by
    ext η
    simp only [InteriorGoodMesh, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_compl_iff, not_lt]
  rw [heq]
  refine MeasurableSet.iUnion fun R => MeasurableSet.iUnion fun q => ?_
  exact (measurableSet_setOf_interiorBuffer a u b hr hr1 R q).inter
    (FirstPass.Derived.isOpen_setOf_ofReal_lt_maxCellDiam ε R (by positivity)).measurableSet.compl

/-- For a good window and a proper curve, the buffer event holds for all small mesh sizes. -/
theorem eventually_interiorGoodMesh {a u b r : ℝ} {η : C(ℝ, ℂ)} (hgood : interiorWindowGood a u b η)
    (hr : 0 < r) (hr1 : r < 1) (hprop : Tendsto (⇑η) (cocompact ℝ) (cocompact ℂ)) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) : ∀ᶠ n in atTop, InteriorGoodMesh a u b r (ε n) η := by
  obtain ⟨R, q, hbuf⟩ := exists_interiorBuffer hgood hr hr1
  obtain ⟨δ, hδ, hdiam⟩ := FirstPass.Derived.exists_maxCellDiam_le η.continuous hprop R
    (a := 1 / (2 * ((q : ℝ) + 1))) (by positivity)
  filter_upwards [hε.eventually (gt_mem_nhds hδ)] with n hn
  exact ⟨R, q, hbuf, hdiam _ hn⟩

end MatedCRT
