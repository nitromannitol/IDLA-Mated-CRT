import MatedCRT.FirstPass.Derived.HN9OfJointChartLaws
import MatedCRT.FirstPass.Derived.BG20FrozenWindowLawComparisonGood
import MatedCRT.FirstPass.Derived.WindowInteriorIntervalInput
import MatedCRT.FirstPass.Derived.ConeConfigReconstructionMeet
import MatedCRT.FirstPass.Derived.CellInballDisjoint
import MatedCRT.FirstPass.Derived.ReversibilityPairingDiscrete

/-!
# Joint limits for interior interval experiments

A subsequential joint limit of the field, auxiliary data, curve and walk laws can be chosen
with the prescribed limit of the field, auxiliary data and walk laws as an exact marginal.
The environmental marginal and the admissible speed property are preserved on this extension.
For a cell meeting a compact set with a suitable buffer in an interior component, the interval
record contains its entire multiplicity row, including the edges used to exit the compact set.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open _root_.MatedCRTHarmonic.MatedCRT
open scoped NNReal ENNReal BoundedContinuousFunction
open MatedCRT.FirstPass.Derived (LQGData)

namespace MatedCRT

/-- Every visit to a window component occurs strictly between its endpoint times. -/
theorem ae_windowDomain_preimage_subset_Ioo {𝒮 : SpaceFillingSLEModel} {γ : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {S : MatedCRTEnv Ω} (hS : S.IsValid 𝒮 γ)
    {η' : Ω → C(ℝ, ℂ)} (hae : ∀ᵐ ω ∂S.P, ⇑(η' ω) = S.η ω) (a u b : ℝ) :
    ∀ᵐ ω ∂S.P, ∀ t, η' ω t ∈ windowDomain (η' ω) a u b → t ∈ Ioo a b := by
  filter_upwards [FrozenPath.ae_windowDomain_preimage_subset hS hae a u b] with ω hclosed
  intro t ht
  have hopen : IsOpen ((η' ω) ⁻¹' windowDomain (η' ω) a u b) :=
    (isOpen_windowDomain _ _ _ _).preimage (η' ω).continuous
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen t ht
  have hleft : η' ω (t - r / 2) ∈ windowDomain (η' ω) a u b := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith)
  have hright : η' ω (t + r / 2) ∈ windowDomain (η' ω) a u b := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith)
  have hl := hclosed (t - r / 2) hleft
  have hu := hclosed (t + r / 2) hright
  exact ⟨by linarith [hl.1], by linarith [hu.2]⟩

/-- A cell entirely contained in the component is retained by its interior time record. -/
theorem ae_cell_interval_subset_interiorWindowTimes {𝒮 : SpaceFillingSLEModel} {γ : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {S : MatedCRTEnv Ω} (hS : S.IsValid 𝒮 γ)
    {η' : Ω → C(ℝ, ℂ)} (hae : ∀ᵐ ω ∂S.P, ⇑(η' ω) = S.η ω) (a u b : ℝ) :
    ∀ᵐ ω ∂S.P, ∀ ε : ℝ, ∀ k : ℤ,
      cell ε (η' ω) k ⊆ windowDomain (η' ω) a u b →
      Icc (ε * ((k : ℝ) - 1)) (ε * k) ⊆ interiorWindowTimes a u b (η' ω) := by
  filter_upwards [ae_windowDomain_preimage_subset_Ioo hS hae a u b] with ω hpre
  intro ε k hcell t ht
  have hdomain : η' ω t ∈ windowDomain (η' ω) a u b := hcell ⟨t, ht, rfl⟩
  exact ⟨hpre t hdomain, hdomain⟩

/-- If the cells near a compact set are small compared with its buffer in an open component,
the cell meeting the compact set and every cell joined to it lie in that component. -/
theorem cellSideMult_cells_subset_of_buffer {ε δ : ℝ} {η : ℝ → ℂ} (hη : Continuous η)
    {K U : Set ℂ} (hδ : 0 < δ) (hbuffer : thickening (2 * δ) K ⊆ U)
    (hsmall : ∀ j : ℤ, (cell ε η j ∩ thickening δ K).Nonempty →
      diam (cell ε η j) < δ) {j : ℤ} (hj : (cell ε η j ∩ K).Nonempty) :
    cell ε η j ⊆ U ∧ ∀ k : ℤ, cellSideMult ε η j k ≠ 0 → cell ε η k ⊆ U := by
  obtain ⟨x, hxj, hxK⟩ := hj
  have hdiamj : diam (cell ε η j) < δ :=
    hsmall j ⟨x, hxj, self_subset_thickening hδ K hxK⟩
  have hjnear : cell ε η j ⊆ thickening δ K := by
    intro y hy
    exact mem_thickening_iff.2 ⟨x, hxK,
      (dist_le_diam_of_mem (isBounded_cell hη j) hy hxj).trans_lt hdiamj⟩
  have hjU : cell ε η j ⊆ U := fun y hy => hbuffer (mem_thickening_iff.2
    ⟨x, hxK, by
      have hd := (dist_le_diam_of_mem (isBounded_cell hη j) hy hxj).trans_lt hdiamj
      linarith⟩)
  refine ⟨hjU, fun k hk => ?_⟩
  obtain ⟨y, hyj, hyk⟩ := cellSideMult_ne_zero_inter_nonempty hk
  have hdiamk : diam (cell ε η k) < δ := hsmall k ⟨y, hyk, hjnear hyj⟩
  intro z hz
  apply hbuffer
  refine mem_thickening_iff.2 ⟨x, hxK, ?_⟩
  have h1 := (dist_le_diam_of_mem (isBounded_cell hη k) hz hyk).trans_lt hdiamk
  have h2 := (dist_le_diam_of_mem (isBounded_cell hη j) hyj hxj).trans_lt hdiamj
  linarith [dist_triangle z y x]

/-- The recorded multiplicity agrees with the original multiplicity on retained cells. -/
theorem interiorIntervalObs_mult_of_retained {a u b ε : ℝ} {η : C(ℝ, ℂ)}
    {m : ℤ → ℤ → ℕ} (hgood : interiorWindowGood a u b η) {j k : ℤ}
    (hj : Icc (ε * ((j : ℝ) - 1)) (ε * j) ⊆ interiorWindowTimes a u b η)
    (hk : Icc (ε * ((k : ℝ) - 1)) (ε * k) ⊆ interiorWindowTimes a u b η) :
    (interiorIntervalObs a u b ε η m).2.2 j k = m j k := by
  classical
  simp [interiorIntervalObs, hgood, hj, hk]

/-- If a retained cell and all of its neighbours are retained, its entire recorded row agrees
with the original row, including entries for cells outside the record. -/
theorem interiorIntervalObs_row_of_retained_neighbours {a u b ε : ℝ} {η : C(ℝ, ℂ)}
    {m : ℤ → ℤ → ℕ} (hgood : interiorWindowGood a u b η) {j : ℤ}
    (hj : Icc (ε * ((j : ℝ) - 1)) (ε * j) ⊆ interiorWindowTimes a u b η)
    (hneighbours : ∀ k, m j k ≠ 0 →
      Icc (ε * ((k : ℝ) - 1)) (ε * k) ⊆ interiorWindowTimes a u b η) :
    ∀ k, (interiorIntervalObs a u b ε η m).2.2 j k = m j k := by
  classical
  intro k
  by_cases hk : m j k = 0
  · simp [interiorIntervalObs, hgood, hj, hk]
  · exact interiorIntervalObs_mult_of_retained hgood hj (hneighbours k hk)

/-- The complete transition multiplicity row of a cell meeting a compact set is recorded once
the cell and its neighbours fit in the component. -/
theorem interiorIntervalObs_row_of_buffer {a u b ε δ : ℝ} {η : C(ℝ, ℂ)}
    {m : ℤ → ℤ → ℕ} (hgood : interiorWindowGood a u b η)
    (hpre : ∀ t, η t ∈ windowDomain η a u b → t ∈ Ioo a b)
    (hm : m = cellSideMult ε η) {K : Set ℂ} (hδ : 0 < δ)
    (hbuffer : thickening (2 * δ) K ⊆ windowDomain η a u b)
    (hsmall : ∀ j : ℤ, (cell ε η j ∩ thickening δ K).Nonempty →
      diam (cell ε η j) < δ) {j : ℤ} (hj : (cell ε η j ∩ K).Nonempty) :
    ∀ k, (interiorIntervalObs a u b ε η m).2.2 j k = m j k := by
  have hcells := cellSideMult_cells_subset_of_buffer η.continuous hδ hbuffer hsmall hj
  have hret : ∀ k, cell ε η k ⊆ windowDomain η a u b →
      Icc (ε * ((k : ℝ) - 1)) (ε * k) ⊆ interiorWindowTimes a u b η := by
    intro k hcell t ht
    have htU : η t ∈ windowDomain η a u b := hcell ⟨t, ht, rfl⟩
    exact ⟨hpre t htU, htU⟩
  apply interiorIntervalObs_row_of_retained_neighbours hgood (hret j hcells.1)
  intro k hk
  apply hret k
  apply hcells.2 k
  simpa only [← hm] using hk

/-- The compact-buffer row comparison under the local maximum-cell-diameter bound. -/
theorem interiorIntervalObs_row_of_maxCellDiam {a u b ε δ R d : ℝ} {η : C(ℝ, ℂ)}
    {m : ℤ → ℤ → ℕ} (hgood : interiorWindowGood a u b η)
    (hpre : ∀ t, η t ∈ windowDomain η a u b → t ∈ Ioo a b)
    (hm : m = cellSideMult ε η) {K : Set ℂ} (hδ : 0 < δ)
    (hbuffer : thickening (2 * δ) K ⊆ windowDomain η a u b)
    (hball : thickening δ K ⊆ ball (0 : ℂ) (R + 1))
    (hd0 : 0 ≤ d) (hdδ : d < δ)
    (hD : FirstPass.Derived.maxCellDiam ε η R ≤ ENNReal.ofReal d)
    {j : ℤ} (hj : (cell ε η j ∩ K).Nonempty) :
    ∀ k, (interiorIntervalObs a u b ε η m).2.2 j k = m j k := by
  apply interiorIntervalObs_row_of_buffer hgood hpre hm hδ hbuffer ?_ hj
  intro k hk
  obtain ⟨z, hzk, hz⟩ := hk
  have hdiam := (le_iSup₂ (f := fun k (_ : (cell ε η k ∩ ball (0 : ℂ) (R + 1)).Nonempty) =>
    ENNReal.ofReal (diam (cell ε η k))) k ⟨z, hzk, hball hz⟩).trans hD
  exact ((ENNReal.ofReal_le_ofReal_iff hd0).1 hdiam).trans_lt hdδ

/-- Extend a limiting walk-law sample by the curve, preserving both its given marginal and the
joint law of the field coordinates, auxiliary data and curve. -/
theorem exists_interiorInterval_jointLimit {𝒮 : SpaceFillingSLEModel} {γ : ℝ}
    {Ω : Type} [MeasurableSpace Ω] (S : MatedCRTEnv Ω) (hS : S.IsValid 𝒮 γ)
    (η' : Ω → C(ℝ, ℂ)) (hη : Measurable η')
    (hηae : ∀ᵐ ω ∂S.P, ⇑(η' ω) = S.η ω)
    (H : Ω → LQGMetric.DistC) (hH : Measurable H)
    (E : Ω → LQGData) (hE : Measurable E)
    (ε : ℕ → ℝ) (hε0 : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    (ν' : Measure (((LQGMetric.CoordJ → ℝ) × LQGData) × PathLawFamily))
    [IsProbabilityMeasure ν']
    (hconv : ∀ f : (((LQGMetric.CoordJ → ℝ) × LQGData) × PathLawFamily) →ᵇ ℝ,
      Tendsto (fun n => ∫ ω, f ((LQGMetric.pairJ ⊤ (H ω), E ω),
        interpWalkLaw S η' (ε n) ω) ∂S.P) atTop (𝓝 (∫ p, f p ∂ν')))
    (hspeed : ∀ᵐ p ∂ν', ∃ c : ℝ≥0, c ≠ 0 ∧
      ∀ z, p.2 z = LatticeProb.timeScalePathKernel c (lbmPathLawField γ p.1.1) z) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (ε ∘ φ) atTop (𝓝 0) ∧
      ∃ ν₂ : Measure JointSample, IsProbabilityMeasure ν₂ ∧
      (∀ f : JointSample →ᵇ ℝ,
        Tendsto (fun n => ∫ ω, f (((LQGMetric.pairJ ⊤ (H ω), E ω), η' ω),
          interpWalkLaw S η' (ε (φ n)) ω) ∂S.P) atTop (𝓝 (∫ q, f q ∂ν₂))) ∧
      ν₂.map (fun q => (q.1.1, q.2)) = ν' ∧
      ν₂.map Prod.fst = S.P.map (fun ω => ((LQGMetric.pairJ ⊤ (H ω), E ω), η' ω)) ∧
      (∀ᵐ q ∂ν₂, ∃ c : ℝ≥0, c ≠ 0 ∧
        ∀ z, q.2 z = LatticeProb.timeScalePathKernel c (lbmPathLawField γ q.1.1.1) z) := by
  have := hS.isProbabilityMeasure
  have : PolishSpace C(ℝ, ℂ) := LatticeProb.polishSpace_continuousMap ℝ ℂ
  have hDm : Measurable fun ω => (LQGMetric.pairJ ⊤ (H ω), E ω) :=
    (measurable_pairJ_top.comp hH).prodMk hE
  obtain ⟨φ, hφ, ν₂, hν₂, hlim, hmap⟩ :=
    exists_subseq_tendsto_integral_prod_of_tendsto_integral hDm hη
      (fun n => aemeasurable_interpWalkLaw hS hη hηae (hε0 n)) hconv
  have := hν₂
  have hpr : Measurable fun q : JointSample => (q.1.1, q.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hspeed₂ : ∀ᵐ q ∂ν₂, ∃ c : ℝ≥0, c ≠ 0 ∧
      ∀ z, q.2 z = LatticeProb.timeScalePathKernel c (lbmPathLawField γ q.1.1.1) z := by
    rw [← hmap] at hspeed
    exact ae_of_ae_map hpr.aemeasurable hspeed
  have hdata : Measurable fun ω => ((LQGMetric.pairJ ⊤ (H ω), E ω), η' ω) := hDm.prodMk hη
  have henv := FirstPass.Derived.map_fst_eq_map_of_tendsto_integral hdata hlim
  exact ⟨φ, hφ, hε.comp hφ.tendsto_atTop, ν₂, hν₂, hlim, hmap, henv, hspeed₂⟩

end MatedCRT
