import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawLocalTV
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA1Exterior

/-!
# Locality with high probability along a sequence of certificates

Two elementary steps used in the proof of the law clause of Gwynne–Miller–Sheffield (arXiv:1705.11161, Lemma A.4),
where an observable of a field is a function of the restriction of the field to the ball `B_{k+3}(0)` off an event
whose probability tends to `0` as `k → ∞`.

## Main statements

* `ZeroConeLaw.tendsto_tvDist_map_of_local_seq`: if a measurable map `Φ` agrees, on an event `G` of full measure
  for all the laws, with `φ k ∘ π k` on `{π k ∈ S k}`, if almost surely under the limit law the point lies in
  `{π k ∈ S k}` for all large `k`, and if for each `k` the laws of `π k` converge in total variation, then the laws
  of `Φ` converge in total variation.
* `ZeroConeLaw.massRadius_eq_massRadius_restrict`: a positive mass radius of the restriction of a measure to a set
  `W` that contains the ball it looks at is the mass radius of the measure.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace MatedCRT.ZeroConeLaw

open QuantumZipper.TV (tvDist)

/-- If almost every point lies in `E k` for all large `k`, the measure of the complement of `E k` tends to `0`. -/
theorem tendsto_measure_compl_of_ae_eventually {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {E : ℕ → Set α} (hE : ∀ k, MeasurableSet (E k)) (h : ∀ᵐ x ∂μ, ∀ᶠ k in atTop, x ∈ E k) :
    Tendsto (fun k => μ (E k)ᶜ) atTop (𝓝 0) := by
  set F : ℕ → Set α := fun n => ⋂ k, ⋂ (_ : n ≤ k), E k with hFdef
  have hF : ∀ n, MeasurableSet (F n) := fun n => MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => hE k
  have hanti : Antitone fun n => (F n)ᶜ := by
    intro n n' hnn'
    refine compl_subset_compl.2 fun x hx => ?_
    simp only [hFdef, mem_iInter] at hx ⊢
    exact fun k hk => hx k (hnn'.trans hk)
  have hlim := tendsto_measure_iInter_atTop (μ := μ) (fun n => (hF n).compl.nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  have h0 : μ (⋂ n, (F n)ᶜ) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 h)
    simp only [mem_iInter, mem_compl_iff] at hx
    show ¬ ∀ᶠ k in atTop, x ∈ E k
    intro hev
    obtain ⟨n, hn⟩ := eventually_atTop.1 hev
    exact hx n (mem_iInter₂.2 hn)
  have hlim' : Tendsto (fun n => μ (F n)ᶜ) atTop (𝓝 0) := by
    have h1 := hlim
    simp only [Function.comp_def] at h1
    rwa [h0] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim' (fun _ => zero_le) fun k => ?_
  refine measure_mono (compl_subset_compl.2 fun x hx => ?_)
  exact mem_iInter₂.1 hx k le_rfl

/-- **Total variation of a map that is local with high probability, along a sequence of certificates.** Let `G` be
an event of full measure for all the laws, and for each `k` let `Φ = φ k ∘ π k` on `G ∩ {π k ∈ S k}`. If almost surely
under the limit law the point lies in `{π k ∈ S k}` for all large `k`, and for each `k` the laws of `π k` converge
in total variation, then the laws of `Φ` converge in total variation. -/
theorem tendsto_tvDist_map_of_local_seq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {ι : Type*}
    {l : Filter ι} {μ : ι → Measure α} [∀ i, IsProbabilityMeasure (μ i)] {«μ∞» : Measure α}
    [IsProbabilityMeasure «μ∞»] {Φ : α → β} (hΦ : Measurable Φ) {G : Set α} (hG : MeasurableSet G)
    (hμG : ∀ i, μ i Gᶜ = 0) (hμlimG : «μ∞» Gᶜ = 0) {E : ℕ → Type*} [∀ k, MeasurableSpace (E k)]
    {π : ∀ k, α → E k} {φ : ∀ k, E k → β} {S : ∀ k, Set (E k)} (hπ : ∀ k, Measurable (π k))
    (hφ : ∀ k, Measurable (φ k)) (hS : ∀ k, MeasurableSet (S k))
    (hΦS : ∀ k, ∀ x ∈ G, π k x ∈ S k → Φ x = φ k (π k x))
    (hev : ∀ᵐ x ∂«μ∞», ∀ᶠ k in atTop, π k x ∈ S k)
    (hT : ∀ k, Tendsto (fun i => tvDist ((μ i).map (π k)) («μ∞».map (π k))) l (𝓝 0)) :
    Tendsto (fun i => tvDist ((μ i).map Φ) («μ∞».map Φ)) l (𝓝 0) := by
  classical
  -- the modified maps, equal to `Φ` on `G`
  have hmod : ∀ k, Measurable (G.piecewise Φ (φ k ∘ π k)) := fun k =>
    Measurable.piecewise hG hΦ ((hφ k).comp (hπ k))
  have hmodS : ∀ k x, π k x ∈ S k → G.piecewise Φ (φ k ∘ π k) x = φ k (π k x) := by
    intro k x hx
    by_cases hxG : x ∈ G
    · rw [Set.piecewise_eq_of_mem _ _ _ hxG]
      exact hΦS k x hxG hx
    · rw [Set.piecewise_eq_of_notMem _ _ _ hxG]
      rfl
  have hae : ∀ (ν : Measure α), ν Gᶜ = 0 → ∀ k, ν.map Φ = ν.map (G.piecewise Φ (φ k ∘ π k)) := by
    intro ν hν k
    refine Measure.map_congr ?_
    have hG' : ∀ᵐ x ∂ν, x ∈ G := ae_iff.2 hν
    filter_upwards [hG'] with x hx
    rw [Set.piecewise_eq_of_mem _ _ _ hx]
  -- the event `{π k ∉ S k}` has small limit probability for large `k`
  have hsmall := tendsto_measure_compl_of_ae_eventually (μ := «μ∞») (E := fun k => π k ⁻¹' S k)
    (fun k => hπ k (hS k)) hev
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top
  obtain ⟨k, hk⟩ := (ENNReal.tendsto_nhds_zero.1 hsmall (ε / 3) hε3).exists
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (hT k) (ε / 3) hε3] with i hi
  rw [hae (μ i) (hμG i) k, hae «μ∞» hμlimG k]
  have hk' : «μ∞» (π k ⁻¹' (S k)ᶜ) ≤ ε / 3 := by
    rw [preimage_compl]
    exact hk
  exact ((tvDist_map_le_of_eq_comp (μ := μ i) (ν := «μ∞») (hmod k) (hπ k) (hφ k) (hS k) (hmodS k)).trans
    (add_le_add (add_le_add hi hi) hk')).trans_eq (ENNReal.add_thirds ε)

/-- Restricting the measure can only increase a positive mass radius. -/
theorem massRadius_le_massRadius_restrict {ν : Measure ℂ} {W : Set ℂ} {s : ℝ} {z : ℂ}
    (hpos : 0 < ZeroConeRoot.massRadius (ν.restrict W) s z) :
    ZeroConeRoot.massRadius ν s z ≤ ZeroConeRoot.massRadius (ν.restrict W) s z := by
  unfold ZeroConeRoot.massRadius at hpos ⊢
  have hne : {r : ℝ | 0 < r ∧ ENNReal.ofReal s < (ν.restrict W) (Metric.ball z r)}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Real.sInf_empty] at hpos
    exact lt_irrefl _ hpos
  exact csInf_le_csInf ⟨0, fun _ hr => hr.1.le⟩ hne fun r hr =>
    ⟨hr.1, hr.2.trans_le (Measure.le_iff'.1 Measure.restrict_le_self _)⟩

/-- **The mass radius read from a restriction**: if the mass radius of the restriction of `ν` to `W` at `z` is
positive and below `R`, and `B_R(z) ⊆ W`, it is the mass radius of `ν`. -/
theorem massRadius_eq_massRadius_restrict {ν : Measure ℂ} {W : Set ℂ} {s : ℝ} {z : ℂ} {R : ℝ}
    (hball : Metric.ball z R ⊆ W) (hpos : 0 < ZeroConeRoot.massRadius (ν.restrict W) s z)
    (hlt : ZeroConeRoot.massRadius (ν.restrict W) s z < R) :
    ZeroConeRoot.massRadius ν s z = ZeroConeRoot.massRadius (ν.restrict W) s z :=
  (MatedCRT.massRadius_restrict_eq hball ((massRadius_le_massRadius_restrict hpos).trans_lt hlt)).symm

end MatedCRT.ZeroConeLaw
