import LatticeProb.Bonanno.QuantumZipper.Proofs.Section5.TVLocal
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Total variation for maps that are local with high probability

An elementary fact of measure theory used in the proof of the law clause of Gwynne–Miller–Sheffield
(arXiv:1705.11161, Lemma A.4). If a measurable map `Φ` agrees with `φ ∘ π` on an event `{π ∈ S}`, then the total
variation distance between two laws of `Φ` is at most twice the one between the corresponding laws of `π`, plus the
probability of `{π ∉ S}` under the second law (Levin–Peres–Wilmer, *Markov Chains and Mixing Times*, §4.1). Laws
are compared in total variation, `QuantumZipper.TV.tvDist` (valued in `ℝ≥0∞`).

## Main statements

* `ZeroConeLaw.tvDist_map_le_of_eq_comp`: the bound above for a fixed pair of laws.
* `ZeroConeLaw.tendsto_tvDist_map_of_local`: if for every `ε > 0` the map `Φ` factors through a map `π` off an event
  of limit probability at most `ε`, and the laws of `π` converge in total variation, then the laws of `Φ` converge
  in total variation.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MatedCRT.ZeroConeLaw

open QuantumZipper.TV (tvDist)

/-- **Total variation of a map that factors through another map on an event.** If `Φ = φ ∘ π` on `{π ∈ S}`, then
`d_TV(μ ∘ Φ⁻¹, ν ∘ Φ⁻¹) ≤ 2 d_TV(μ ∘ π⁻¹, ν ∘ π⁻¹) + ν(π ∉ S)`: for a measurable `E`, the events
`{π ∈ S, φ ∘ π ∈ E}` and `{π ∉ S}` are `π`-preimages and enclose `{Φ ∈ E}` (Levin–Peres–Wilmer, *Markov Chains and
Mixing Times*, §4.1). -/
theorem tvDist_map_le_of_eq_comp {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ ν : Measure α} {Φ : α → β} (hΦ : Measurable Φ) {π : α → γ} {φ : γ → β} {S : Set γ}
    (hπ : Measurable π) (hφ : Measurable φ) (hS : MeasurableSet S) (h : ∀ x, π x ∈ S → Φ x = φ (π x)) :
    tvDist (μ.map Φ) (ν.map Φ) ≤ tvDist (μ.map π) (ν.map π) + tvDist (μ.map π) (ν.map π) + ν (π ⁻¹' Sᶜ) := by
  obtain ⟨T, hT⟩ : ∃ T, tvDist (μ.map π) (ν.map π) = T := ⟨_, rfl⟩
  -- the two halves of the distance between the laws of `π`, on `π`-preimages
  have h1 : ∀ s, MeasurableSet s → μ (π ⁻¹' s) ≤ T + ν (π ⁻¹' s) := by
    intro s hs
    have := QuantumZipper.TV.le_tvDist (μ := μ.map π) (ν := ν.map π) hs
    rwa [Measure.map_apply hπ hs, Measure.map_apply hπ hs, hT, tsub_le_iff_right] at this
  have h2 : ∀ s, MeasurableSet s → ν (π ⁻¹' s) ≤ T + μ (π ⁻¹' s) := by
    intro s hs
    have := QuantumZipper.TV.le_tvDist' (μ := μ.map π) (ν := ν.map π) hs
    rwa [Measure.map_apply hπ hs, Measure.map_apply hπ hs, hT, tsub_le_iff_right] at this
  -- `{π ∈ S, φ ∘ π ∈ E} ⊆ {Φ ∈ E} ⊆ {π ∈ S, φ ∘ π ∈ E} ∪ {π ∉ S}`
  have hsub : ∀ E : Set β, Φ ⁻¹' E ⊆ π ⁻¹' (S ∩ φ ⁻¹' E) ∪ π ⁻¹' Sᶜ := by
    intro E x hx
    by_cases hxS : π x ∈ S
    · refine Or.inl ⟨hxS, ?_⟩
      show φ (π x) ∈ E
      rw [← h x hxS]
      exact hx
    · exact Or.inr hxS
  have hsup : ∀ E : Set β, π ⁻¹' (S ∩ φ ⁻¹' E) ⊆ Φ ⁻¹' E := by
    rintro E x ⟨hxS, hxE⟩
    show Φ x ∈ E
    rw [h x hxS]
    exact hxE
  rw [hT]
  refine iSup_le fun E => iSup_le fun hE => sup_le ?_ ?_
  all_goals
    rw [Measure.map_apply hΦ hE, Measure.map_apply hΦ hE, tsub_le_iff_right]
  · calc μ (Φ ⁻¹' E) ≤ μ (π ⁻¹' (S ∩ φ ⁻¹' E)) + μ (π ⁻¹' Sᶜ) :=
          (measure_mono (μ := μ) (hsub E)).trans (measure_union_le (μ := μ) _ _)
      _ ≤ (T + ν (π ⁻¹' (S ∩ φ ⁻¹' E))) + (T + ν (π ⁻¹' Sᶜ)) :=
          add_le_add (h1 _ (hS.inter (hφ hE))) (h1 _ hS.compl)
      _ ≤ (T + ν (Φ ⁻¹' E)) + (T + ν (π ⁻¹' Sᶜ)) :=
          add_le_add (add_le_add le_rfl (measure_mono (μ := ν) (hsup E))) le_rfl
      _ = T + T + ν (π ⁻¹' Sᶜ) + ν (Φ ⁻¹' E) := by ring
  · calc ν (Φ ⁻¹' E) ≤ ν (π ⁻¹' (S ∩ φ ⁻¹' E)) + ν (π ⁻¹' Sᶜ) :=
          (measure_mono (μ := ν) (hsub E)).trans (measure_union_le (μ := ν) _ _)
      _ ≤ (T + μ (π ⁻¹' (S ∩ φ ⁻¹' E))) + ν (π ⁻¹' Sᶜ) :=
          add_le_add (h2 _ (hS.inter (hφ hE))) le_rfl
      _ ≤ (T + μ (Φ ⁻¹' E)) + ν (π ⁻¹' Sᶜ) :=
          add_le_add (add_le_add le_rfl (measure_mono (μ := μ) (hsup E))) le_rfl
      _ = T + ν (π ⁻¹' Sᶜ) + μ (Φ ⁻¹' E) := by ring
      _ ≤ T + T + ν (π ⁻¹' Sᶜ) + μ (Φ ⁻¹' E) :=
          add_le_add (add_le_add le_self_add le_rfl) le_rfl

/-- **Total variation for maps that are local with high probability.** Let `μ A` (A → ∞) and `μ∞` be probability laws
on `α`, and `Φ : α → β`. Suppose that for every `ε > 0` there are an index `R`, a "local" map `π R : α → γ R`, a
measurable `φ : γ R → β` and a measurable event `S ⊆ γ R` such that `Φ = φ ∘ π R` on `π R ⁻¹' S`, the event fails with
`μ∞`-probability at most `ε`, and the laws of `π R` converge in total variation. Then the laws of `Φ` converge in total
variation.

Elementary (Levin–Peres–Wilmer, *Markov Chains and Mixing Times*, §4.1): by `tvDist_map_le_of_eq_comp` the distance
between the laws of `Φ` is at most `2 d_TV(μ A ∘ π⁻¹, μ∞ ∘ π⁻¹) + ε`, whose limit superior is at most `ε`. -/
theorem tendsto_tvDist_map_of_local {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {ι : Type*} {l : Filter ι}
    {μ : ι → Measure α} [∀ i, IsProbabilityMeasure (μ i)] {«μ∞» : Measure α} [IsProbabilityMeasure «μ∞»]
    {Φ : α → β} (hΦ : Measurable Φ)
    (hloc : ∀ ε : ℝ≥0∞, 0 < ε → ∃ (γ : Type*) (_ : MeasurableSpace γ) (π : α → γ) (φ : γ → β) (S : Set γ),
      Measurable π ∧ Measurable φ ∧ MeasurableSet S ∧ (∀ x, π x ∈ S → Φ x = φ (π x)) ∧ «μ∞» (π ⁻¹' Sᶜ) ≤ ε ∧
      Tendsto (fun i => tvDist ((μ i).map π) («μ∞».map π)) l (𝓝 0)) :
    Tendsto (fun i => tvDist ((μ i).map Φ) («μ∞».map Φ)) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top
  obtain ⟨γ, _, π, φ, S, hπ, hφ, hS, hΦS, hSc, hT⟩ := hloc (ε / 3) hε3
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hT (ε / 3) hε3] with i hi
  exact ((tvDist_map_le_of_eq_comp (μ := μ i) (ν := «μ∞») hΦ hπ hφ hS hΦS).trans
    (add_le_add (add_le_add hi hi) hSc)).trans_eq (ENNReal.add_thirds ε)

end MatedCRT.ZeroConeLaw
