import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# A variable dominating rescaled copies of a positive variable is infinite

`ae_eq_top_of_forall_mul_le`: if, for every `n`, a random variable `F` with values in `[0, ∞]` almost surely dominates
`(n + 1) G' n`, where `G' n` has the law of `G`, and `G > 0` almost surely, then `F = ∞` almost surely. This is the
last step of the proof that the area measure of the `0`-quantum cone has infinite total mass
(`zeroConeInfiniteMass_holds`).
-/

open MeasureTheory Filter Set
open scoped ENNReal

namespace MatedCRT

/-- **A random variable dominating rescaled copies of a positive variable is infinite.** If for every `n` the
variable `F` dominates `(n + 1) G' n` almost surely, where `G' n` has the law of `G`, and `G > 0` almost surely, then
`F = ∞` almost surely. -/
theorem ae_eq_top_of_forall_mul_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F G : Ω → ℝ≥0∞} (G' : ℕ → Ω → ℝ≥0∞) (hF : AEMeasurable F P)
    (hG : AEMeasurable G P) (hG' : ∀ n, AEMeasurable (G' n) P) (hlaw : ∀ n, P.map (G' n) = P.map G)
    (hle : ∀ n : ℕ, ∀ᵐ ω ∂P, ((n : ℝ≥0∞) + 1) * G' n ω ≤ F ω) (hpos : ∀ᵐ ω ∂P, 0 < G ω) :
    ∀ᵐ ω ∂P, F ω = ⊤ := by
  have htop : NullMeasurableSet {ω | F ω = ⊤} P :=
    hF.nullMeasurable (measurableSet_singleton ⊤)
  -- for `δ > 0`, the event `δ ≤ G` has probability at most that of `F = ∞`
  have key : ∀ δ : ℝ≥0∞, 0 < δ → δ ≠ ⊤ → P {ω | δ ≤ G ω} ≤ P {ω | F ω = ⊤} := by
    intro δ hδ hδt
    have h1 : ∀ n : ℕ, P {ω | δ ≤ G ω} ≤ P {ω | ((n : ℝ≥0∞) + 1) * δ ≤ F ω} := by
      intro n
      have e1 : P {ω | δ ≤ G ω} = P {ω | δ ≤ G' n ω} := by
        have hG1 := Measure.map_apply_of_aemeasurable hG (measurableSet_Ici (a := δ))
        have hG2 := Measure.map_apply_of_aemeasurable (hG' n) (measurableSet_Ici (a := δ))
        rw [hlaw n] at hG2
        exact hG1.symm.trans hG2
      rw [e1]
      apply measure_mono_ae
      filter_upwards [hle n] with ω hω hδω
      exact le_trans (mul_le_mul_right hδω _) hω
    set s : ℕ → Set Ω := fun n => {ω | ((n : ℝ≥0∞) + 1) * δ ≤ F ω} with hs
    have hsm : ∀ n, NullMeasurableSet (s n) P := fun n =>
      hF.nullMeasurable (measurableSet_Ici (a := ((n : ℝ≥0∞) + 1) * δ))
    have hanti : Antitone s := by
      intro a b hab ω hω
      have h1 : ((a : ℝ≥0∞) + 1) * δ ≤ ((b : ℝ≥0∞) + 1) * δ := by gcongr
      exact le_trans h1 hω
    have hinter : ⋂ n, s n = {ω | F ω = ⊤} := by
      ext ω
      simp only [hs, mem_iInter, mem_ofPred_eq]
      constructor
      · intro h
        by_contra hne
        obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.div_lt_top hne hδ.ne').ne
        have h2 := h n
        have h3 : F ω / δ < (n : ℝ≥0∞) + 1 := lt_of_lt_of_le hn le_self_add
        rw [ENNReal.div_lt_iff (Or.inl hδ.ne') (Or.inl hδt)] at h3
        exact absurd h2 (not_le.2 h3)
      · intro h n
        rw [h]
        exact le_top
    have hlim := tendsto_measure_iInter_atTop hsm hanti ⟨0, measure_ne_top P _⟩
    rw [hinter] at hlim
    exact ge_of_tendsto' hlim fun n => h1 n
  -- letting `δ = 1/(m+1)` decrease to `0`
  have hunion : {ω | 0 < G ω} = ⋃ m : ℕ, {ω | ((m : ℝ≥0∞) + 1)⁻¹ ≤ G ω} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro h
      obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt h.ne'
      exact ⟨m, le_trans (ENNReal.inv_le_inv.2 le_self_add) hm.le⟩
    · rintro ⟨m, hm⟩
      exact lt_of_lt_of_le (ENNReal.inv_pos.2 (by simp)) hm
  have hmono : Monotone fun m : ℕ => {ω | ((m : ℝ≥0∞) + 1)⁻¹ ≤ G ω} := by
    intro a b hab ω hω
    have h1 : ((b : ℝ≥0∞) + 1)⁻¹ ≤ ((a : ℝ≥0∞) + 1)⁻¹ := ENNReal.inv_le_inv.2 (by gcongr)
    exact le_trans h1 hω
  have hle1 : P {ω | 0 < G ω} ≤ P {ω | F ω = ⊤} := by
    rw [hunion, hmono.measure_iUnion]
    exact iSup_le fun m => key _ (ENNReal.inv_pos.2 (by simp)) (ENNReal.inv_ne_top.2 (by simp))
  have hG1 : P {ω | 0 < G ω} = 1 := by
    have := (ae_iff_measure_eq (hG.nullMeasurable (measurableSet_Ioi (a := (0 : ℝ≥0∞))))).1 hpos
    rwa [measure_univ] at this
  rw [ae_iff_measure_eq htop, measure_univ]
  exact le_antisymm prob_le_one (hG1 ▸ hle1)

end MatedCRT
