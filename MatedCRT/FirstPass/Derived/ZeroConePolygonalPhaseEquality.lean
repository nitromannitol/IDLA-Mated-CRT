import MatedCRT.FirstPass.Derived.ZeroConePolygonalPhaseFraction
import MatedCRT.FirstPass.Derived.ZeroConePolygonalPhaseSquares
import MatedCRT.FirstPass.Derived.ZeroConePolygonalPhaseClockRadius
import MatedCRT.FirstPass.Derived.ZeroConePolygonalPhaseAverage
import MatedCRT.FirstPass.Derived.ZeroConePolygonalPhaseDet
import MatedCRT.FirstPass.Derived.ZeroConePolygonalPhaseProof
import MatedCRT.FirstPass.Derived.ZeroConePolygonalPhaseCoupling

/-!
# The two-clock equality from the exact rerooting identity

The comparison of the two quantum clocks of one Lebesgue-parametrized curve at uniform roots of capped squares
(Gwynne-Miller-Sheffield, arXiv:1705.11161v5, proof of Proposition 3.1, p. 23) is assembled from the pieces of
`ZeroConePolygonalPhase*`. This file collects the glue between them:

* `measurable_rootGen_joint`: the generation of the root square is jointly measurable in the measure, the dyadic
  system and the mass level;
* `exists_closedBall_subset_squareAt` and `ae_system_facts`: almost surely the uniform dyadic system is compatible,
  off the grid at the origin, and the squares around the origin contain every ball;
* `ae_tendsto_rootFraction`: almost surely in the sample and the dyadic system, the root squares of the zero-cone
  area measure exhaust the plane, so the fraction of a bounded set in them tends to `0`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology

noncomputable section

namespace MatedCRT.ZeroConePolygonal

open ReflectedGMS.GMS MatedCRTHarmonic MatedCRTHarmonic.MatedCRT MatedCRTHarmonic.GMS4b
open LatticeProb.DyadicOffset (squareAt IsOffGrid IsCompatible squareAt_mono cornerSquare mem_cornerSquare
  gridFloor ae_isCompatible_isOffGrid_system ae_iUnion_squareAt_eq_univ)
open scoped NNReal ENNReal

section Grid

/-- **The generation of the root square is jointly measurable** in the measure, the dyadic system and the level. -/
theorem measurable_rootGen_joint :
    Measurable fun x : (Measure ℂ × ZeroConeRoot.DyCoord) × ℝ≥0∞ => ZeroConeRoot.rootGen x.1.1 x.1.2 x.2 := by
  set A : ℤ → Set ((Measure ℂ × ZeroConeRoot.DyCoord) × ℝ≥0∞) := fun j => {p | ZeroConeRoot.chainMass p.1.1 p.1.2 j ≤ p.2} with hA
  have hAm : ∀ j, MeasurableSet (A j) := fun j => measurableSet_le ((ZeroConeRoot.measurable_chainMass j).comp measurable_fst) measurable_snd
  have himp : ∀ (j : ℤ) (P : Prop), MeasurableSet {p : (Measure ℂ × ZeroConeRoot.DyCoord) × ℝ≥0∞ | p ∈ A j → P} := by
    intro j P
    by_cases hP : P
    · convert MeasurableSet.univ using 1
      ext p
      simp [hP]
    · convert (hAm j).compl using 1
      ext p
      simp [hP]
  have hgood : MeasurableSet {p : (Measure ℂ × ZeroConeRoot.DyCoord) × ℝ≥0∞ |
      (∃ j, p ∈ A j) ∧ ∃ N : ℤ, ∀ j, p ∈ A j → j ≤ N} := by
    have : {p : (Measure ℂ × ZeroConeRoot.DyCoord) × ℝ≥0∞ | (∃ j, p ∈ A j) ∧ ∃ N : ℤ, ∀ j, p ∈ A j → j ≤ N} =
        (⋃ j, A j) ∩ ⋃ N : ℤ, ⋂ j, {p | p ∈ A j → j ≤ N} := by
      ext p
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter]
    rw [this]
    exact (MeasurableSet.iUnion hAm).inter
      (MeasurableSet.iUnion fun N => MeasurableSet.iInter fun j => himp j _)
  refine measurable_to_countable' fun i => ?_
  have hpre : (fun p : (Measure ℂ × ZeroConeRoot.DyCoord) × ℝ≥0∞ => ZeroConeRoot.rootGen p.1.1 p.1.2 p.2) ⁻¹' {i} =
      (A i ∩ ⋂ j, {p | p ∈ A j → j ≤ i}) ∪
        ({p | (∃ j, p ∈ A j) ∧ ∃ N : ℤ, ∀ j, p ∈ A j → j ≤ N}ᶜ ∩ {_p | i = 0}) := by
    ext p
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_iInter, mem_ofPred_eq,
      mem_compl_iff]
    constructor
    · intro hp
      by_cases hg : (∃ j, p ∈ A j) ∧ ∃ N : ℤ, ∀ j, p ∈ A j → j ≤ N
      · left
        obtain ⟨⟨j₀, hj₀⟩, N, hN⟩ := hg
        have hne : ({j | ZeroConeRoot.chainMass p.1.1 p.1.2 j ≤ p.2} : Set ℤ).Nonempty := ⟨j₀, hj₀⟩
        have hbdd : BddAbove ({j | ZeroConeRoot.chainMass p.1.1 p.1.2 j ≤ p.2} : Set ℤ) := ⟨N, fun j hj => hN j hj⟩
        have hmem := Int.csSup_mem hne hbdd
        rw [← hp]
        exact ⟨hmem, fun j hj => le_csSup hbdd hj⟩
      · right
        refine ⟨hg, ?_⟩
        rw [← hp]
        refine ZeroConeRoot.int_sSup_eq_zero fun h => hg ⟨?_, ?_⟩
        · obtain ⟨j, hj⟩ := h.1
          exact ⟨j, hj⟩
        · obtain ⟨N, hN⟩ := h.2
          exact ⟨N, fun j hj => hN hj⟩
    · rintro (⟨hi, hmax⟩ | ⟨hg, rfl⟩)
      · show sSup {j : ℤ | ZeroConeRoot.chainMass p.1.1 p.1.2 j ≤ p.2} = i
        exact le_antisymm (csSup_le ⟨i, hi⟩ fun j hj => hmax j hj) (le_csSup ⟨i, fun j hj => hmax j hj⟩ hi)
      · show sSup {j : ℤ | ZeroConeRoot.chainMass p.1.1 p.1.2 j ≤ p.2} = 0
        refine ZeroConeRoot.int_sSup_eq_zero fun h => hg ⟨?_, ?_⟩
        · obtain ⟨j, hj⟩ := h.1
          exact ⟨j, hj⟩
        · obtain ⟨N, hN⟩ := h.2
          exact ⟨N, fun j hj => hN hj⟩
  rw [hpre]
  exact ((hAm i).inter (MeasurableSet.iInter fun j => himp j _)).union
    (hgood.compl.inter (MeasurableSet.const _))

/-- **The squares around the origin contain every ball.** For compatible offsets and a system off the grid at the
origin whose squares around the origin exhaust the plane, every closed ball lies in one of them. -/
theorem exists_closedBall_subset_squareAt {q : ZeroConeRoot.DyCoord} (h₁ : IsCompatible q.2.1)
    (h₂ : IsCompatible q.2.2) (hw : IsOffGrid q.1 q.2.1 q.2.2 0)
    (hU : ⋃ j, squareAt q.1 q.2.1 q.2.2 j 0 = univ) (R : ℝ) :
    ∃ j : ℤ, Metric.closedBall (0 : ℂ) R ⊆ squareAt q.1 q.2.1 q.2.2 j 0 := by
  set R' : ℝ := max R 0 with hR'
  have hmem1 : (((-R' : ℝ) : ℂ) + ((-R' : ℝ) : ℂ) * Complex.I) ∈ ⋃ j, squareAt q.1 q.2.1 q.2.2 j 0 := by
    rw [hU]; exact mem_univ _
  have hmem2 : (((R' : ℝ) : ℂ) + ((R' : ℝ) : ℂ) * Complex.I) ∈ ⋃ j, squareAt q.1 q.2.1 q.2.2 j 0 := by
    rw [hU]; exact mem_univ _
  obtain ⟨j₁, hj₁⟩ := mem_iUnion.1 hmem1
  obtain ⟨j₂, hj₂⟩ := mem_iUnion.1 hmem2
  have hmono := squareAt_mono h₁ h₂ hw
  refine ⟨max j₁ j₂, fun z hz => ?_⟩
  have h1 := hmono (le_max_left j₁ j₂) hj₁
  have h2 := hmono (le_max_right j₁ j₂) hj₂
  unfold squareAt at h1 h2 ⊢
  rw [mem_cornerSquare] at h1 h2 ⊢
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
    Complex.add_im, Complex.mul_im, mul_zero, sub_zero, mul_one, add_zero, zero_add] at h1 h2
  have hre : |z.re| ≤ R' := (Complex.abs_re_le_norm z).trans
    ((mem_closedBall_zero_iff.1 hz).trans (le_max_left _ _))
  have him : |z.im| ≤ R' := (Complex.abs_im_le_norm z).trans
    ((mem_closedBall_zero_iff.1 hz).trans (le_max_left _ _))
  obtain ⟨hre1, hre2⟩ := abs_le.1 hre
  obtain ⟨him1, him2⟩ := abs_le.1 him
  simp only [Complex.zero_re, Complex.zero_im] at h1 h2 ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2]

/-- **Almost surely the uniform dyadic system is good at the origin**: compatible, off the grid at the origin, and the
squares around the origin contain every ball. -/
theorem ae_system_facts :
    ∀ᵐ q ∂ZeroConeRoot.uniformDyadicLaw, IsCompatible q.2.1 ∧ IsCompatible q.2.2 ∧ IsOffGrid q.1 q.2.1 q.2.2 0 ∧
      ∀ R : ℝ, ∃ j : ℤ, Metric.closedBall (0 : ℂ) R ⊆ squareAt q.1 q.2.1 q.2.2 j 0 := by
  filter_upwards [ae_isCompatible_isOffGrid_system 0, ae_iUnion_squareAt_eq_univ] with q hq hU
  exact ⟨hq.1, hq.2.1, hq.2.2, exists_closedBall_subset_squareAt hq.1 hq.2.1 hq.2.2 (hU 0)⟩

end Grid

section Fraction

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {X X₀ hIG₀ : Ω → Field} {B B' B₀ B₀' : ℝ≥0 → Ω → ℝ} {U : Ω → ℝ}
  {ηL η η₀ : Ω → C(ℝ, ℂ)} {bm : Ω → Path2}

/-- **The root squares exhaust the plane.** Almost surely in the sample and the uniform dyadic system, the fraction
of a bounded set `K` in the root square of the zero-cone area measure at the level `n + 1` tends to `0`. -/
theorem ae_tendsto_rootFraction (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm)
    (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    ∀ᵐ x ∂P.prod ZeroConeRoot.uniformDyadicLaw, ∀ K : Set ℂ, Bornology.IsBounded K →
      Tendsto (fun n : ℕ =>
        volume (K ∩ squareAt x.2.1 x.2.2.1 x.2.2.2
          (ZeroConeRoot.rootGen (zeroConeArea γ X₀ B₀ B₀' x.1) x.2 ((n : ℝ≥0∞) + 1)) 0) /
          volume (squareAt x.2.1 x.2.2.1 x.2.2.2
            (ZeroConeRoot.rootGen (zeroConeArea γ X₀ B₀ B₀' x.1) x.2 ((n : ℝ≥0∞) + 1)) 0)) atTop (𝓝 0) := by
  have hP : IsProbabilityMeasure P := D.isProbabilityMeasure
  filter_upwards [ZeroConeRoot.ae_prod_fst_of_ae (ν := ZeroConeRoot.uniformDyadicLaw) (ae_zeroConeAreaFacts D hγ),
    ZeroConeRoot.ae_prod_snd_of_ae (μ := P) ae_system_facts] with x hf hs K hK
  obtain ⟨hfin, -, ⟨φ, -, -, harea⟩, -⟩ := hf
  have : IsFiniteMeasureOnCompacts (zeroConeArea γ X₀ B₀ B₀' x.1) := ⟨fun K hK => hfin K hK⟩
  have htop : zeroConeArea γ X₀ B₀ B₀' x.1 univ = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    have h := harea 0 (r : ℝ) r.2
    calc (r : ℝ≥0∞) = ENNReal.ofReal r := (ENNReal.ofReal_coe_nnreal).symm
      _ = zeroConeArea γ X₀ B₀ B₀' x.1 (η₀ x.1 '' Icc 0 (r : ℝ)) := by
          rw [sub_zero] at h
          exact h.symm
      _ ≤ _ := measure_mono (subset_univ _)
  exact tendsto_volume_inter_rootSquare_div_nat htop hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 hK

end Fraction

end MatedCRT.ZeroConePolygonal
