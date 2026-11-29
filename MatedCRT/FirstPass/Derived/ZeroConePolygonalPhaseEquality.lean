import MatedCRT.FirstPass.Derived.ZeroConePolygonalPhaseFraction
import MatedCRT.FirstPass.Derived.ZeroConePolygonalPhaseSquares
import MatedCRT.FirstPass.Derived.ZeroConePolygonalPhaseClockRadius
import MatedCRT.FirstPass.Derived.ZeroConePolygonalPhaseAverage
import MatedCRT.FirstPass.Derived.ZeroConePolygonalPhaseDet
import MatedCRT.FirstPass.Derived.ZeroConePolygonalPhaseProof
import MatedCRT.FirstPass.Derived.ZeroConePolygonalPhaseCoupling
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA1Root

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

section Curves

/-- **The normalized recentred curve has the observable of the curve.** If the recentred curve is not constant on
`[0, 1]`, the phase observable of its normalization at the phase `(θ - τ_z) mod 1` is that of the curve at `θ`. -/
theorem phaseObs_normalize_recenterAt {H₀ : GMSSpace} (hcov : PolygonalCodeCovariant H₀) {Φ : GMSSpace → ℝ}
    (hΦ : ∀ (s : ℝ) (u) (hs : 0 < s) (H H' : GMSSpace), IsSimilar s u hs H H' → Φ H' = Φ H)
    (z : ℂ) (q : C(ℝ, ℂ)) (θ : ℝ) (hs : 0 < curveScale (recenterAt z q)) :
    phaseObs Φ H₀ (curveNormalize (recenterAt z q)) (toIcoMod (zero_lt_one' ℝ) 0 (θ - firstHit q z)) =
      phaseObs Φ H₀ q θ := by
  unfold curveNormalize
  rw [phaseObs_smul hcov hΦ (inv_pos.2 hs)]
  exact phaseObs_recenterAt hcov hΦ z q θ

/-- **The recentred curve has positive scale** if the curve moves during the unit time after the first visit. -/
theorem curveScale_recenterAt_pos {q : C(ℝ, ℂ)} (z : ℂ)
    (h : ∃ s ∈ Icc (0 : ℝ) 1, q (s + firstHit q z) ≠ q (firstHit q z)) : 0 < curveScale (recenterAt z q) := by
  obtain ⟨s, hs, hne⟩ := h
  have hle := le_ciSup (bddAbove_norm_sub_unit (recenterAt z q))
    ((⟨s, hs⟩, ⟨0, ⟨le_rfl, zero_le_one⟩⟩) : UnitSquarePair)
  refine lt_of_lt_of_le ?_ hle
  simp only [recenterAt, curveSimilarityPullback_apply, curveTimeTranslate_apply, inv_one, Complex.ofReal_one,
    one_mul, zero_add]
  rw [sub_sub_sub_cancel_right]
  exact norm_pos_iff.2 (sub_ne_zero.2 hne)

/-- **A Lebesgue-parametrized curve reparametrized by a homeomorphism is not constant on unit time intervals.** -/
theorem exists_ne_of_volume_image {e : C(ℝ, ℂ)}
    (hvol : ∀ s t : ℝ, s ≤ t → volume (e '' Icc s t) = ENNReal.ofReal (t - s)) (φ : ℝ ≃o ℝ) (t : ℝ) :
    ∃ s ∈ Icc (0 : ℝ) 1, e (φ (s + t)) ≠ e (φ t) := by
  by_contra hcon
  push Not at hcon
  have hsub : e '' Icc (φ t) (φ (1 + t)) ⊆ {e (φ t)} := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s, φ (s + t) = u := ⟨φ.symm u - t, by simp⟩
    have hs0 : 0 ≤ s := by
      have : φ t ≤ φ (s + t) := hs ▸ hu.1
      have := φ.le_iff_le.1 this
      linarith
    have hs1 : s ≤ 1 := by
      have : φ (s + t) ≤ φ (1 + t) := hs ▸ hu.2
      have := φ.le_iff_le.1 this
      linarith
    rw [← hs]
    exact hcon s ⟨hs0, hs1⟩
  have h0 : volume (e '' Icc (φ t) (φ (1 + t))) = 0 :=
    measure_mono_null hsub (measure_singleton _)
  rw [hvol _ _ (φ.monotone (by linarith))] at h0
  have hpos : 0 < φ (1 + t) - φ t := sub_pos.2 (φ.strictMono (by linarith))
  exact absurd h0 (ENNReal.ofReal_pos.2 hpos).ne'

end Curves

section Tilt

/-- The constant `D = ∫ (e^g - 1) dμ` by which the tilt shifts the masses of the squares containing the bump,
as a function of the measure. -/
def tiltConst (g : ℂ → ℝ) (μ : Measure ℂ) : ℝ := ∫ z, (Real.exp (g z) - 1) ∂μ

theorem tiltConst_nonneg {g : ℂ → ℝ} (hg0 : ∀ z, 0 ≤ g z) (μ : Measure ℂ) : 0 ≤ tiltConst g μ :=
  integral_nonneg fun z => sub_nonneg.2 (Real.one_le_exp (hg0 z))

/-- **The constant `D` is measurable in the measure**, for a measurable `g ≥ 0`. -/
theorem measurable_tiltConst {g : ℂ → ℝ} (hg : Measurable g) (hg0 : ∀ z, 0 ≤ g z) :
    Measurable (tiltConst g) := by
  have hf : Measurable fun z => Real.exp (g z) - 1 := (Real.measurable_exp.comp hg).sub_const 1
  have h : tiltConst g = fun μ : Measure ℂ =>
      (∫⁻ z, ENNReal.ofReal (Real.exp (g z) - 1) ∂μ).toReal := by
    funext μ
    unfold tiltConst
    exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => sub_nonneg.2 (Real.one_le_exp (hg0 z)))
      hf.aestronglyMeasurable
  rw [h]
  exact (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf)).ennreal_toReal

/-- **The root point is unchanged by the tilt at the shifted level.** For `m` large, the root sample of the tilted
measure at the level `m + D` is the root sample of the measure at the level `m`. -/
theorem rootSample_tiltArea_eq {g : ℂ → ℝ} {μ : Measure ℂ} [IsFiniteMeasureOnCompacts μ]
    (hg : Continuous g) (hgc : HasCompactSupport g) (hg0 : ∀ z, 0 ≤ g z)
    {q : ZeroConeRoot.DyCoord} (h₁ : IsCompatible q.2.1) (h₂ : IsCompatible q.2.2)
    (hw : IsOffGrid q.1 q.2.1 q.2.2 0)
    (hexh : ∀ R : ℝ, ∃ j : ℤ, Metric.closedBall (0 : ℂ) R ⊆ squareAt q.1 q.2.1 q.2.2 j 0) :
    ∃ m₀ : ℝ≥0∞, m₀ ≠ ⊤ ∧ ∀ m : ℝ≥0∞, m₀ ≤ m → m ≠ ⊤ → ∀ u : ℝ × ℝ,
      ZeroConeRoot.rootSample (tiltArea g μ) q (m + ENNReal.ofReal (tiltConst g μ)) u =
        ZeroConeRoot.rootSample μ q m u := by
  obtain ⟨m₀, hm₀, h⟩ := rootGen_tiltArea_eq (μ := μ) hg hgc hg0 h₁ h₂ hw hexh
  refine ⟨m₀, hm₀, fun m hm hmt u => ?_⟩
  unfold ZeroConeRoot.rootSample
  rw [show ZeroConeRoot.rootGen (tiltArea g μ) q (m + ENNReal.ofReal (tiltConst g μ)) =
    ZeroConeRoot.rootGen μ q m from h m hm hmt]

end Tilt

section UniformRoot

/-- **The law of a uniform point of the chain square.** For a measurable set `E`, the uniform point of the square of
generation `j` of the chain at the origin falls in `E` with probability the fraction of the square in `E`. -/
theorem unifSquareLaw_chainPoint_preimage (q : ZeroConeRoot.DyCoord) (j : ℤ) {E : Set ℂ} (hE : MeasurableSet E) :
    ZeroConeRoot.unifSquareLaw {u | ZeroConeRoot.chainPoint q j u ∈ E} =
      volume (E ∩ squareAt q.1 q.2.1 q.2.2 j 0) / volume (squareAt q.1 q.2.1 q.2.2 j 0) := by
  have hℓ : (0 : ℝ) < (2 : ℝ) ^ (q.1 + (j : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have hmap := map_unifSquareLaw_affine (gridFloor q.1 q.2.1 j 0) (gridFloor q.1 q.2.2 j 0) hℓ
  have hsq : squareAt q.1 q.2.1 q.2.2 j 0 =
      cornerSquare (gridFloor q.1 q.2.1 j 0) (gridFloor q.1 q.2.2 j 0) ((2 : ℝ) ^ (q.1 + (j : ℝ))) := by
    unfold squareAt
    rw [Complex.zero_re, Complex.zero_im]
  have hfm : Measurable fun u : ℝ × ℝ => ZeroConeRoot.chainPoint q j u :=
    (ZeroConeRoot.measurable_chainPoint j).comp
      (f := fun u : ℝ × ℝ => ((q, u) : ZeroConeRoot.DyCoord × (ℝ × ℝ))) (by fun_prop)
  have hcp : (fun u : ℝ × ℝ => ZeroConeRoot.chainPoint q j u) =
      fun u : ℝ × ℝ => ((gridFloor q.1 q.2.1 j 0 + (2 : ℝ) ^ (q.1 + (j : ℝ)) * u.1 : ℝ) : ℂ) +
        ((gridFloor q.1 q.2.2 j 0 + (2 : ℝ) ^ (q.1 + (j : ℝ)) * u.2 : ℝ) : ℂ) * Complex.I := rfl
  have e1 : ZeroConeRoot.unifSquareLaw {u | ZeroConeRoot.chainPoint q j u ∈ E} =
      (ZeroConeRoot.unifSquareLaw.map fun u : ℝ × ℝ => ZeroConeRoot.chainPoint q j u) E :=
    (Measure.map_apply hfm hE).symm
  rw [e1, hcp, hmap, hsq, Measure.smul_apply, Measure.restrict_apply hE, smul_eq_mul, ENNReal.div_eq_inv_mul]

/-- **The root experiment averaged over the grid and the uniform point.** For a measurable set `E`, the probability
that the root `rootSample ν q m u` lies in `E` is the grid average of the fraction of the root square in `E`. -/
theorem rootSample_prod_apply (ν : Measure ℂ) (m : ℝ≥0∞) {E : Set ℂ} (hE : MeasurableSet E) :
    (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)
        {x | ZeroConeRoot.rootSample ν x.1 m x.2 ∈ E} =
      ∫⁻ q, volume (E ∩ squareAt q.1 q.2.1 q.2.2 (ZeroConeRoot.rootGen ν q m) 0) /
        volume (squareAt q.1 q.2.1 q.2.2 (ZeroConeRoot.rootGen ν q m) 0) ∂ZeroConeRoot.uniformDyadicLaw := by
  have hm : Measurable fun x : ZeroConeRoot.DyCoord × (ℝ × ℝ) => ZeroConeRoot.rootSample ν x.1 m x.2 :=
    (ZeroConeRoot.measurable_rootSample m).comp
      (f := fun y : ZeroConeRoot.DyCoord × (ℝ × ℝ) => ((ν, y.1, y.2) : Measure ℂ × ZeroConeRoot.DyCoord × (ℝ × ℝ)))
      (by fun_prop)
  have e1 : (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)
        {x | ZeroConeRoot.rootSample ν x.1 m x.2 ∈ E} =
      ∫⁻ q, ZeroConeRoot.unifSquareLaw (Prod.mk q ⁻¹' {x | ZeroConeRoot.rootSample ν x.1 m x.2 ∈ E})
        ∂ZeroConeRoot.uniformDyadicLaw := Measure.prod_apply (hm hE)
  rw [e1]
  refine lintegral_congr fun q => ?_
  exact unifSquareLaw_chainPoint_preimage q (ZeroConeRoot.rootGen ν q m) hE

end UniformRoot

section Experiment

/-- The phase after the clock shift: reducing `θ + d` modulo `1` and then subtracting `τ + d` reduces to `θ - τ`. -/
theorem toIcoMod_toIcoMod_add_sub (θ τ d : ℝ) :
    toIcoMod (zero_lt_one' ℝ) 0 (toIcoMod (zero_lt_one' ℝ) 0 (θ + d) - (τ + d)) =
      toIcoMod (zero_lt_one' ℝ) 0 (θ - τ) := by
  have h : toIcoMod (zero_lt_one' ℝ) 0 (θ + d) =
      θ + d - toIcoDiv (zero_lt_one' ℝ) 0 (θ + d) • (1 : ℝ) :=
    (self_sub_toIcoDiv_zsmul (zero_lt_one' ℝ) 0 (θ + d)).symm
  rw [h, show θ + d - toIcoDiv (zero_lt_one' ℝ) 0 (θ + d) • (1 : ℝ) - (τ + d) =
    θ - τ - toIcoDiv (zero_lt_one' ℝ) 0 (θ + d) • (1 : ℝ) by ring, toIcoMod_sub_zsmul]

/-- **The window and the phase fed to the approximation agree for the two clocks.** If the two time changes agree
around the first visit of `z` (`WindowAgree`) and `z` is visited first in the time half `b` beyond the radius, then
the normalized recentred curves have the same window, and the phases `(θ - τ_z) mod 1` and
`((θ + d_b) mod 1 - τ'_z) mod 1` agree. -/
theorem argument_eq_of_windowAgree {g : ℂ → ℝ} {μ : Measure ℂ} {e : C(ℝ, ℂ)} {φ φ' : ℝ ≃o ℝ} {R : ℝ} (L : ℕ)
    (h : WindowAgree g μ e φ φ' ((L : ℝ) + 1) R) (b : Bool) {z : ℂ}
    (hz : (b = true → R ≤ firstHit e z) ∧ (b = false → firstHit e z ≤ -R)) (θ : ℝ) :
    curveWindow (L : ℝ) (curveNormalize (recenterAt z (timeChange e φ'))) =
        curveWindow (L : ℝ) (curveNormalize (recenterAt z (timeChange e φ))) ∧
      toIcoMod (zero_lt_one' ℝ) 0
          (toIcoMod (zero_lt_one' ℝ) 0 (θ + clockOffset g μ e b) - firstHit (timeChange e φ') z) =
        toIcoMod (zero_lt_one' ℝ) 0 (θ - firstHit (timeChange e φ) z) := by
  obtain ⟨hfh, hrec⟩ := recenterAt_eq_of_windowAgree h b hz
  refine ⟨curveWindow_curveNormalize_eq (by have : (0 : ℝ) ≤ L := Nat.cast_nonneg L; linarith)
    (by linarith) hrec, ?_⟩
  rw [hfh]
  exact toIcoMod_toIcoMod_add_sub _ _ _

variable (Φ : GMSSpace → ℝ) (H₀ : GMSSpace) (L : ℕ) (F : (Icc (-(L : ℝ)) L → ℂ) × ℝ → ℝ)

/-- The error of the window approximation `F` of the observable of the curve `q` at the phase `θ`, read at the root
`z`: `|F (window of the normalized recentred curve, (θ - τ_z) mod 1) - Φ(q, θ)|`. -/
def rootErr (z : ℂ) (q : C(ℝ, ℂ)) (θ : ℝ) : ℝ :=
  |F (curveWindow (L : ℝ) (curveNormalize (recenterAt z q)), toIcoMod (zero_lt_one' ℝ) 0 (θ - firstHit q z)) -
    phaseObs Φ H₀ q θ|

/-- **The deterministic comparison.** If the approximation sees the same arguments at the root for two curves, the
observables of the two curves differ by at most the sum of the two approximation errors. -/
theorem abs_phaseObs_sub_le_rootErr {q q' : C(ℝ, ℂ)} {θ θ' : ℝ} {z : ℂ}
    (hw : curveWindow (L : ℝ) (curveNormalize (recenterAt z q)) =
      curveWindow (L : ℝ) (curveNormalize (recenterAt z q')))
    (hph : toIcoMod (zero_lt_one' ℝ) 0 (θ - firstHit q z) = toIcoMod (zero_lt_one' ℝ) 0 (θ' - firstHit q' z)) :
    |phaseObs Φ H₀ q' θ' - phaseObs Φ H₀ q θ| ≤ rootErr Φ H₀ L F z q θ + rootErr Φ H₀ L F z q' θ' := by
  have key : ∀ a b c : ℝ, |c - a| ≤ |b - a| + |b - c| := fun a b c => by
    have := abs_sub_le c b a
    rw [abs_sub_comm c b] at this
    linarith
  unfold rootErr
  rw [← hw, ← hph]
  exact key _ _ _

end Experiment

section AbstractZero

/-- **The averaged comparison forces equality.** Let `Y ≤ B` be a measurable function on a probability space
`(S, ν)`. Suppose that for every `η > 0` there is `δ > 0` such that for every `ζ > 0` the data of
`abstract_average` exist (`R`, `R'`, a measurable good set, the bound `Y ≤ R + R'` on the good set, bounds `a`, `a'`
with `a + a' ≤ ζ` for the integrals at every level) and the bad probability `ν {κ (good_{s, m}) < δ}` is at most `η`
for all large levels `m`. Then `Y = 0` almost everywhere. -/
theorem lintegral_eq_zero_of_average {S U : Type*} [MeasurableSpace S] [MeasurableSpace U] (ν : Measure S)
    [IsProbabilityMeasure ν] (κ : Measure U) [IsProbabilityMeasure κ] {Y : S → ℝ≥0∞} (hY : Measurable Y)
    {B : ℝ≥0∞} (hB : B ≠ ⊤) (hYB : ∀ s, Y s ≤ B) {D : S → ℝ} (hD : Measurable D) (hD0 : ∀ s, 0 ≤ D s)
    (H : ∀ η : ℝ≥0∞, η ≠ 0 → ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ δ ≠ ⊤ ∧ ∀ ζ : ℝ≥0∞, ζ ≠ 0 →
      ∃ (R R' : (S × ℝ) × U → ℝ≥0∞) (B' : ℝ≥0∞) (good : Set ((S × ℝ) × U)) (a a' : ℝ≥0∞),
        Measurable R ∧ Measurable R' ∧ (∀ x, R' x ≤ B') ∧ B' ≠ ⊤ ∧ MeasurableSet good ∧
        (∀ s m u, ((s, m), u) ∈ good → Y s ≤ R ((s, m), u) + R' ((s, m + D s), u)) ∧
        (∀ m : ℝ, 0 < m → ∫⁻ x, R ((x.1, m), x.2) ∂ν.prod κ ≤ a) ∧
        (∀ m : ℝ, 0 < m → ∫⁻ x, R' ((x.1, m), x.2) ∂ν.prod κ ≤ a') ∧ a + a' ≤ ζ ∧
        ∀ᶠ m in Filter.atTop, ν {s | κ (Prod.mk (s, m) ⁻¹' good) < δ} ≤ η) :
    ∫⁻ s, Y s ∂ν = 0 := by
  classical
  have key : ∀ η : ℝ≥0∞, η ≠ 0 → η ≠ ⊤ → ∫⁻ s, Y s ∂ν ≤ η + B * η := by
    intro η hη0 hηtop
    obtain ⟨δ, hδ0, hδtop, hδ⟩ := H η hη0
    obtain ⟨R, R', B', good, a, a', hRm, hR'm, hR'B, hB'top, hgm, H1, H2, H2', haa, hev⟩ :=
      hδ (δ * η) (mul_ne_zero hδ0 hη0)
    obtain ⟨A₀, hA₀⟩ := Filter.eventually_atTop.1 hev
    set J : ℝ → ℝ≥0∞ := fun A => ∫⁻ s, ENNReal.ofReal (min 1 (D s / A)) ∂ν with hJ
    have hA : ∀ A : ℝ, max A₀ 1 ≤ A →
        ∫⁻ s, Y s ∂ν ≤ δ⁻¹ * (a + a') + δ⁻¹ * B' * J A + B * η := by
      intro A hA
      have hApos : 0 < A := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hA)
      have h := abstract_average ν κ hY hYB hRm hR'm hR'B hD hD0 hgm H1 H2 H2' hδ0 hδtop hApos
      have hM : ∫⁻ m in Icc A (2 * A), ν {s | κ (Prod.mk (s, m) ⁻¹' good) < δ} ≤ ENNReal.ofReal A * η := by
        calc ∫⁻ m in Icc A (2 * A), ν {s | κ (Prod.mk (s, m) ⁻¹' good) < δ}
            ≤ ∫⁻ m in Icc A (2 * A), η :=
              setLIntegral_mono measurable_const fun m hm => hA₀ m ((le_max_left _ _).trans (hA.trans hm.1))
          _ = ENNReal.ofReal A * η := by
              have e3 : 2 * A - A = A := by ring
              rw [setLIntegral_const, Real.volume_Icc, e3, mul_comm]
      have hJA : ENNReal.ofReal A * J A = ∫⁻ s, ENNReal.ofReal (min A (D s)) ∂ν := by
        rw [hJ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun s => ?_
        rw [← ENNReal.ofReal_mul hApos.le]
        congr 1
        rw [mul_min_of_nonneg _ _ hApos.le, mul_one, mul_div_cancel₀ _ hApos.ne']
      have hAne : ENNReal.ofReal A ≠ 0 := (ENNReal.ofReal_pos.2 hApos).ne'
      have h' : ENNReal.ofReal A * ∫⁻ s, Y s ∂ν ≤ ENNReal.ofReal A *
          (δ⁻¹ * (a + a') + δ⁻¹ * B' * J A + B * η) := by
        refine h.trans ?_
        calc δ⁻¹ * (ENNReal.ofReal A * (a + a') + B' * ∫⁻ s, ENNReal.ofReal (min A (D s)) ∂ν) +
              B * ∫⁻ m in Icc A (2 * A), ν {s | κ (Prod.mk (s, m) ⁻¹' good) < δ}
            ≤ δ⁻¹ * (ENNReal.ofReal A * (a + a') + B' * (ENNReal.ofReal A * J A)) + B * (ENNReal.ofReal A * η) := by
              rw [hJA]
              gcongr
          _ = ENNReal.ofReal A * (δ⁻¹ * (a + a') + δ⁻¹ * B' * J A + B * η) := by ring
      calc ∫⁻ s, Y s ∂ν = (ENNReal.ofReal A)⁻¹ * (ENNReal.ofReal A * ∫⁻ s, Y s ∂ν) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hAne ENNReal.ofReal_ne_top, one_mul]
        _ ≤ (ENNReal.ofReal A)⁻¹ * (ENNReal.ofReal A *
            (δ⁻¹ * (a + a') + δ⁻¹ * B' * J A + B * η)) := by gcongr
        _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel hAne ENNReal.ofReal_ne_top, one_mul]
    have hlimJ : Filter.Tendsto J Filter.atTop (nhds 0) := by
      have := tendsto_lintegral_filter_of_dominated_convergence (μ := ν) (F := fun (A : ℝ) s =>
        ENNReal.ofReal (min 1 (D s / A))) (f := fun _ => 0) (bound := fun _ => 1)
        (Filter.Eventually.of_forall fun A => (ENNReal.measurable_ofReal.comp
          (measurable_const.min (hD.div_const A))))
        (Filter.Eventually.of_forall fun A => Filter.Eventually.of_forall fun s =>
          ENNReal.ofReal_le_one.2 (min_le_left _ _))
        (by simp)
        (Filter.Eventually.of_forall fun s => by
          have h0 : Filter.Tendsto (fun A : ℝ => D s / A) Filter.atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop Filter.tendsto_id
          have h1 : Filter.Tendsto (fun A : ℝ => min 1 (D s / A)) Filter.atTop (nhds (min 1 0)) :=
            tendsto_const_nhds.min h0
          have h2 := ENNReal.tendsto_ofReal h1
          simpa using h2)
      simpa only [lintegral_zero] using this
    have hlim : Filter.Tendsto (fun A : ℝ => δ⁻¹ * (a + a') + δ⁻¹ * B' * J A + B * η) Filter.atTop
        (nhds (δ⁻¹ * (a + a') + δ⁻¹ * B' * 0 + B * η)) := by
      refine Filter.Tendsto.add (Filter.Tendsto.add tendsto_const_nhds ?_) tendsto_const_nhds
      have hc : δ⁻¹ * B' ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hδ0) hB'top
      exact ENNReal.Tendsto.const_mul hlimJ (Or.inr hc)
    have hle := ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨max A₀ 1, hA⟩)
    refine hle.trans ?_
    rw [mul_zero, add_zero]
    gcongr
    calc δ⁻¹ * (a + a') ≤ δ⁻¹ * (δ * η) := by gcongr
      _ = η := by rw [← mul_assoc, ENNReal.inv_mul_cancel hδ0 hδtop, one_mul]
  have h1B0 : (1 + B) ≠ 0 := by simp
  have h1Btop : (1 + B) ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hB⟩
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  set η : ℝ≥0∞ := (ε : ℝ≥0∞) / (1 + B) with hη
  have hη0 : η ≠ 0 := by
    rw [hη]
    exact (ENNReal.div_pos (by exact_mod_cast hε.ne') h1Btop).ne'
  have hηtop : η ≠ ⊤ := ENNReal.div_ne_top ENNReal.coe_ne_top h1B0
  calc ∫⁻ s, Y s ∂ν ≤ η + B * η := key η hη0 hηtop
    _ = (1 + B) * η := by ring
    _ = ε := by rw [hη]; exact ENNReal.mul_div_cancel h1B0 h1Btop
    _ = 0 + ε := (zero_add _).symm

end AbstractZero

end MatedCRT.ZeroConePolygonal
