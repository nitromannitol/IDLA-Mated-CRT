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
open LatticeProb.DyadicOffset (squareAt IsOffGrid IsCompatible squareAt_mono cornerSquare mem_cornerSquare volume_cornerSquare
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
of a bounded set `K` in the root square of the zero-cone area measure at the level `m` tends to `0` as `m → ∞`. -/
theorem ae_tendsto_rootFraction (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm)
    (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    ∀ᵐ x ∂P.prod ZeroConeRoot.uniformDyadicLaw, ∀ K : Set ℂ, Bornology.IsBounded K →
      Tendsto (fun m : ℝ≥0 =>
        volume (K ∩ squareAt x.2.1 x.2.2.1 x.2.2.2
          (ZeroConeRoot.rootGen (zeroConeArea γ X₀ B₀ B₀' x.1) x.2 (m : ℝ≥0∞)) 0) /
          volume (squareAt x.2.1 x.2.2.1 x.2.2.2
            (ZeroConeRoot.rootGen (zeroConeArea γ X₀ B₀ B₀' x.1) x.2 (m : ℝ≥0∞)) 0)) atTop (𝓝 0) := by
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
  exact tendsto_volume_inter_rootSquare_div htop hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 hK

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
    (H : ∀ η : ℝ≥0∞, η ≠ 0 → η ≠ ⊤ → ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ δ ≠ ⊤ ∧ ∀ ζ : ℝ≥0∞, ζ ≠ 0 →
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
    obtain ⟨δ, hδ0, hδtop, hδ⟩ := H η hη0 hηtop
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

section HalfSets

/-- The part of the time half `b` of the curve `e` which is outside the other time half and the compact set
`e [-n, n]`. -/
def halfSet (e : C(ℝ, ℂ)) (b : Bool) (n : ℕ) : Set ℂ :=
  timeHalf e b \ (timeHalf e (!b) ∪ e '' Icc (-(n : ℝ)) n)

/-- The compact image `e [-n, n]` as a set depending measurably on the curve and the integer `n`. -/
theorem measurableSet_mem_killSet :
    MeasurableSet {x : (C(ℝ, ℂ) × ℕ) × ℂ | x.2 ∈ x.1.1 '' Icc (-(x.1.2 : ℝ)) x.1.2} := by
  have hc : ∀ e : C(ℝ, ℂ), Continuous fun t => e t := fun e => e.continuous
  have hm : ∀ t : ℝ, Measurable fun e : C(ℝ, ℂ) => e t := fun t => (continuous_eval_const t).measurable
  have h : {x : (C(ℝ, ℂ) × ℕ) × ℂ | x.2 ∈ x.1.1 '' Icc (-(x.1.2 : ℝ)) x.1.2} =
      ⋃ k : ℕ, {x : (C(ℝ, ℂ) × ℕ) × ℂ | x.1.2 = k} ∩
        {x : (C(ℝ, ℂ) × ℕ) × ℂ | (x.1.1, x.2) ∈ {p : C(ℝ, ℂ) × ℂ | p.2 ∈ (fun t => p.1 t) '' Icc (-(k : ℝ)) k}} := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro hx
      exact ⟨x.1.2, rfl, hx⟩
    · rintro ⟨k, hk, hx⟩
      rw [hk]
      exact hx
  rw [h]
  refine MeasurableSet.iUnion fun k => ?_
  refine MeasurableSet.inter ?_ ?_
  · exact (measurableSet_singleton k).preimage (measurable_snd.comp measurable_fst)
  · have := LatticeProb.measurableSet_mem_image_Icc (L := fun (e : C(ℝ, ℂ)) (t : ℝ) => e t) hc hm
      (by simp : -(k : ℝ) ≤ k)
    exact this.preimage (measurable_fst.fst.prodMk measurable_snd)

/-- The relation `z ∈ halfSet e b n` is measurable in `(e, n, z)`. -/
theorem measurableSet_mem_halfSet (b : Bool) :
    MeasurableSet {x : (C(ℝ, ℂ) × ℕ) × ℂ | x.2 ∈ halfSet x.1.1 b x.1.2} := by
  have h1 : MeasurableSet {x : (C(ℝ, ℂ) × ℕ) × ℂ | x.2 ∈ timeHalf x.1.1 b} :=
    (measurableSet_mem_timeHalf b).preimage (measurable_fst.fst.prodMk measurable_snd)
  have h2 : MeasurableSet {x : (C(ℝ, ℂ) × ℕ) × ℂ | x.2 ∈ timeHalf x.1.1 (!b)} :=
    (measurableSet_mem_timeHalf (!b)).preimage (measurable_fst.fst.prodMk measurable_snd)
  have h3 := measurableSet_mem_killSet
  have : {x : (C(ℝ, ℂ) × ℕ) × ℂ | x.2 ∈ halfSet x.1.1 b x.1.2} =
      {x : (C(ℝ, ℂ) × ℕ) × ℂ | x.2 ∈ timeHalf x.1.1 b} \
        ({x : (C(ℝ, ℂ) × ℕ) × ℂ | x.2 ∈ timeHalf x.1.1 (!b)} ∪
          {x : (C(ℝ, ℂ) × ℕ) × ℂ | x.2 ∈ x.1.1 '' Icc (-(x.1.2 : ℝ)) x.1.2}) := by
    ext x
    simp [halfSet]
  rw [this]
  exact h1.diff (h2.union h3)

/-- **The two time halves of a Lebesgue-parametrized curve overlap in a null set.** -/
theorem volume_timeHalf_inter_eq_zero {e : C(ℝ, ℂ)}
    (hvol : ∀ s t : ℝ, s ≤ t → volume (e '' Icc s t) = ENNReal.ofReal (t - s)) :
    volume (timeHalf e true ∩ timeHalf e false) = 0 := by
  have h : timeHalf e true ∩ timeHalf e false ⊆ ⋃ p : ℕ × ℕ, e '' Icc (-(p.1 : ℝ)) 0 ∩ e '' Icc 0 (p.2 : ℝ) := by
    rintro z ⟨⟨t, ht, rfl⟩, ⟨s, hs, hsz⟩⟩
    refine mem_iUnion.2 ⟨(⌈-s⌉₊, ⌈t⌉₊), ⟨⟨s, ⟨?_, hs⟩, hsz⟩, ⟨t, ⟨ht, ?_⟩, rfl⟩⟩⟩
    · have := Nat.le_ceil (-s); simp only; linarith
    · exact Nat.le_ceil t
  refine measure_mono_null h (measure_iUnion_null fun p => ?_)
  exact GMS310Transfer.measure_image_Icc_inter_image_Icc_eq_zero e.continuous hvol (by simp) le_rfl (by simp)

end HalfSets

section Tail

/-- The fraction of the root square of the root data `z` at the level `M` which lies in the set `E`. -/
def rootFrac (E : Set ℂ) (z : RootData) (M : ℝ≥0∞) : ℝ≥0∞ :=
  volume (E ∩ squareAt z.2.1 z.2.2.1 z.2.2.2 (ZeroConeRoot.rootGen z.1 z.2 M) 0) /
    volume (squareAt z.2.1 z.2.2.1 z.2.2.2 (ZeroConeRoot.rootGen z.1 z.2 M) 0)

theorem rootFrac_le_one (E : Set ℂ) (z : RootData) (M : ℝ≥0∞) : rootFrac E z M ≤ 1 :=
  ENNReal.div_le_of_le_mul (by rw [one_mul]; exact measure_mono inter_subset_right)

/-- The fraction of the root square in a measurable family of sets is measurable. -/
theorem measurable_rootFrac {α : Type*} [MeasurableSpace α] {E : α → Set ℂ}
    (hE : MeasurableSet {x : α × ℂ | x.2 ∈ E x.1}) {z : α → RootData} (hz : Measurable z) (M : ℝ≥0∞) :
    Measurable fun x => rootFrac (E x) (z x) M := by
  have h1 : Measurable fun x : α × ℂ => rootCorner₁ (z x.1) M := (measurable_rootCorner₁ M).comp (hz.comp measurable_fst)
  have h2 : Measurable fun x : α × ℂ => rootCorner₂ (z x.1) M := (measurable_rootCorner₂ M).comp (hz.comp measurable_fst)
  have h3 : Measurable fun x : α × ℂ => rootSide (z x.1) M := (measurable_rootSide M).comp (hz.comp measurable_fst)
  have hsq : MeasurableSet {x : α × ℂ | x.2 ∈ cornerSquare (rootCorner₁ (z x.1) M) (rootCorner₂ (z x.1) M)
      (rootSide (z x.1) M)} := by
    have : {x : α × ℂ | x.2 ∈ cornerSquare (rootCorner₁ (z x.1) M) (rootCorner₂ (z x.1) M) (rootSide (z x.1) M)} =
        {x | rootCorner₁ (z x.1) M ≤ x.2.re} ∩ {x | x.2.re ≤ rootCorner₁ (z x.1) M + rootSide (z x.1) M} ∩
          {x | rootCorner₂ (z x.1) M ≤ x.2.im} ∩ {x | x.2.im ≤ rootCorner₂ (z x.1) M + rootSide (z x.1) M} := by
      ext x
      simp only [mem_cornerSquare, mem_ofPred_eq, mem_inter_iff, and_assoc]
    rw [this]
    exact (((measurableSet_le h1 (Complex.measurable_re.comp measurable_snd)).inter
      (measurableSet_le (Complex.measurable_re.comp measurable_snd) (h1.add h3))).inter
      (measurableSet_le h2 (Complex.measurable_im.comp measurable_snd))).inter
      (measurableSet_le (Complex.measurable_im.comp measurable_snd) (h2.add h3))
  have hnum : Measurable fun x : α => volume (E x ∩ squareAt (z x).2.1 (z x).2.2.1 (z x).2.2.2
      (ZeroConeRoot.rootGen (z x).1 (z x).2 M) 0) := by
    have hm := measurable_measure_prodMk_left (ν := (volume : Measure ℂ)) (hE.inter hsq)
    have heq : (fun x : α => volume (E x ∩ squareAt (z x).2.1 (z x).2.2.1 (z x).2.2.2
        (ZeroConeRoot.rootGen (z x).1 (z x).2 M) 0)) = fun x : α => volume (Prod.mk x ⁻¹'
        ({x : α × ℂ | x.2 ∈ E x.1} ∩ {x : α × ℂ | x.2 ∈ cornerSquare (rootCorner₁ (z x.1) M)
          (rootCorner₂ (z x.1) M) (rootSide (z x.1) M)})) := by
      funext x
      rw [rootSquare_eq (z x) M]
      rfl
    rw [heq]
    exact hm
  have hside : Measurable fun x : α => rootSide (z x) M := (measurable_rootSide M).comp hz
  have hden : Measurable fun x : α => volume (squareAt (z x).2.1 (z x).2.2.1 (z x).2.2.2
      (ZeroConeRoot.rootGen (z x).1 (z x).2 M) 0) := by
    have heq : (fun x : α => volume (squareAt (z x).2.1 (z x).2.2.1 (z x).2.2.2
        (ZeroConeRoot.rootGen (z x).1 (z x).2 M) 0)) =
        fun x : α => ENNReal.ofReal (rootSide (z x) M) * ENNReal.ofReal (rootSide (z x) M) := by
      funext x
      rw [rootSquare_eq (z x) M, volume_cornerSquare]
    rw [heq]
    exact (ENNReal.measurable_ofReal.comp hside).mul (ENNReal.measurable_ofReal.comp hside)
  unfold rootFrac
  simp_rw [ENNReal.div_eq_inv_mul]
  exact hden.inv.mul hnum

/-- **The time half is covered by the good part, the other half and the compact image.** For a curve whose two time
halves overlap in a null set, the area of the time half `b` in a set `S` is at most the area of the part outside the
other half and `e [-n, n]`, plus the area of `e [-n, n]`. -/
theorem volume_timeHalf_inter_le (e : C(ℝ, ℂ)) (b : Bool) (n : ℕ) (S : Set ℂ)
    (hov : volume (timeHalf e true ∩ timeHalf e false) = 0) :
    volume (timeHalf e b ∩ S) ≤ volume (halfSet e b n ∩ S) + volume (e '' Icc (-(n : ℝ)) n ∩ S) := by
  have hov' : volume (timeHalf e b ∩ timeHalf e (!b)) = 0 := by
    cases b
    · rw [Set.inter_comm]; exact hov
    · exact hov
  have hsub : timeHalf e b ∩ S ⊆ (halfSet e b n ∩ S) ∪ (e '' Icc (-(n : ℝ)) n ∩ S) ∪
      (timeHalf e b ∩ timeHalf e (!b)) := by
    intro z ⟨hz1, hz2⟩
    by_cases h2 : z ∈ timeHalf e (!b)
    · exact Or.inr ⟨hz1, h2⟩
    · by_cases h3 : z ∈ e '' Icc (-(n : ℝ)) n
      · exact Or.inl (Or.inr ⟨h3, hz2⟩)
      · exact Or.inl (Or.inl ⟨⟨hz1, fun h => h.elim h2 h3⟩, hz2⟩)
  calc volume (timeHalf e b ∩ S) ≤ volume ((halfSet e b n ∩ S) ∪ (e '' Icc (-(n : ℝ)) n ∩ S) ∪
        (timeHalf e b ∩ timeHalf e (!b))) := measure_mono hsub
    _ ≤ volume ((halfSet e b n ∩ S) ∪ (e '' Icc (-(n : ℝ)) n ∩ S)) + volume (timeHalf e b ∩ timeHalf e (!b)) :=
        measure_union_le _ _
    _ ≤ volume (halfSet e b n ∩ S) + volume (e '' Icc (-(n : ℝ)) n ∩ S) := by
        rw [hov', add_zero]
        exact measure_union_le _ _

/-- The fraction of the root square in the time half is at most the fraction in the good part plus the fraction in
the compact image. -/
theorem rootFrac_timeHalf_le (e : C(ℝ, ℂ)) (b : Bool) (n : ℕ) (z : RootData) (M : ℝ≥0∞)
    (hov : volume (timeHalf e true ∩ timeHalf e false) = 0) :
    rootFrac (timeHalf e b) z M ≤ rootFrac (halfSet e b n) z M + rootFrac (e '' Icc (-(n : ℝ)) n) z M := by
  unfold rootFrac
  rw [← ENNReal.add_div]
  exact ENNReal.div_le_div_right (volume_timeHalf_inter_le e b n _ hov) _

end Tail

section Level

variable {Ω : Type} [MeasurableSpace Ω]

/-- The tilted measure and the measure have the same root square when the level of the tilted one is shifted by the
tilt constant. -/
def LevelOK (g : ℂ → ℝ) (ν : Measure ℂ) (q : ZeroConeRoot.DyCoord) (m : ℝ) : Prop :=
  ZeroConeRoot.rootGen (tiltArea g ν) q (ENNReal.ofReal m + ENNReal.ofReal (tiltConst g ν)) =
    ZeroConeRoot.rootGen ν q (ENNReal.ofReal m)

theorem measurableSet_levelOK {g : ℂ → ℝ} (hg : Measurable g) (hg0 : ∀ z, 0 ≤ g z) {μh : Ω → Measure ℂ}
    (hμh : Measurable μh) (m : ℝ) : MeasurableSet {x : Ω × ZeroConeRoot.DyCoord | LevelOK g (μh x.1) x.2 m} := by
  have hA : Measurable fun x : Ω × ZeroConeRoot.DyCoord => ZeroConeRoot.rootGen (tiltArea g (μh x.1)) x.2
      (ENNReal.ofReal m + ENNReal.ofReal (tiltConst g (μh x.1))) :=
    measurable_rootGen_joint.comp (f := fun x : Ω × ZeroConeRoot.DyCoord =>
      (((tiltArea g (μh x.1), x.2) : Measure ℂ × ZeroConeRoot.DyCoord),
        ENNReal.ofReal m + ENNReal.ofReal (tiltConst g (μh x.1))))
      ((((measurable_tiltArea hg).comp (hμh.comp measurable_fst)).prodMk measurable_snd).prodMk
        (measurable_const.add (ENNReal.measurable_ofReal.comp
          ((measurable_tiltConst hg hg0).comp (hμh.comp measurable_fst)))))
  have hB : Measurable fun x : Ω × ZeroConeRoot.DyCoord => ZeroConeRoot.rootGen (μh x.1) x.2 (ENNReal.ofReal m) :=
    (ZeroConeRoot.measurable_rootGen (ENNReal.ofReal m)).comp
      (f := fun x : Ω × ZeroConeRoot.DyCoord => ((μh x.1, x.2) : Measure ℂ × ZeroConeRoot.DyCoord))
      ((hμh.comp measurable_fst).prodMk measurable_snd)
  exact measurableSet_eq_fun hA hB

/-- For a fixed measure, the set of grids with matching levels is measurable. -/
theorem measurableSet_levelBad_section (g : ℂ → ℝ) (ν : Measure ℂ) (m : ℝ) :
    MeasurableSet {q : ZeroConeRoot.DyCoord | ¬ LevelOK g ν q m} := by
  have hA : Measurable fun q : ZeroConeRoot.DyCoord => ZeroConeRoot.rootGen (tiltArea g ν) q
      (ENNReal.ofReal m + ENNReal.ofReal (tiltConst g ν)) :=
    (ZeroConeRoot.measurable_rootGen (ENNReal.ofReal m + ENNReal.ofReal (tiltConst g ν))).comp
      (f := fun q : ZeroConeRoot.DyCoord => ((tiltArea g ν, q) : Measure ℂ × ZeroConeRoot.DyCoord))
      (measurable_const.prodMk measurable_id)
  have hB : Measurable fun q : ZeroConeRoot.DyCoord => ZeroConeRoot.rootGen ν q (ENNReal.ofReal m) :=
    (ZeroConeRoot.measurable_rootGen (ENNReal.ofReal m)).comp
      (f := fun q : ZeroConeRoot.DyCoord => ((ν, q) : Measure ℂ × ZeroConeRoot.DyCoord))
      (measurable_const.prodMk measurable_id)
  exact (measurableSet_eq_fun hA hB).compl

end Level

section Limits

variable {Ω : Type} [MeasurableSpace Ω]

/-- **Dominated convergence for functions bounded by one on a probability space**, along the real levels. -/
theorem tendsto_lintegral_zero {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {F : ℝ → α → ℝ≥0∞} (hm : ∀ m, Measurable (F m)) (hb : ∀ m a, F m a ≤ 1)
    (hl : ∀ᵐ a ∂μ, Tendsto (fun m => F m a) atTop (𝓝 0)) :
    Tendsto (fun m => ∫⁻ a, F m a ∂μ) atTop (𝓝 0) := by
  have h := tendsto_lintegral_filter_of_dominated_convergence (μ := μ) (F := F) (f := fun _ => 0)
    (bound := fun _ => 1) (Eventually.of_forall hm) (Eventually.of_forall fun m => Eventually.of_forall (hb m))
    (by simp) hl
  simpa only [lintegral_zero] using h

/-- **The fraction of a bounded measurable set in the root squares tends to zero in the mean over the grid.** -/
theorem tendsto_lintegral_rootFrac {ν : Measure ℂ} {K : Set ℂ} (hKm : MeasurableSet K)
    (hq : ∀ᵐ q ∂ZeroConeRoot.uniformDyadicLaw,
      Tendsto (fun m : ℝ≥0 => rootFrac K (ν, q) (m : ℝ≥0∞)) atTop (𝓝 0)) :
    Tendsto (fun m : ℝ => ∫⁻ q, rootFrac K (ν, q) (ENNReal.ofReal m) ∂ZeroConeRoot.uniformDyadicLaw)
      atTop (𝓝 0) := by
  refine tendsto_lintegral_zero (fun m => ?_) (fun m q => rootFrac_le_one _ _ _) ?_
  · exact measurable_rootFrac (α := ZeroConeRoot.DyCoord) (E := fun _ => K) (hKm.preimage measurable_snd)
      (z := fun q => (ν, q)) (measurable_const.prodMk measurable_id) _
  · filter_upwards [hq] with q hq
    exact hq.comp tendsto_real_toNNReal_atTop

/-- **The level mismatch has vanishing probability.** -/
theorem tendsto_prob_levelBad {g : ℂ → ℝ} {ν : Measure ℂ}
    (hmeas : ∀ m : ℝ, MeasurableSet {q : ZeroConeRoot.DyCoord | ¬ LevelOK g ν q m})
    (hq : ∀ᵐ q ∂ZeroConeRoot.uniformDyadicLaw, ∃ m₀ : ℝ≥0∞, m₀ ≠ ⊤ ∧ ∀ m : ℝ≥0∞, m₀ ≤ m → m ≠ ⊤ →
      ZeroConeRoot.rootGen (tiltArea g ν) q (m + ENNReal.ofReal (tiltConst g ν)) = ZeroConeRoot.rootGen ν q m) :
    Tendsto (fun m : ℝ => ZeroConeRoot.uniformDyadicLaw {q | ¬ LevelOK g ν q m}) atTop (𝓝 0) := by
  have h := tendsto_lintegral_zero (μ := ZeroConeRoot.uniformDyadicLaw)
    (F := fun (m : ℝ) q => ({q : ZeroConeRoot.DyCoord | ¬ LevelOK g ν q m}).indicator (fun _ => (1 : ℝ≥0∞)) q)
    (fun m => measurable_const.indicator (hmeas m)) (fun m q => by
      by_cases hqm : q ∈ {q : ZeroConeRoot.DyCoord | ¬ LevelOK g ν q m}
      · simp [hqm]
      · simp [hqm]) (by
      filter_upwards [hq] with q ⟨m₀, hm₀, hm⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop m₀.toReal] with m hmm
      have hle : m₀ ≤ ENNReal.ofReal m := by
        calc m₀ = ENNReal.ofReal m₀.toReal := (ENNReal.ofReal_toReal hm₀).symm
          _ ≤ ENNReal.ofReal m := ENNReal.ofReal_le_ofReal hmm
      have hok : LevelOK g ν q m := hm _ hle ENNReal.ofReal_ne_top
      have : q ∉ {q : ZeroConeRoot.DyCoord | ¬ LevelOK g ν q m} := fun h => h hok
      simp [this])
  simpa [lintegral_indicator (hmeas _)] using h

end Limits

section BadMean

variable {Ω : Type} [MeasurableSpace Ω]

/-- The grid average of the fraction of the root square in the compact image `e [-n, n]`. -/
def killFrac (μh : Ω → Measure ℂ) (e : Ω → C(ℝ, ℂ)) (Rad : Ω → ℕ) (ω : Ω) (m : ℝ) : ℝ≥0∞ :=
  ∫⁻ q, rootFrac (e ω '' Icc (-(Rad ω : ℝ)) (Rad ω)) (μh ω, q) (ENNReal.ofReal m) ∂ZeroConeRoot.uniformDyadicLaw

/-- The probability under the grid that the levels of the tilted and the original root squares do not match. -/
def levelBad (g : ℂ → ℝ) (μh : Ω → Measure ℂ) (ω : Ω) (m : ℝ) : ℝ≥0∞ :=
  ZeroConeRoot.uniformDyadicLaw {q | ¬ LevelOK g (μh ω) q m}

theorem measurable_killFrac {μh : Ω → Measure ℂ} (hμh : Measurable μh) {e : Ω → C(ℝ, ℂ)} (he : Measurable e)
    {Rad : Ω → ℕ} (hRad : Measurable Rad) (m : ℝ) : Measurable fun ω => killFrac μh e Rad ω m := by
  have hE : MeasurableSet {y : (Ω × ZeroConeRoot.DyCoord) × ℂ |
      y.2 ∈ e y.1.1 '' Icc (-(Rad y.1.1 : ℝ)) (Rad y.1.1)} :=
    measurableSet_mem_killSet.preimage (f := fun y : (Ω × ZeroConeRoot.DyCoord) × ℂ => ((e y.1.1, Rad y.1.1), y.2))
      (((he.comp (measurable_fst.comp measurable_fst)).prodMk (hRad.comp (measurable_fst.comp measurable_fst))).prodMk
        measurable_snd)
  have hf : Measurable fun x : Ω × ZeroConeRoot.DyCoord =>
      rootFrac (e x.1 '' Icc (-(Rad x.1 : ℝ)) (Rad x.1)) (μh x.1, x.2) (ENNReal.ofReal m) :=
    measurable_rootFrac (α := Ω × ZeroConeRoot.DyCoord)
      (E := fun x => e x.1 '' Icc (-(Rad x.1 : ℝ)) (Rad x.1)) hE
      (z := fun x => (μh x.1, x.2)) ((hμh.comp measurable_fst).prodMk measurable_snd) _
  exact hf.lintegral_prod_right'

theorem measurable_levelBad {g : ℂ → ℝ} (hg : Measurable g) (hg0 : ∀ z, 0 ≤ g z) {μh : Ω → Measure ℂ}
    (hμh : Measurable μh) (m : ℝ) : Measurable fun ω => levelBad g μh ω m :=
  measurable_measure_prodMk_left (ν := ZeroConeRoot.uniformDyadicLaw)
    (s := {x : Ω × ZeroConeRoot.DyCoord | ¬ LevelOK g (μh x.1) x.2 m}) (measurableSet_levelOK hg hg0 hμh m).compl

/-- **The mean of the two bad terms tends to zero.** -/
theorem tendsto_bad_mean {P : Measure Ω} [IsProbabilityMeasure P] {g : ℂ → ℝ} (hg : Measurable g)
    (hg0 : ∀ z, 0 ≤ g z) {μh : Ω → Measure ℂ} (hμh : Measurable μh) {e : Ω → C(ℝ, ℂ)} (he : Measurable e)
    {Rad : Ω → ℕ} (hRad : Measurable Rad)
    (hfrac : ∀ᵐ x ∂P.prod ZeroConeRoot.uniformDyadicLaw, ∀ K : Set ℂ, Bornology.IsBounded K →
      Tendsto (fun m : ℝ≥0 => rootFrac K (μh x.1, x.2) (m : ℝ≥0∞)) atTop (𝓝 0))
    (hlev : ∀ᵐ x ∂P.prod ZeroConeRoot.uniformDyadicLaw, ∃ m₀ : ℝ≥0∞, m₀ ≠ ⊤ ∧ ∀ m : ℝ≥0∞, m₀ ≤ m → m ≠ ⊤ →
      ZeroConeRoot.rootGen (tiltArea g (μh x.1)) x.2 (m + ENNReal.ofReal (tiltConst g (μh x.1))) =
        ZeroConeRoot.rootGen (μh x.1) x.2 m) :
    Tendsto (fun m : ℝ => ∫⁻ ω, (levelBad g μh ω m + killFrac μh e Rad ω m) ∂P) atTop (𝓝 0) := by
  have hA : Tendsto (fun m : ℝ => ∫⁻ ω, levelBad g μh ω m ∂P) atTop (𝓝 0) := by
    have hle : ∀ (m : ℝ) (ω : Ω), levelBad g μh ω m ≤ 1 := fun m ω => by
      unfold levelBad
      exact prob_le_one
    refine tendsto_lintegral_zero (F := fun m ω => levelBad g μh ω m) (fun m => measurable_levelBad hg hg0 hμh m) hle ?_
    filter_upwards [Measure.ae_ae_of_ae_prod hlev] with ω hω
    exact tendsto_prob_levelBad (g := g) (ν := μh ω) (fun m => measurableSet_levelBad_section g (μh ω) m) hω
  have hB : Tendsto (fun m : ℝ => ∫⁻ ω, killFrac μh e Rad ω m ∂P) atTop (𝓝 0) := by
    refine tendsto_lintegral_zero (F := fun m ω => killFrac μh e Rad ω m)
      (fun m => measurable_killFrac hμh he hRad m) (fun m ω => ?_) ?_
    · unfold killFrac
      calc ∫⁻ q, rootFrac _ (μh ω, q) (ENNReal.ofReal m) ∂ZeroConeRoot.uniformDyadicLaw
          ≤ ∫⁻ _q, 1 ∂ZeroConeRoot.uniformDyadicLaw := lintegral_mono fun q => rootFrac_le_one _ _ _
        _ = 1 := by simp
    · filter_upwards [Measure.ae_ae_of_ae_prod hfrac] with ω hω
      exact tendsto_lintegral_rootFrac (ν := μh ω) (K := e ω '' Icc (-(Rad ω : ℝ)) (Rad ω))
        (measurableSet_image_Icc (e ω) _ _) (hω.mono fun q hq =>
        hq _ (isCompact_Icc.image (e ω).continuous).isBounded)
  have hsum : (fun m : ℝ => ∫⁻ ω, (levelBad g μh ω m + killFrac μh e Rad ω m) ∂P) =
      fun m => ∫⁻ ω, levelBad g μh ω m ∂P + ∫⁻ ω, killFrac μh e Rad ω m ∂P := by
    funext m
    exact lintegral_add_left (measurable_levelBad hg hg0 hμh m) _
  rw [hsum]
  simpa using hA.add hB

end BadMean

section TailBound

variable {Ω : Type} [MeasurableSpace Ω]

/-- The set of grids and uniform points whose root lies in the good part of the time half `b` and for which the
levels of the tilted and the original root squares match. -/
def goodSec (g : ℂ → ℝ) (μh : Ω → Measure ℂ) (e : Ω → C(ℝ, ℂ)) (b : Bool) (Rad : Ω → ℕ) (ω : Ω) (m : ℝ) :
    Set (ZeroConeRoot.DyCoord × (ℝ × ℝ)) :=
  {x | ZeroConeRoot.rootSample (μh ω) x.1 (ENNReal.ofReal m) x.2 ∈ halfSet (e ω) b (Rad ω) ∧
    LevelOK g (μh ω) x.1 m}

theorem measurableSet_halfSet' (e : C(ℝ, ℂ)) (b : Bool) (n : ℕ) : MeasurableSet (halfSet e b n) := by
  have h1 : ∀ c : Bool, MeasurableSet (timeHalf e c) := fun c => by
    cases c
    · exact measurableSet_image_Iic e
    · exact measurableSet_image_Ici e
  exact (h1 b).diff ((h1 (!b)).union (measurableSet_image_Icc e _ _))

/-- Arithmetic of the three-way alternative. -/
theorem alternative_of_le {c κ G π : ℝ≥0∞} (hκ : κ < c) (h : 4 * c * (1 - π) ≤ κ + G) :
    2⁻¹ ≤ π ∨ c ≤ G := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hπ, hG⟩ := hcon
  have h1 : (2 : ℝ≥0∞)⁻¹ ≤ 1 - π := by
    rw [← ENNReal.one_sub_inv_two]
    exact tsub_le_tsub_left hπ.le 1
  have h2 : 2 * c ≤ 4 * c * (1 - π) := by
    calc 2 * c = 4 * c * 2⁻¹ := by
          rw [mul_assoc, mul_comm c, ← mul_assoc]
          have : (4 : ℝ≥0∞) * 2⁻¹ = 2 := by
            rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
              mul_one]
          rw [this]
      _ ≤ 4 * c * (1 - π) := by gcongr
  have h3 : κ + G < c + c := ENNReal.add_lt_add hκ hG
  have h4 : c + c = 2 * c := by rw [two_mul]
  exact absurd (lt_of_le_of_lt (h2.trans h) (h4 ▸ h3)) (lt_irrefl _)

/-- **The probability under the grid that the time half covers the root square in a fraction less than `δ₁`.** -/
def fracBad (μh : Ω → Measure ℂ) (e : Ω → C(ℝ, ℂ)) (b : Bool) (δ₁ : ℝ) (ω : Ω) (m : ℝ) : ℝ≥0∞ :=
  ZeroConeRoot.uniformDyadicLaw {q | rootFrac (timeHalf (e ω) b) (μh ω, q) (ENNReal.ofReal m) < ENNReal.ofReal δ₁}

omit [MeasurableSpace Ω] in
/-- **The pointwise alternative.** For a sample whose two time halves overlap in a null set, if the good part of the
time half has probability less than `δ₁ / 4` at the level `m`, then either the time half covers the root square in a
fraction less than `δ₁` with probability at least `1 / 2`, or the sum of the two bad terms is at least `δ₁ / 4`. -/
theorem pointwise_alternative {g : ℂ → ℝ} {μh : Ω → Measure ℂ} {e : Ω → C(ℝ, ℂ)} {Rad : Ω → ℕ} {ω : Ω}
    (hov : volume (timeHalf (e ω) true ∩ timeHalf (e ω) false) = 0) (b : Bool) {δ₁ : ℝ} (m : ℝ)
    (hκ : (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw) (goodSec g μh e b Rad ω m) <
      ENNReal.ofReal (δ₁ / 4)) :
    2⁻¹ ≤ fracBad μh e b δ₁ ω m ∨
      ENNReal.ofReal (δ₁ / 4) ≤ levelBad g μh ω m + killFrac μh e Rad ω m := by
  have hh : MeasurableSet (timeHalf (e ω) b) := by
    cases b
    · exact measurableSet_image_Iic (e ω)
    · exact measurableSet_image_Ici (e ω)
  have hfm : Measurable fun q : ZeroConeRoot.DyCoord => rootFrac (timeHalf (e ω) b) (μh ω, q) (ENNReal.ofReal m) :=
    measurable_rootFrac (α := ZeroConeRoot.DyCoord) (E := fun _ => timeHalf (e ω) b) (hh.preimage measurable_snd)
      (z := fun q => (μh ω, q)) (measurable_const.prodMk measurable_id) _
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := ZeroConeRoot.uniformDyadicLaw) hfm.aemeasurable
    (ENNReal.ofReal δ₁)
  have hset : {q : ZeroConeRoot.DyCoord | ENNReal.ofReal δ₁ ≤
      rootFrac (timeHalf (e ω) b) (μh ω, q) (ENNReal.ofReal m)} =
      {q : ZeroConeRoot.DyCoord | rootFrac (timeHalf (e ω) b) (μh ω, q) (ENNReal.ofReal m) <
        ENNReal.ofReal δ₁}ᶜ := by
    ext q
    simp [not_lt]
  have hmeasSet : MeasurableSet {q : ZeroConeRoot.DyCoord |
      rootFrac (timeHalf (e ω) b) (μh ω, q) (ENNReal.ofReal m) < ENNReal.ofReal δ₁} :=
    measurableSet_lt hfm measurable_const
  have hcompl : ZeroConeRoot.uniformDyadicLaw {q : ZeroConeRoot.DyCoord | ENNReal.ofReal δ₁ ≤
      rootFrac (timeHalf (e ω) b) (μh ω, q) (ENNReal.ofReal m)} = 1 - fracBad μh e b δ₁ ω m := by
    rw [hset, prob_compl_eq_one_sub hmeasSet]
    rfl
  -- the integral of the time half fraction
  have hE : MeasurableSet (halfSet (e ω) b (Rad ω)) := measurableSet_halfSet' _ _ _
  have hKm : MeasurableSet (e ω '' Icc (-(Rad ω : ℝ)) (Rad ω)) := measurableSet_image_Icc _ _ _
  have hEfm : Measurable fun q : ZeroConeRoot.DyCoord =>
      rootFrac (halfSet (e ω) b (Rad ω)) (μh ω, q) (ENNReal.ofReal m) :=
    measurable_rootFrac (α := ZeroConeRoot.DyCoord) (E := fun _ => halfSet (e ω) b (Rad ω))
      (hE.preimage measurable_snd) (z := fun q => (μh ω, q)) (measurable_const.prodMk measurable_id) _
  have hint1 : ∫⁻ q, rootFrac (timeHalf (e ω) b) (μh ω, q) (ENNReal.ofReal m) ∂ZeroConeRoot.uniformDyadicLaw ≤
      (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)
        {x | ZeroConeRoot.rootSample (μh ω) x.1 (ENNReal.ofReal m) x.2 ∈ halfSet (e ω) b (Rad ω)} +
      killFrac μh e Rad ω m := by
    have hrs : (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)
        {x | ZeroConeRoot.rootSample (μh ω) x.1 (ENNReal.ofReal m) x.2 ∈ halfSet (e ω) b (Rad ω)} =
        ∫⁻ q, rootFrac (halfSet (e ω) b (Rad ω)) (μh ω, q) (ENNReal.ofReal m) ∂ZeroConeRoot.uniformDyadicLaw :=
      rootSample_prod_apply (μh ω) (ENNReal.ofReal m) hE
    rw [hrs]
    unfold killFrac
    rw [← lintegral_add_left hEfm]
    refine lintegral_mono fun q => ?_
    exact rootFrac_timeHalf_le (e ω) b (Rad ω) (μh ω, q) _ hov
  have hint2 : (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)
        {x | ZeroConeRoot.rootSample (μh ω) x.1 (ENNReal.ofReal m) x.2 ∈ halfSet (e ω) b (Rad ω)} ≤
      (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw) (goodSec g μh e b Rad ω m) +
        levelBad g μh ω m := by
    have hsub : {x : ZeroConeRoot.DyCoord × (ℝ × ℝ) |
        ZeroConeRoot.rootSample (μh ω) x.1 (ENNReal.ofReal m) x.2 ∈ halfSet (e ω) b (Rad ω)} ⊆
        goodSec g μh e b Rad ω m ∪ ({q : ZeroConeRoot.DyCoord | ¬ LevelOK g (μh ω) q m} ×ˢ univ) := by
      intro x hx
      by_cases hl : LevelOK g (μh ω) x.1 m
      · exact Or.inl ⟨hx, hl⟩
      · exact Or.inr ⟨hl, trivial⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [Measure.prod_prod, measure_univ, mul_one]
    rfl
  have hfin : 4 * ENNReal.ofReal (δ₁ / 4) * (1 - fracBad μh e b δ₁ ω m) ≤
      (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw) (goodSec g μh e b Rad ω m) +
        (levelBad g μh ω m + killFrac μh e Rad ω m) := by
    have h4 : 4 * ENNReal.ofReal (δ₁ / 4) = ENNReal.ofReal δ₁ := by
      rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    rw [h4, ← hcompl]
    calc ENNReal.ofReal δ₁ * ZeroConeRoot.uniformDyadicLaw {q : ZeroConeRoot.DyCoord | ENNReal.ofReal δ₁ ≤
          rootFrac (timeHalf (e ω) b) (μh ω, q) (ENNReal.ofReal m)}
        ≤ ∫⁻ q, rootFrac (timeHalf (e ω) b) (μh ω, q) (ENNReal.ofReal m) ∂ZeroConeRoot.uniformDyadicLaw := hmarkov
      _ ≤ _ := by
        refine hint1.trans ?_
        calc _ ≤ ((ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw) (goodSec g μh e b Rad ω m) +
              levelBad g μh ω m) + killFrac μh e Rad ω m := add_le_add_left hint2 _ |>.trans_eq' rfl |> fun h => h
          _ = _ := by rw [add_assoc]
  exact alternative_of_le hκ hfin

/-- **The tail bound.** If the time half covers the root square in a fraction less than `δ₁` with probability at most
`ε`, uniformly in the level, then for all large levels the probability that the good part has grid-and-point
probability less than `δ₁ / 4` is at most `2 ε + ε'`. -/
theorem tail_bound {P : Measure Ω} [IsProbabilityMeasure P] {g : ℂ → ℝ} (hg : Measurable g)
    (hg0 : ∀ z, 0 ≤ g z) {μh : Ω → Measure ℂ} (hμh : Measurable μh) {e : Ω → C(ℝ, ℂ)} (he : Measurable e)
    {Rad : Ω → ℕ} (hRad : Measurable Rad) (b : Bool)
    (hvol : ∀ᵐ ω ∂P, ∀ s t : ℝ, s ≤ t → volume (e ω '' Icc s t) = ENNReal.ofReal (t - s))
    (hfrac : ∀ᵐ x ∂P.prod ZeroConeRoot.uniformDyadicLaw, ∀ K : Set ℂ, Bornology.IsBounded K →
      Tendsto (fun m : ℝ≥0 => rootFrac K (μh x.1, x.2) (m : ℝ≥0∞)) atTop (𝓝 0))
    (hlev : ∀ᵐ x ∂P.prod ZeroConeRoot.uniformDyadicLaw, ∃ m₀ : ℝ≥0∞, m₀ ≠ ⊤ ∧ ∀ m : ℝ≥0∞, m₀ ≤ m → m ≠ ⊤ →
      ZeroConeRoot.rootGen (tiltArea g (μh x.1)) x.2 (m + ENNReal.ofReal (tiltConst g (μh x.1))) =
        ZeroConeRoot.rootGen (μh x.1) x.2 m)
    {ε δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hF : ∀ M : ℝ≥0∞, M ≠ 0 → M ≠ ⊤ → (P.prod ZeroConeRoot.uniformDyadicLaw)
      {x | rootFrac (timeHalf (e x.1) b) (μh x.1, x.2) M < ENNReal.ofReal δ₁} ≤ ENNReal.ofReal ε)
    {ε' : ℝ} (hε' : 0 < ε') :
    ∀ᶠ m : ℝ in atTop, P {ω | (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)
      (goodSec g μh e b Rad ω m) < ENNReal.ofReal (δ₁ / 4)} ≤ 2 * ENNReal.ofReal ε + ENNReal.ofReal ε' := by
  have hc0 : ENNReal.ofReal (δ₁ / 4) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hctop : ENNReal.ofReal (δ₁ / 4) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hlim := tendsto_bad_mean hg hg0 hμh he hRad hfrac hlev
  have hpos : 0 < ENNReal.ofReal (δ₁ / 4) * ENNReal.ofReal ε' :=
    ENNReal.mul_pos hc0 (ENNReal.ofReal_pos.2 hε').ne'
  have hev := (tendsto_order.1 hlim).2 _ hpos
  filter_upwards [hev, eventually_gt_atTop 0] with m hm hm0
  -- Markov for the bad terms
  have hGm : Measurable fun ω => levelBad g μh ω m + killFrac μh e Rad ω m :=
    (measurable_levelBad hg hg0 hμh m).add (measurable_killFrac hμh he hRad m)
  have hG : P {ω | ENNReal.ofReal (δ₁ / 4) ≤ levelBad g μh ω m + killFrac μh e Rad ω m} ≤ ENNReal.ofReal ε' := by
    refine (meas_ge_le_lintegral_div hGm.aemeasurable hc0 hctop).trans ?_
    calc (∫⁻ ω, (levelBad g μh ω m + killFrac μh e Rad ω m) ∂P) / ENNReal.ofReal (δ₁ / 4)
        ≤ (ENNReal.ofReal (δ₁ / 4) * ENNReal.ofReal ε') / ENNReal.ofReal (δ₁ / 4) :=
          ENNReal.div_le_div_right hm.le _
      _ = ENNReal.ofReal ε' := by
          rw [ENNReal.div_eq_inv_mul, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]
  -- Markov for the covering probability
  have hSm : MeasurableSet {x : Ω × ZeroConeRoot.DyCoord |
      rootFrac (timeHalf (e x.1) b) (μh x.1, x.2) (ENNReal.ofReal m) < ENNReal.ofReal δ₁} := by
    have hE : MeasurableSet {y : (Ω × ZeroConeRoot.DyCoord) × ℂ | y.2 ∈ timeHalf (e y.1.1) b} :=
      (measurableSet_mem_timeHalf b).preimage (f := fun y : (Ω × ZeroConeRoot.DyCoord) × ℂ => (e y.1.1, y.2))
        ((he.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
    exact measurableSet_lt (measurable_rootFrac (α := Ω × ZeroConeRoot.DyCoord)
      (E := fun x => timeHalf (e x.1) b) hE (z := fun x => (μh x.1, x.2))
      ((hμh.comp measurable_fst).prodMk measurable_snd) _) measurable_const
  have hπm : Measurable fun ω => fracBad μh e b δ₁ ω m :=
    measurable_measure_prodMk_left (ν := ZeroConeRoot.uniformDyadicLaw) hSm
  have hπint : ∫⁻ ω, fracBad μh e b δ₁ ω m ∂P ≤ ENNReal.ofReal ε := by
    have h1 : (P.prod ZeroConeRoot.uniformDyadicLaw) {x : Ω × ZeroConeRoot.DyCoord |
        rootFrac (timeHalf (e x.1) b) (μh x.1, x.2) (ENNReal.ofReal m) < ENNReal.ofReal δ₁} =
        ∫⁻ ω, fracBad μh e b δ₁ ω m ∂P := Measure.prod_apply hSm
    rw [← h1]
    exact hF _ (ENNReal.ofReal_pos.2 hm0).ne' ENNReal.ofReal_ne_top
  have hπ : P {ω | 2⁻¹ ≤ fracBad μh e b δ₁ ω m} ≤ 2 * ENNReal.ofReal ε := by
    refine (meas_ge_le_lintegral_div hπm.aemeasurable (by norm_num) (by norm_num)).trans ?_
    calc (∫⁻ ω, fracBad μh e b δ₁ ω m ∂P) / 2⁻¹ ≤ ENNReal.ofReal ε / 2⁻¹ := ENNReal.div_le_div_right hπint _
      _ = 2 * ENNReal.ofReal ε := by rw [ENNReal.div_eq_inv_mul, inv_inv]
  -- the null set
  have hnull : P {ω | ¬ ∀ s t : ℝ, s ≤ t → volume (e ω '' Icc s t) = ENNReal.ofReal (t - s)} = 0 := ae_iff.1 hvol
  have hsub : {ω | (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)
      (goodSec g μh e b Rad ω m) < ENNReal.ofReal (δ₁ / 4)} ⊆
      {ω | ¬ ∀ s t : ℝ, s ≤ t → volume (e ω '' Icc s t) = ENNReal.ofReal (t - s)} ∪
        {ω | 2⁻¹ ≤ fracBad μh e b δ₁ ω m} ∪
        {ω | ENNReal.ofReal (δ₁ / 4) ≤ levelBad g μh ω m + killFrac μh e Rad ω m} := by
    intro ω hω
    by_cases hv : ∀ s t : ℝ, s ≤ t → volume (e ω '' Icc s t) = ENNReal.ofReal (t - s)
    · rcases pointwise_alternative (g := g) (Rad := Rad) (volume_timeHalf_inter_eq_zero hv) b m hω with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · exact Or.inl (Or.inl hv)
  calc P _ ≤ P ({ω | ¬ ∀ s t : ℝ, s ≤ t → volume (e ω '' Icc s t) = ENNReal.ofReal (t - s)} ∪
        {ω | 2⁻¹ ≤ fracBad μh e b δ₁ ω m} ∪
        {ω | ENNReal.ofReal (δ₁ / 4) ≤ levelBad g μh ω m + killFrac μh e Rad ω m}) := measure_mono hsub
    _ ≤ P ({ω | ¬ ∀ s t : ℝ, s ≤ t → volume (e ω '' Icc s t) = ENNReal.ofReal (t - s)} ∪
        {ω | 2⁻¹ ≤ fracBad μh e b δ₁ ω m}) +
        P {ω | ENNReal.ofReal (δ₁ / 4) ≤ levelBad g μh ω m + killFrac μh e Rad ω m} := measure_union_le _ _
    _ ≤ (P {ω | ¬ ∀ s t : ℝ, s ≤ t → volume (e ω '' Icc s t) = ENNReal.ofReal (t - s)} +
        P {ω | 2⁻¹ ≤ fracBad μh e b δ₁ ω m}) +
        P {ω | ENNReal.ofReal (δ₁ / 4) ≤ levelBad g μh ω m + killFrac μh e Rad ω m} := by
        gcongr
        exact measure_union_le _ _
    _ ≤ (0 + 2 * ENNReal.ofReal ε) + ENNReal.ofReal ε' := by rw [hnull]; gcongr
    _ = 2 * ENNReal.ofReal ε + ENNReal.ofReal ε' := by rw [zero_add]

end TailBound

section Measurability

/-- The root sample is jointly measurable in the measure, the grid, the level and the uniform point. -/
theorem measurable_rootSample_joint {β : Type*} [MeasurableSpace β] {N : β → Measure ℂ}
    {q : β → ZeroConeRoot.DyCoord} {u : β → ℝ × ℝ} {M : β → ℝ≥0∞} (hN : Measurable N) (hq : Measurable q)
    (hu : Measurable u) (hM : Measurable M) :
    Measurable fun x => ZeroConeRoot.rootSample (N x) (q x) (M x) (u x) := by
  have hG : Measurable fun r : ℤ × (ZeroConeRoot.DyCoord × (ℝ × ℝ)) => ZeroConeRoot.chainPoint r.2.1 r.1 r.2.2 := by
    refine measurable_from_prod_countable_right fun j => ?_
    exact ZeroConeRoot.measurable_chainPoint j
  have hgen : Measurable fun x => ZeroConeRoot.rootGen (N x) (q x) (M x) :=
    measurable_rootGen_joint.comp (f := fun x => (((N x, q x) : Measure ℂ × ZeroConeRoot.DyCoord), M x))
      ((hN.prodMk hq).prodMk hM)
  have h := hG.comp (f := fun x => (ZeroConeRoot.rootGen (N x) (q x) (M x), (q x, u x)))
    (hgen.prodMk (hq.prodMk hu))
  exact h

/-- **The approximation error at a root is jointly measurable.** -/
theorem measurable_rootErr {Φ : GMSSpace → ℝ} (hΦ : Measurable Φ) {H₀ : GMSSpace}
    (hK : Measurable (polygonalConfig H₀)) (L : ℕ) {F : (Icc (-(L : ℝ)) L → ℂ) × ℝ → ℝ} (hF : Measurable F) :
    Measurable fun x : ℂ × C(ℝ, ℂ) × ℝ => rootErr Φ H₀ L F x.1 x.2.1 x.2.2 := by
  have hrec : Measurable fun x : ℂ × C(ℝ, ℂ) × ℝ => recenterAt x.1 x.2.1 :=
    measurable_recenterAt.comp (f := fun x : ℂ × C(ℝ, ℂ) × ℝ => ((x.1, x.2.1) : ℂ × C(ℝ, ℂ)))
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hnorm : Measurable fun x : ℂ × C(ℝ, ℂ) × ℝ => curveNormalize (recenterAt x.1 x.2.1) :=
    measurable_curveNormalize.comp (f := fun x : ℂ × C(ℝ, ℂ) × ℝ => recenterAt x.1 x.2.1) hrec
  have hwin : Measurable fun x : ℂ × C(ℝ, ℂ) × ℝ =>
      curveWindow (L : ℝ) (curveNormalize (recenterAt x.1 x.2.1)) :=
    (measurable_curveWindow (L : ℝ)).comp (f := fun x : ℂ × C(ℝ, ℂ) × ℝ => curveNormalize (recenterAt x.1 x.2.1))
      hnorm
  have hfh : Measurable fun x : ℂ × C(ℝ, ℂ) × ℝ => firstHit x.2.1 x.1 :=
    measurable_firstHit.comp (f := fun x : ℂ × C(ℝ, ℂ) × ℝ => ((x.2.1, x.1) : C(ℝ, ℂ) × ℂ))
      ((measurable_fst.comp measurable_snd).prodMk measurable_fst)
  have hph : Measurable fun x : ℂ × C(ℝ, ℂ) × ℝ =>
      toIcoMod (zero_lt_one' ℝ) 0 (x.2.2 - firstHit x.2.1 x.1) :=
    (LatticeProb.DyadicOffset.measurable_toIcoMod (zero_lt_one' ℝ)).comp
      (f := fun x : ℂ × C(ℝ, ℂ) × ℝ => x.2.2 - firstHit x.2.1 x.1) ((measurable_snd.comp measurable_snd).sub hfh)
  have hV : Measurable fun x : ℂ × C(ℝ, ℂ) × ℝ => phaseObs Φ H₀ x.2.1 x.2.2 :=
    (measurable_phaseObs hK hΦ).comp (f := fun x : ℂ × C(ℝ, ℂ) × ℝ => ((x.2.1, x.2.2) : C(ℝ, ℂ) × ℝ))
      measurable_snd
  have hFx : Measurable fun x : ℂ × C(ℝ, ℂ) × ℝ => F (curveWindow (L : ℝ) (curveNormalize (recenterAt x.1 x.2.1)),
      toIcoMod (zero_lt_one' ℝ) 0 (x.2.2 - firstHit x.2.1 x.1)) :=
    hF.comp (f := fun x : ℂ × C(ℝ, ℂ) × ℝ => (curveWindow (L : ℝ) (curveNormalize (recenterAt x.1 x.2.1)),
      toIcoMod (zero_lt_one' ℝ) 0 (x.2.2 - firstHit x.2.1 x.1))) (hwin.prodMk hph)
  unfold rootErr
  exact (hFx.sub hV).abs

end Measurability

section PointwiseComparison

variable (Φ : GMSSpace → ℝ) (H₀ : GMSSpace) (L : ℕ) (F : (Icc (-(L : ℝ)) L → ℂ) × ℝ → ℝ)

/-- **The pointwise comparison of the two clocks at a good root.** Let `(ν, e, φ)` be a clock datum with tilted
parametrization `φ'`, `Rw` a radius for the agreement of the two clocks around the window of half-length `L + 1`, and
`z` a root in the part of the time half `b` outside the other half and the compact image `e [-n, n]`, `n ≥ Rw`. Then the
observables of the two reparametrized curves, the second read at the phase `(θ + d_b) mod 1`, differ by at most the sum
of the two approximation errors at the root `z`. -/
theorem abs_phaseObs_sub_le_of_good {g : ℂ → ℝ} {ν : Measure ℂ} {e : C(ℝ, ℂ)} {φ φ' : ℝ ≃o ℝ} {Rw : ℝ}
    (H : ClockDatum g ν e φ)
    (hq : massReparamCurve ν e = timeChange e φ) (hq' : massReparamCurve (tiltArea g ν) e = timeChange e φ')
    (hRw : WindowAgree g ν e φ φ' ((L : ℝ) + 1) Rw) (b : Bool) {n : ℕ} (hn : Rw ≤ n) {z : ℂ}
    (hz : z ∈ halfSet e b n) (θ : ℝ) :
    |phaseObs Φ H₀ (massReparamCurve (tiltArea g ν) e)
        (toIcoMod (zero_lt_one' ℝ) 0 (θ + clockOffset g ν e b)) - phaseObs Φ H₀ (massReparamCurve ν e) θ| ≤
      rootErr Φ H₀ L F z (massReparamCurve ν e) θ +
        rootErr Φ H₀ L F z (massReparamCurve (tiltArea g ν) e)
          (toIcoMod (zero_lt_one' ℝ) 0 (θ + clockOffset g ν e b)) := by
  have hzb : (b = true → Rw ≤ firstHit e z) ∧ (b = false → firstHit e z ≤ -Rw) := by
    obtain ⟨hz1, hz2⟩ := hz
    rw [mem_union, not_or] at hz2
    obtain ⟨hz2, hz3⟩ := hz2
    cases b
    · refine ⟨fun h => absurd h (by simp), fun _ => ?_⟩
      have := firstHit_le_of_mem_false H.proper (R := (n : ℝ)) (Nat.cast_nonneg n) hz1 hz3
      linarith
    · refine ⟨fun _ => ?_, fun h => absurd h (by simp)⟩
      have := le_firstHit_of_mem_true (e := e) (R := (n : ℝ)) hz1 hz2 hz3
      linarith
  obtain ⟨hw, hph⟩ := argument_eq_of_windowAgree L hRw b hzb θ
  rw [hq, hq']
  exact abs_phaseObs_sub_le_rootErr Φ H₀ L F hw.symm hph.symm

end PointwiseComparison

section Setup

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {X X₀ hIG₀ : Ω → Field} {B B' B₀ B₀' : ℝ≥0 → Ω → ℝ} {U : Ω → ℝ}
  {ηL η η₀ : Ω → C(ℝ, ℂ)} {bm : Ω → Path2}

/-- **A measurable version of the area measure**, finite on compact sets at every sample and almost surely equal to
the area measure of the zero-cone field. -/
theorem exists_measurable_area (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm)
    (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    ∃ μh : Ω → Measure ℂ, Measurable μh ∧ (∀ ω, IsFiniteMeasureOnCompacts (μh ω)) ∧
      ∀ᵐ ω ∂P, μh ω = zeroConeArea γ X₀ B₀ B₀' ω := by
  have hP : IsProbabilityMeasure P := D.isProbabilityMeasure
  obtain ⟨H, hHm, -, hHeq⟩ := exists_zeroConeField_version_indepFun_igCurve D hγ
  refine ⟨fun ω => LatticeProb.finiteOnCompactsPart (ZeroConeRoot.fieldArea γ (H ω)),
    LatticeProb.measurable_finiteOnCompactsPart_comp ((ZeroConeRoot.measurable_fieldArea γ).comp hHm),
    fun ω => inferInstance, ?_⟩
  filter_upwards [ae_zeroConeAreaFacts D hγ, hHeq] with ω hf hω
  have : IsFiniteMeasureOnCompacts (ZeroConeRoot.fieldArea γ (H ω)) := by
    have h : ZeroConeRoot.fieldArea γ (H ω) = zeroConeArea γ X₀ B₀ B₀' ω := by
      show ZeroConeRoot.fieldArea γ (H ω) = ZeroConeRoot.fieldArea γ (zeroConeFieldOf γ X₀ B₀ B₀' ω)
      rw [hω]
    rw [h]
    exact ⟨fun K hK => hf.1 K hK⟩
  show LatticeProb.finiteOnCompactsPart (ZeroConeRoot.fieldArea γ (H ω)) =
    ZeroConeRoot.fieldArea γ (zeroConeFieldOf γ X₀ B₀ B₀' ω)
  rw [LatticeProb.finiteOnCompactsPart_eq_self, hω]

/-- **The clock data of the zero-cone coupling.** Almost surely the area measure and the Lebesgue-parametrized curve
form a clock datum for every smooth tilt `g` with compact support, and the curve `η₀` is the mass reparametrization of
`ηL`. -/
theorem ae_clockDatum (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm)
    (hγ : γ ∈ Ioo (0 : ℝ) 2) {μh : Ω → Measure ℂ} (hfin : ∀ ω, IsFiniteMeasureOnCompacts (μh ω))
    (hae : ∀ᵐ ω ∂P, μh ω = zeroConeArea γ X₀ B₀ B₀' ω) {g : ℂ → ℝ} (hgc : Continuous g)
    (hgs : HasCompactSupport g) :
    ∀ᵐ ω ∂P, ∃ φ φ' : ℝ ≃o ℝ, ClockDatum g (μh ω) (ηL ω) φ ∧ IsTiltParam g (μh ω) (ηL ω) φ' ∧
      massReparamCurve (μh ω) (ηL ω) = timeChange (ηL ω) φ ∧
      massReparamCurve (tiltArea g (μh ω)) (ηL ω) = timeChange (ηL ω) φ' ∧
      (∀ t, η₀ ω t = ηL ω (φ t)) ∧
      ∀ s t : ℝ, s ≤ t → volume (ηL ω '' Icc s t) = ENNReal.ofReal (t - s) := by
  filter_upwards [ae_zeroConeAreaFacts D hγ, hae] with ω hf hω
  obtain ⟨-, -, ⟨φ, hφ0, hφη, harea⟩, hsurj, hprop, h0, hvol⟩ := hf
  have hcomp : (fun u => ηL ω (φ u)) = ⇑(η₀ ω) := funext fun u => (hφη u).symm
  have H : ClockDatum g (μh ω) (ηL ω) φ :=
    { proper := hprop
      surjective := hsurj
      map_zero := h0
      finiteOnCompacts := hfin ω
      phi_zero := hφ0
      area := fun s t hst => by
        rw [hω, hcomp]
        exact harea s t hst
      continuous_g := hgc
      compactSupport_g := hgs }
  obtain ⟨φ', hφ', hq, hq'⟩ := H.exists_tilt_param
  refine ⟨φ, φ', H, hφ', hq, hq', hφη, hvol⟩

end Setup

section Bound

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {X X₀ hIG₀ : Ω → Field} {B B' B₀ B₀' : ℝ≥0 → Ω → ℝ} {U : Ω → ℝ}
  {ηL η η₀ : Ω → C(ℝ, ℂ)} {bm : Ω → Path2}

/-- The scale-free test function of the approximation error: the absolute difference between the approximation of
the observable by a function of a window and the observable, both read on the normalized curve. -/
def windowTest (Φ : GMSSpace → ℝ) (H₀ : GMSSpace) (L : ℕ) (F : (Icc (-(L : ℝ)) L → ℂ) × ℝ → ℝ)
    (x : C(ℝ, ℂ) × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal |F (curveWindow (L : ℝ) (curveNormalize x.1), x.2) - phaseObs Φ H₀ (curveNormalize x.1) x.2|

theorem measurable_windowTest {Φ : GMSSpace → ℝ} (hΦ : Measurable Φ) {H₀ : GMSSpace}
    (hK : Measurable (polygonalConfig H₀)) (L : ℕ) {F : (Icc (-(L : ℝ)) L → ℂ) × ℝ → ℝ} (hF : Measurable F) :
    Measurable (windowTest Φ H₀ L F) := by
  have hn : Measurable fun x : C(ℝ, ℂ) × ℝ => curveNormalize x.1 :=
    measurable_curveNormalize.comp (f := fun x : C(ℝ, ℂ) × ℝ => x.1) measurable_fst
  have hw : Measurable fun x : C(ℝ, ℂ) × ℝ => curveWindow (L : ℝ) (curveNormalize x.1) :=
    (measurable_curveWindow (L : ℝ)).comp (f := fun x : C(ℝ, ℂ) × ℝ => curveNormalize x.1) hn
  have hFx : Measurable fun x : C(ℝ, ℂ) × ℝ => F (curveWindow (L : ℝ) (curveNormalize x.1), x.2) :=
    hF.comp (f := fun x : C(ℝ, ℂ) × ℝ => (curveWindow (L : ℝ) (curveNormalize x.1), x.2)) (hw.prodMk measurable_snd)
  have hV : Measurable fun x : C(ℝ, ℂ) × ℝ => phaseObs Φ H₀ (curveNormalize x.1) x.2 :=
    (measurable_phaseObs hK hΦ).comp (f := fun x : C(ℝ, ℂ) × ℝ => ((curveNormalize x.1, x.2) : C(ℝ, ℂ) × ℝ))
      (hn.prodMk measurable_snd)
  have hsub : Measurable fun x : C(ℝ, ℂ) × ℝ =>
      |F (curveWindow (L : ℝ) (curveNormalize x.1), x.2) - phaseObs Φ H₀ (curveNormalize x.1) x.2| :=
    (hFx.sub hV).abs
  exact ENNReal.measurable_ofReal.comp hsub

theorem windowTest_smul (Φ : GMSSpace → ℝ) (H₀ : GMSSpace) (L : ℕ) (F : (Icc (-(L : ℝ)) L → ℂ) × ℝ → ℝ)
    {c : ℝ} (hc : 0 < c) (x : C(ℝ, ℂ)) (t : ℝ) : windowTest Φ H₀ L F (c • x, t) = windowTest Φ H₀ L F (x, t) := by
  unfold windowTest
  rw [curveNormalize_smul hc]

end Bound

section BoundH2

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {X X₀ hIG₀ : Ω → Field} {B B' B₀ B₀' : ℝ≥0 → Ω → ℝ} {U : Ω → ℝ}
  {ηL η η₀ : Ω → C(ℝ, ℂ)} {bm : Ω → Path2}

/-- **The approximation error at the uniform roots is small, from the exact rerooting identity.** If the window
approximation `F` of the observable has small mean error on the zero-cone curve, then at every level `m > 0` the
mean of the error `rootErr` at the uniform root of the capped square of the area measure `μh` is as small. -/
theorem lintegral_rootErr_le (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm)
    (hγ : γ ∈ Ioo (0 : ℝ) 2) (h1 : ZeroConePairSquareIdentity D hγ) {Φ : GMSSpace → ℝ} (hΦm : Measurable Φ)
    (hΦsim : ∀ (s : ℝ) (u) (hs : 0 < s) (H H' : GMSSpace), IsSimilar s u hs H H' → Φ H' = Φ H) {H₀ : GMSSpace}
    (hK : Measurable (polygonalConfig H₀)) (hcov : PolygonalCodeCovariant H₀) (L : ℕ)
    {F : (Icc (-(L : ℝ)) L → ℂ) × ℝ → ℝ} (hFm : Measurable F) {μh : Ω → Measure ℂ}
    (hfin : ∀ ω, IsFiniteMeasureOnCompacts (μh ω)) (hae : ∀ᵐ ω ∂P, μh ω = zeroConeArea γ X₀ B₀ B₀' ω)
    {a : ℝ≥0∞} (hw : ∫⁻ p, windowTest Φ H₀ L F (η₀ p.1, p.2) ∂(P.prod zeroConePhase) ≤ a) (m : ℝ) (hm : 0 < m) :
    ∫⁻ x, ENNReal.ofReal (rootErr Φ H₀ L F
        (ZeroConeRoot.rootSample (μh x.1.1) x.2.1 (ENNReal.ofReal m) x.2.2)
        (massReparamCurve (μh x.1.1) (ηL x.1.1)) x.1.2)
      ∂((P.prod zeroConePhase).prod (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)) ≤ a := by
  have hP : IsProbabilityMeasure P := D.isProbabilityMeasure
  have hΨ := measurable_windowTest hΦm hK L hFm
  have hscale : ∀ c : ℝ, 0 < c → ∀ (x : C(ℝ, ℂ)) (t : ℝ),
      windowTest Φ H₀ L F (c • x, t) = windowTest Φ H₀ L F (x, t) := fun c hc x t =>
    windowTest_smul Φ H₀ L F hc x t
  have key := h1 (ENNReal.ofReal m) (ENNReal.ofReal_pos.2 hm).ne' ENNReal.ofReal_ne_top
    (windowTest Φ H₀ L F) hΨ hscale
  have hfacts : ∀ᵐ ω ∂P, μh ω = zeroConeArea γ X₀ B₀ B₀' ω ∧
      massReparamCurve (μh ω) (ηL ω) = η₀ ω ∧
      ∀ z : ℂ, 0 < curveScale (recenterAt z (η₀ ω)) := by
    filter_upwards [ae_clockDatum D hγ hfin hae (g := fun _ => (0 : ℝ)) continuous_const
      HasCompactSupport.zero, hae] with ω hcd hω
    obtain ⟨φ, φ', Hd, hφ', hq, hq', hφη, hvol⟩ := hcd
    have hQ : massReparamCurve (μh ω) (ηL ω) = η₀ ω := by
      rw [hq]
      ext t
      exact (hφη t).symm
    refine ⟨hω, hQ, fun z => ?_⟩
    refine curveScale_recenterAt_pos z ?_
    obtain ⟨s, hs, hne⟩ := exists_ne_of_volume_image hvol φ (firstHit (η₀ ω) z)
    exact ⟨s, hs, by rw [hφη, hφη]; exact hne⟩
  have hlift : ∀ᵐ x ∂((P.prod zeroConePhase).prod
      (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)),
      μh x.1.1 = zeroConeArea γ X₀ B₀ B₀' x.1.1 ∧ massReparamCurve (μh x.1.1) (ηL x.1.1) = η₀ x.1.1 ∧
        ∀ z : ℂ, 0 < curveScale (recenterAt z (η₀ x.1.1)) :=
    ZeroConeRoot.ae_prod_fst_of_ae (p := fun s : Ω × ℝ => μh s.1 = zeroConeArea γ X₀ B₀ B₀' s.1 ∧
        massReparamCurve (μh s.1) (ηL s.1) = η₀ s.1 ∧ ∀ z : ℂ, 0 < curveScale (recenterAt z (η₀ s.1)))
      (ZeroConeRoot.ae_prod_fst_of_ae (p := fun ω => μh ω = zeroConeArea γ X₀ B₀ B₀' ω ∧
        massReparamCurve (μh ω) (ηL ω) = η₀ ω ∧ ∀ z : ℂ, 0 < curveScale (recenterAt z (η₀ ω))) hfacts)
  calc _ = ∫⁻ x, windowTest Φ H₀ L F
        (recenterAt (ZeroConeRoot.rootSample (zeroConeArea γ X₀ B₀ B₀' x.1.1) x.2.1 (ENNReal.ofReal m) x.2.2)
          (η₀ x.1.1),
        toIcoMod (zero_lt_one' ℝ) 0 (x.1.2 - firstHit (η₀ x.1.1)
          (ZeroConeRoot.rootSample (zeroConeArea γ X₀ B₀ B₀' x.1.1) x.2.1 (ENNReal.ofReal m) x.2.2)))
      ∂((P.prod zeroConePhase).prod (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)) := by
        refine lintegral_congr_ae (hlift.mono fun x hx => ?_)
        obtain ⟨hμ, hQ, hs⟩ := hx
        dsimp only
        rw [hQ, hμ]
        unfold windowTest rootErr
        rw [phaseObs_normalize_recenterAt hcov hΦsim _ _ _ (hs _)]
    _ = _ := key
    _ ≤ a := hw

end BoundH2

section BoundH2Tilt

/-- The approximation error as a function of the area measure, the curve, the phase and the grid data, with the
measure replaced by its finite-on-compacts part so that it is defined and measurable on all measures. -/
def rootErrFun (Φ : GMSSpace → ℝ) (H₀ : GMSSpace) (L : ℕ) (F : (Icc (-(L : ℝ)) L → ℂ) × ℝ → ℝ) (m : ℝ)
    (y : Measure ℂ × C(ℝ, ℂ) × ℝ × (ZeroConeRoot.DyCoord × (ℝ × ℝ))) : ℝ :=
  rootErr Φ H₀ L F (ZeroConeRoot.rootSample (LatticeProb.finiteOnCompactsPart y.1) y.2.2.2.1 (ENNReal.ofReal m)
    y.2.2.2.2) (massReparamCurve (LatticeProb.finiteOnCompactsPart y.1) y.2.1) y.2.2.1

theorem measurable_rootErrFun {Φ : GMSSpace → ℝ} (hΦ : Measurable Φ) {H₀ : GMSSpace}
    (hK : Measurable (polygonalConfig H₀)) (L : ℕ) {F : (Icc (-(L : ℝ)) L → ℂ) × ℝ → ℝ} (hF : Measurable F)
    (m : ℝ) : Measurable (rootErrFun Φ H₀ L F m) := by
  have hfcp : Measurable fun y : Measure ℂ × C(ℝ, ℂ) × ℝ × (ZeroConeRoot.DyCoord × (ℝ × ℝ)) =>
      LatticeProb.finiteOnCompactsPart y.1 :=
    LatticeProb.measurable_finiteOnCompactsPart_comp measurable_fst
  have hZ : Measurable fun y : Measure ℂ × C(ℝ, ℂ) × ℝ × (ZeroConeRoot.DyCoord × (ℝ × ℝ)) =>
      ZeroConeRoot.rootSample (LatticeProb.finiteOnCompactsPart y.1) y.2.2.2.1 (ENNReal.ofReal m) y.2.2.2.2 :=
    measurable_rootSample_joint (N := fun y : Measure ℂ × C(ℝ, ℂ) × ℝ × (ZeroConeRoot.DyCoord × (ℝ × ℝ)) =>
      LatticeProb.finiteOnCompactsPart y.1) (q := fun y => y.2.2.2.1) (u := fun y => y.2.2.2.2)
      (M := fun _ => ENNReal.ofReal m) hfcp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
        measurable_snd))) (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
      measurable_const
  have hQ : Measurable fun y : Measure ℂ × C(ℝ, ℂ) × ℝ × (ZeroConeRoot.DyCoord × (ℝ × ℝ)) =>
      massReparamCurve (LatticeProb.finiteOnCompactsPart y.1) y.2.1 :=
    measurable_massReparamCurve (μ := fun y : Measure ℂ × C(ℝ, ℂ) × ℝ × (ZeroConeRoot.DyCoord × (ℝ × ℝ)) =>
      LatticeProb.finiteOnCompactsPart y.1) hfcp (fun _ => inferInstance) (L := fun y => y.2.1)
      (measurable_fst.comp measurable_snd)
  exact (measurable_rootErr hΦ hK L hF).comp
    (f := fun y : Measure ℂ × C(ℝ, ℂ) × ℝ × (ZeroConeRoot.DyCoord × (ℝ × ℝ)) => (_, _, _))
    (hZ.prodMk (hQ.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))))

end BoundH2Tilt

section TiltBound

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {X X₀ hIG₀ : Ω → Field} {B B' B₀ B₀' : ℝ≥0 → Ω → ℝ} {U : Ω → ℝ}
  {ηL η η₀ : Ω → C(ℝ, ℂ)} {bm : Ω → Path2}

theorem rootErr_nonneg (Φ : GMSSpace → ℝ) (H₀ : GMSSpace) (L : ℕ) (F : (Icc (-(L : ℝ)) L → ℂ) × ℝ → ℝ) (z : ℂ)
    (q : C(ℝ, ℂ)) (θ : ℝ) : 0 ≤ rootErr Φ H₀ L F z q θ := abs_nonneg _

theorem rootErr_le_two_mul {Φ : GMSSpace → ℝ} {H₀ : GMSSpace} {L : ℕ} {F : (Icc (-(L : ℝ)) L → ℂ) × ℝ → ℝ}
    {M : ℝ} (hFb : ∀ y, |F y| ≤ M) (hΦb : ∀ H, |Φ H| ≤ M) (z : ℂ) (q : C(ℝ, ℂ)) (θ : ℝ) :
    rootErr Φ H₀ L F z q θ ≤ 2 * M := by
  unfold rootErr
  refine (abs_sub _ _).trans ?_
  have h1 := hFb (curveWindow (L : ℝ) (curveNormalize (recenterAt z q)),
    toIcoMod (zero_lt_one' ℝ) 0 (θ - firstHit q z))
  have h2 := hΦb (curveConfig H₀ (curveTimeTranslate θ q))
  have h3 : |phaseObs Φ H₀ q θ| ≤ M := h2
  linarith

/-- The Bochner integral of a bounded nonnegative measurable function on a probability space is at most `c` iff its
lower integral is at most `ofReal c`. -/
theorem lintegral_ofReal_le_iff {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) {C : ℝ} (hC : ∀ x, f x ≤ C) {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal c ↔ ∫ x, f x ∂μ ≤ c := by
  have hint : Integrable f μ :=
    Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact hC x)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall h0)]
  exact ENNReal.ofReal_le_ofReal_iff hc

end TiltBound

section TiltTransfer

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {X X₀ hIG₀ : Ω → Field} {B B' B₀ B₀' : ℝ≥0 → Ω → ℝ} {U : Ω → ℝ}
  {ηL η η₀ : Ω → C(ℝ, ℂ)} {bm : Ω → Path2}

/-- **The tilted approximation error is small if the untilted one is**, by the absolute continuity of the tilted area
law with respect to the area law. For every `ε' > 0` there is `δ' > 0` such that, at every level `m > 0`, if the mean
error at the uniform root of the area measure is at most `δ'`, then the mean error at the uniform root of the tilted
area measure, with the curve read at the shifted phase `(θ + d (μ, ηL)) mod 1`, is at most `ε'`. -/
theorem lintegral_rootErr_tilt_le (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm)
    (hγ : γ ∈ Ioo (0 : ℝ) 2) {g : ℂ → ℝ} (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (hs : tsupport g ⊆ Metric.ball (0 : ℂ) 1 \ {0}) (hgcs : HasCompactSupport g)
    {Φ : GMSSpace → ℝ} (hΦm : Measurable Φ) {H₀ : GMSSpace} (hK : Measurable (polygonalConfig H₀)) {M : ℝ}
    (hM : 0 < M) (hΦb : ∀ H, |Φ H| ≤ M) {μh : Ω → Measure ℂ} (hμh : Measurable μh)
    (hfin : ∀ ω, IsFiniteMeasureOnCompacts (μh ω)) (hae : ∀ᵐ ω ∂P, μh ω = zeroConeArea γ X₀ B₀ B₀' ω)
    {d : Measure ℂ × C(ℝ, ℂ) → ℝ} (hd : Measurable d) :
    ∀ ε' : ℝ, 0 < ε' → ∃ δ' : ℝ, 0 < δ' ∧ ∀ (L : ℕ) (F : (Icc (-(L : ℝ)) L → ℂ) × ℝ → ℝ),
      Measurable F → (∀ y, |F y| ≤ M) → ∀ m : ℝ, 0 < m →
      ∫⁻ x, ENNReal.ofReal (rootErr Φ H₀ L F
          (ZeroConeRoot.rootSample (μh x.1.1) x.2.1 (ENNReal.ofReal m) x.2.2)
          (massReparamCurve (μh x.1.1) (ηL x.1.1)) x.1.2)
        ∂((P.prod zeroConePhase).prod (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)) ≤
        ENNReal.ofReal δ' →
      ∫⁻ x, ENNReal.ofReal (rootErr Φ H₀ L F
          (ZeroConeRoot.rootSample (tiltArea g (μh x.1.1)) x.2.1 (ENNReal.ofReal m) x.2.2)
          (massReparamCurve (tiltArea g (μh x.1.1)) (ηL x.1.1))
          (toIcoMod (zero_lt_one' ℝ) 0 (x.1.2 + d (μh x.1.1, ηL x.1.1))))
        ∂((P.prod zeroConePhase).prod (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)) ≤
        ENNReal.ofReal ε' := by
  intro ε' hε'
  have hP : IsProbabilityMeasure P := D.isProbabilityMeasure
  have hηLm : Measurable ηL := D.measurable_curves.1
  have h2M : 0 < 2 * M := by positivity
  obtain ⟨δ, hδ, hT⟩ := exists_tilt_transfer D hγ hg hs hd
    (E := ZeroConeRoot.DyCoord × (ℝ × ℝ)) (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)
    (ε' / (2 * M)) (by positivity)
  refine ⟨2 * M * δ, by positivity, fun L F hFm hFb m hm hprem => ?_⟩
  -- finiteness of the tilted measures
  obtain ⟨C, hC⟩ := hgcs.exists_bound_of_continuous hg.continuous
  have hgC : ∀ z, g z ≤ C := fun z => (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC z)
  have hfcp : ∀ ω, LatticeProb.finiteOnCompactsPart (μh ω) = μh ω := fun ω => by
    have := hfin ω
    exact LatticeProb.finiteOnCompactsPart_eq_self _
  have hfcp' : ∀ ω, LatticeProb.finiteOnCompactsPart (tiltArea g (μh ω)) = tiltArea g (μh ω) := fun ω => by
    have := hfin ω
    have : IsFiniteMeasureOnCompacts (tiltArea g (μh ω)) := ⟨fun K hK => tiltArea_lt_top hgC hK⟩
    exact LatticeProb.finiteOnCompactsPart_eq_self _
  set G : Measure ℂ × C(ℝ, ℂ) × ℝ × (ZeroConeRoot.DyCoord × (ℝ × ℝ)) → ℝ :=
    fun y => rootErrFun Φ H₀ L F m y / (2 * M) with hG
  have hGm : Measurable G := (measurable_rootErrFun hΦm hK L hFm m).div_const _
  have hG01 : ∀ y, 0 ≤ G y ∧ G y ≤ 1 := fun y => by
    refine ⟨div_nonneg (rootErr_nonneg _ _ _ _ _ _ _) h2M.le, ?_⟩
    exact div_le_one_of_le₀ (rootErr_le_two_mul hFb hΦb _ _ _) h2M.le
  have hrb : ∀ y, rootErrFun Φ H₀ L F m y ≤ 2 * M := fun y => rootErr_le_two_mul hFb hΦb _ _ _
  have hlift : ∀ᵐ x ∂((P.prod zeroConePhase).prod
      (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)),
      μh x.1.1 = zeroConeArea γ X₀ B₀ B₀' x.1.1 :=
    ZeroConeRoot.ae_prod_fst_of_ae (p := fun s : Ω × ℝ => μh s.1 = zeroConeArea γ X₀ B₀ B₀' s.1)
      (ZeroConeRoot.ae_prod_fst_of_ae (p := fun ω => μh ω = zeroConeArea γ X₀ B₀ B₀' ω) hae)
  -- the unprimed integral
  have hfm : Measurable fun x : (Ω × ℝ) × (ZeroConeRoot.DyCoord × (ℝ × ℝ)) =>
      rootErrFun Φ H₀ L F m (μh x.1.1, ηL x.1.1, x.1.2, x.2) :=
    (measurable_rootErrFun hΦm hK L hFm m).comp
      (f := fun x : (Ω × ℝ) × (ZeroConeRoot.DyCoord × (ℝ × ℝ)) => (μh x.1.1, ηL x.1.1, x.1.2, x.2))
      ((hμh.comp (measurable_fst.comp measurable_fst)).prodMk
        ((hηLm.comp (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have hup : ∫ x, G (zeroConeArea γ X₀ B₀ B₀' x.1.1, ηL x.1.1, x.1.2, x.2)
      ∂((P.prod zeroConePhase).prod (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)) ≤ δ := by
    have e1 : ∫ x, G (zeroConeArea γ X₀ B₀ B₀' x.1.1, ηL x.1.1, x.1.2, x.2)
        ∂((P.prod zeroConePhase).prod (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)) =
        ∫ x, rootErrFun Φ H₀ L F m (μh x.1.1, ηL x.1.1, x.1.2, x.2) / (2 * M)
          ∂((P.prod zeroConePhase).prod (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)) := by
      refine integral_congr_ae (hlift.mono fun x hx => ?_)
      simp only [hG]
      rw [hx]
    rw [e1, integral_div, div_le_iff₀ h2M]
    have hexp : ∀ x : (Ω × ℝ) × (ZeroConeRoot.DyCoord × (ℝ × ℝ)),
        rootErrFun Φ H₀ L F m (μh x.1.1, ηL x.1.1, x.1.2, x.2) =
          rootErr Φ H₀ L F (ZeroConeRoot.rootSample (μh x.1.1) x.2.1 (ENNReal.ofReal m) x.2.2)
            (massReparamCurve (μh x.1.1) (ηL x.1.1)) x.1.2 := fun x => by
      simp only [rootErrFun, hfcp]
    simp only [hexp] at hfm ⊢
    have := (lintegral_ofReal_le_iff (μ := (P.prod zeroConePhase).prod
      (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)) hfm
      (fun x => rootErr_nonneg _ _ _ _ _ _ _) (fun x => rootErr_le_two_mul hFb hΦb _ _ _)
      (by positivity : 0 ≤ 2 * M * δ)).1 hprem
    linarith
  have h := hT G hGm hG01 hup
  -- the primed integral
  have hpm : Measurable fun x : (Ω × ℝ) × (ZeroConeRoot.DyCoord × (ℝ × ℝ)) =>
      rootErrFun Φ H₀ L F m (tiltArea g (μh x.1.1), ηL x.1.1,
        toIcoMod (zero_lt_one' ℝ) 0 (x.1.2 + d (μh x.1.1, ηL x.1.1)), x.2) :=
    (measurable_rootErrFun hΦm hK L hFm m).comp
      (f := fun x : (Ω × ℝ) × (ZeroConeRoot.DyCoord × (ℝ × ℝ)) => (tiltArea g (μh x.1.1), ηL x.1.1,
        toIcoMod (zero_lt_one' ℝ) 0 (x.1.2 + d (μh x.1.1, ηL x.1.1)), x.2))
      ((((measurable_tiltArea hg.continuous.measurable).comp (hμh.comp (measurable_fst.comp measurable_fst)))).prodMk
        ((hηLm.comp (measurable_fst.comp measurable_fst)).prodMk
          (((LatticeProb.DyadicOffset.measurable_toIcoMod (zero_lt_one' ℝ)).comp
            ((measurable_snd.comp measurable_fst).add (hd.comp
              ((hμh.comp (measurable_fst.comp measurable_fst)).prodMk
                (hηLm.comp (measurable_fst.comp measurable_fst)))))).prodMk measurable_snd)))
  have e2 : ∫ x, G (tiltArea g (zeroConeArea γ X₀ B₀ B₀' x.1.1), ηL x.1.1,
      toIcoMod (zero_lt_one' ℝ) 0 (x.1.2 + d (zeroConeArea γ X₀ B₀ B₀' x.1.1, ηL x.1.1)), x.2)
      ∂((P.prod zeroConePhase).prod (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)) =
      ∫ x, rootErrFun Φ H₀ L F m (tiltArea g (μh x.1.1), ηL x.1.1,
        toIcoMod (zero_lt_one' ℝ) 0 (x.1.2 + d (μh x.1.1, ηL x.1.1)), x.2) / (2 * M)
      ∂((P.prod zeroConePhase).prod (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)) := by
    refine integral_congr_ae (hlift.mono fun x hx => ?_)
    simp only [hG]
    rw [hx]
  rw [e2, integral_div, div_le_div_iff_of_pos_right h2M] at h
  have hexp' : ∀ x : (Ω × ℝ) × (ZeroConeRoot.DyCoord × (ℝ × ℝ)),
      rootErrFun Φ H₀ L F m (tiltArea g (μh x.1.1), ηL x.1.1,
        toIcoMod (zero_lt_one' ℝ) 0 (x.1.2 + d (μh x.1.1, ηL x.1.1)), x.2) =
      rootErr Φ H₀ L F (ZeroConeRoot.rootSample (tiltArea g (μh x.1.1)) x.2.1 (ENNReal.ofReal m) x.2.2)
        (massReparamCurve (tiltArea g (μh x.1.1)) (ηL x.1.1))
        (toIcoMod (zero_lt_one' ℝ) 0 (x.1.2 + d (μh x.1.1, ηL x.1.1))) := fun x => by
    simp only [rootErrFun, hfcp']
  simp only [hexp'] at hpm h ⊢
  exact (lintegral_ofReal_le_iff hpm (fun x => rootErr_nonneg _ _ _ _ _ _ _)
    (fun x => rootErr_le_two_mul hFb hΦb _ _ _) hε'.le).2 h

end TiltTransfer

section DataLemmas

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {X X₀ hIG₀ : Ω → Field} {B B' B₀ B₀' : ℝ≥0 → Ω → ℝ} {U : Ω → ℝ}
  {ηL η η₀ : Ω → C(ℝ, ℂ)} {bm : Ω → Path2}

theorem volume_rootSquare_ne_zero (z : RootData) (M : ℝ≥0∞) :
    volume (squareAt z.2.1 z.2.2.1 z.2.2.2 (ZeroConeRoot.rootGen z.1 z.2 M) 0) ≠ 0 := by
  rw [rootSquare_eq, volume_cornerSquare]
  exact mul_ne_zero (ENNReal.ofReal_pos.2 (rootSide_pos z M)).ne' (ENNReal.ofReal_pos.2 (rootSide_pos z M)).ne'

theorem volume_rootSquare_ne_top (z : RootData) (M : ℝ≥0∞) :
    volume (squareAt z.2.1 z.2.2.1 z.2.2.2 (ZeroConeRoot.rootGen z.1 z.2 M) 0) ≠ ⊤ := by
  rw [rootSquare_eq, volume_cornerSquare]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

/-- **The covering fraction bound for the measurable area.** -/
theorem exists_rootFrac_lt_le (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm)
    (hγ : γ ∈ Ioo (0 : ℝ) 2) {μh : Ω → Measure ℂ} (hae : ∀ᵐ ω ∂P, μh ω = zeroConeArea γ X₀ B₀ B₀' ω)
    (b : Bool) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ M : ℝ≥0∞, M ≠ 0 → M ≠ ⊤ → (P.prod ZeroConeRoot.uniformDyadicLaw)
      {x | rootFrac (timeHalf (ηL x.1) b) (μh x.1, x.2) M < ENNReal.ofReal δ₁} ≤ ENNReal.ofReal ε := by
  have hP : IsProbabilityMeasure P := D.isProbabilityMeasure
  obtain ⟨δ, hδ, h⟩ := exists_measure_areaFraction_lt_le D hγ b ε hε
  refine ⟨δ, hδ, fun M hM0 hMt => (measure_mono_ae ?_).trans (h M hM0 hMt)⟩
  have hlift : ∀ᵐ x ∂(P.prod ZeroConeRoot.uniformDyadicLaw), μh x.1 = zeroConeArea γ X₀ B₀ B₀' x.1 :=
    ZeroConeRoot.ae_prod_fst_of_ae (p := fun ω => μh ω = zeroConeArea γ X₀ B₀ B₀' ω) hae
  filter_upwards [hlift] with x hx hxS
  have hxS' : rootFrac (timeHalf (ηL x.1) b) (μh x.1, x.2) M < ENNReal.ofReal δ := hxS
  rw [hx] at hxS'
  unfold rootFrac at hxS'
  have h0 := volume_rootSquare_ne_zero (zeroConeArea γ X₀ B₀ B₀' x.1, x.2) M
  have ht := volume_rootSquare_ne_top (zeroConeArea γ X₀ B₀ B₀' x.1, x.2) M
  rw [ENNReal.div_lt_iff (Or.inl h0) (Or.inl ht), Set.inter_comm] at hxS'
  exact hxS'

/-- **The fraction of a bounded set in the root squares of the measurable area tends to zero, almost surely.** -/
theorem ae_hfrac (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm)
    (hγ : γ ∈ Ioo (0 : ℝ) 2) {μh : Ω → Measure ℂ} (hae : ∀ᵐ ω ∂P, μh ω = zeroConeArea γ X₀ B₀ B₀' ω) :
    ∀ᵐ x ∂P.prod ZeroConeRoot.uniformDyadicLaw, ∀ K : Set ℂ, Bornology.IsBounded K →
      Tendsto (fun m : ℝ≥0 => rootFrac K (μh x.1, x.2) (m : ℝ≥0∞)) atTop (𝓝 0) := by
  have hP : IsProbabilityMeasure P := D.isProbabilityMeasure
  have hlift : ∀ᵐ x ∂(P.prod ZeroConeRoot.uniformDyadicLaw), μh x.1 = zeroConeArea γ X₀ B₀ B₀' x.1 :=
    ZeroConeRoot.ae_prod_fst_of_ae (p := fun ω => μh ω = zeroConeArea γ X₀ B₀ B₀' ω) hae
  filter_upwards [ae_tendsto_rootFraction D hγ, hlift] with x hx hμ K hK
  rw [hμ]
  exact hx K hK

/-- **The levels of the tilted and the original root squares match for large levels, almost surely in the grid.** -/
theorem ae_hlev (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm) {g : ℂ → ℝ}
    (hgc : Continuous g) (hgcs : HasCompactSupport g) (hg0 : ∀ z, 0 ≤ g z) {μh : Ω → Measure ℂ}
    (hfin : ∀ ω, IsFiniteMeasureOnCompacts (μh ω)) :
    ∀ᵐ x ∂P.prod ZeroConeRoot.uniformDyadicLaw, ∃ m₀ : ℝ≥0∞, m₀ ≠ ⊤ ∧ ∀ m : ℝ≥0∞, m₀ ≤ m → m ≠ ⊤ →
      ZeroConeRoot.rootGen (tiltArea g (μh x.1)) x.2 (m + ENNReal.ofReal (tiltConst g (μh x.1))) =
        ZeroConeRoot.rootGen (μh x.1) x.2 m := by
  have hP : IsProbabilityMeasure P := D.isProbabilityMeasure
  filter_upwards [ZeroConeRoot.ae_prod_snd_of_ae (μ := P) ae_system_facts] with x hx
  have := hfin x.1
  obtain ⟨m₀, hm₀, h⟩ := rootGen_tiltArea_eq (μ := μh x.1) hgc hgcs hg0 hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
  exact ⟨m₀, hm₀, h⟩

/-- **A window approximation of the observable of the normalized zero-cone curve.** -/
theorem exists_window_data (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm)
    {Φ : GMSSpace → ℝ} (hΦm : Measurable Φ) {H₀ : GMSSpace} (hK : Measurable (polygonalConfig H₀)) {M : ℝ}
    (hΦb : ∀ H, |Φ H| ≤ M) {a : ℝ} (ha : 0 < a) :
    ∃ (L : ℕ) (F : (Icc (-(L : ℝ)) L → ℂ) × ℝ → ℝ), Measurable F ∧ (∀ y, |F y| ≤ M) ∧
      ∫⁻ p, windowTest Φ H₀ L F (η₀ p.1, p.2) ∂(P.prod zeroConePhase) ≤ ENNReal.ofReal a := by
  have hP : IsProbabilityMeasure P := D.isProbabilityMeasure
  have hη₀ : Measurable η₀ := D.measurable_curves.2.2.1
  have hφ : Measurable fun p : Ω × ℝ => ((curveNormalize (η₀ p.1), p.2) : C(ℝ, ℂ) × ℝ) :=
    (measurable_curveNormalize.comp (f := fun p : Ω × ℝ => η₀ p.1) (hη₀.comp measurable_fst)).prodMk measurable_snd
  have hW : Measurable fun y : C(ℝ, ℂ) × ℝ => phaseObs Φ H₀ y.1 y.2 := measurable_phaseObs hK hΦm
  obtain ⟨L, F, hFm, hFb, hint⟩ := exists_window_approx ((P.prod zeroConePhase).map fun p : Ω × ℝ =>
    ((curveNormalize (η₀ p.1), p.2) : C(ℝ, ℂ) × ℝ)) (fun y => phaseObs Φ H₀ y.1 y.2) hW M (fun y => hΦb _) a ha
  refine ⟨L, F, hFm, hFb, ?_⟩
  have hfm : Measurable fun y : C(ℝ, ℂ) × ℝ =>
      |F (curveWindow (L : ℝ) y.1, y.2) - phaseObs Φ H₀ y.1 y.2| := by
    have h1 : Measurable fun y : C(ℝ, ℂ) × ℝ => F (curveWindow (L : ℝ) y.1, y.2) :=
      hFm.comp (f := fun y : C(ℝ, ℂ) × ℝ => (curveWindow (L : ℝ) y.1, y.2))
        (((measurable_curveWindow (L : ℝ)).comp (f := fun y : C(ℝ, ℂ) × ℝ => y.1) measurable_fst).prodMk
          measurable_snd)
    exact (h1.sub hW).abs
  rw [integral_map hφ.aemeasurable hfm.aestronglyMeasurable] at hint
  have hb : ∀ p : Ω × ℝ, |F (curveWindow (L : ℝ) (curveNormalize (η₀ p.1)), p.2) -
      phaseObs Φ H₀ (curveNormalize (η₀ p.1)) p.2| ≤ 2 * M := fun p => by
    refine (abs_sub _ _).trans ?_
    have := hFb (curveWindow (L : ℝ) (curveNormalize (η₀ p.1)), p.2)
    have h2 : |phaseObs Φ H₀ (curveNormalize (η₀ p.1)) p.2| ≤ M := hΦb _
    linarith
  have hmeas : Measurable fun p : Ω × ℝ =>
      |F (curveWindow (L : ℝ) (curveNormalize (η₀ p.1)), p.2) - phaseObs Φ H₀ (curveNormalize (η₀ p.1)) p.2| :=
    hfm.comp hφ
  have hintg : Integrable (fun p : Ω × ℝ =>
      |F (curveWindow (L : ℝ) (curveNormalize (η₀ p.1)), p.2) - phaseObs Φ H₀ (curveNormalize (η₀ p.1)) p.2|)
      (P.prod zeroConePhase) :=
    Integrable.of_bound hmeas.aestronglyMeasurable (2 * M) (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]; exact hb p)
  unfold windowTest
  rw [← ofReal_integral_eq_lintegral_ofReal hintg (Eventually.of_forall fun p => abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hint.le

end DataLemmas

section DataDefs

variable {Ω : Type} [MeasurableSpace Ω]

/-- The coordinates of the abstract average: the sample and phase, the level, and the grid with the uniform point. -/
abbrev AvgIdx (Ω : Type) : Type := ((Ω × ℝ) × ℝ) × (ZeroConeRoot.DyCoord × (ℝ × ℝ))

/-- The comparison of the observables of the two reparametrized curves, the second one read at the shifted phase. -/
def Yfun (Φ : GMSSpace → ℝ) (H₀ : GMSSpace) (g : ℂ → ℝ) (d : Measure ℂ × C(ℝ, ℂ) → ℝ) (μh : Ω → Measure ℂ)
    (e : Ω → C(ℝ, ℂ)) (s : Ω × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal |phaseObs Φ H₀ (massReparamCurve (tiltArea g (μh s.1)) (e s.1))
      (toIcoMod (zero_lt_one' ℝ) 0 (s.2 + d (μh s.1, e s.1))) -
    phaseObs Φ H₀ (massReparamCurve (μh s.1) (e s.1)) s.2|

/-- The approximation error at the uniform root of the area measure. -/
def Rdata (Φ : GMSSpace → ℝ) (H₀ : GMSSpace) (L : ℕ) (F : (Icc (-(L : ℝ)) L → ℂ) × ℝ → ℝ)
    (μh : Ω → Measure ℂ) (e : Ω → C(ℝ, ℂ)) (x : AvgIdx Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (rootErr Φ H₀ L F (ZeroConeRoot.rootSample (μh x.1.1.1) x.2.1 (ENNReal.ofReal x.1.2) x.2.2)
    (massReparamCurve (μh x.1.1.1) (e x.1.1.1)) x.1.1.2)

/-- The approximation error at the uniform root of the tilted area measure, at the shifted phase. -/
def R'data (Φ : GMSSpace → ℝ) (H₀ : GMSSpace) (L : ℕ) (F : (Icc (-(L : ℝ)) L → ℂ) × ℝ → ℝ) (g : ℂ → ℝ)
    (d : Measure ℂ × C(ℝ, ℂ) → ℝ) (μh : Ω → Measure ℂ) (e : Ω → C(ℝ, ℂ)) (x : AvgIdx Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (rootErr Φ H₀ L F
    (ZeroConeRoot.rootSample (tiltArea g (μh x.1.1.1)) x.2.1 (ENNReal.ofReal x.1.2) x.2.2)
    (massReparamCurve (tiltArea g (μh x.1.1.1)) (e x.1.1.1))
    (toIcoMod (zero_lt_one' ℝ) 0 (x.1.1.2 + d (μh x.1.1.1, e x.1.1.1))))

/-- The good set of the abstract average. -/
def goodData (g : ℂ → ℝ) (b : Bool) (μh : Ω → Measure ℂ) (e : Ω → C(ℝ, ℂ)) (Rad : Ω → ℕ) (Tc : Set Ω) :
    Set (AvgIdx Ω) :=
  {x | x.1.1.1 ∈ Tc ∧ 0 < x.1.2 ∧
    ZeroConeRoot.rootSample (μh x.1.1.1) x.2.1 (ENNReal.ofReal x.1.2) x.2.2 ∈ halfSet (e x.1.1.1) b (Rad x.1.1.1) ∧
    LevelOK g (μh x.1.1.1) x.2.1 x.1.2}

/-- The level condition is measurable jointly in the sample, the grid and the level. -/
theorem measurableSet_levelOK_joint {g : ℂ → ℝ} (hg : Measurable g) (hg0 : ∀ z, 0 ≤ g z) {μh : Ω → Measure ℂ}
    (hμh : Measurable μh) :
    MeasurableSet {x : (Ω × ZeroConeRoot.DyCoord) × ℝ | LevelOK g (μh x.1.1) x.1.2 x.2} := by
  have hA : Measurable fun x : (Ω × ZeroConeRoot.DyCoord) × ℝ => ZeroConeRoot.rootGen (tiltArea g (μh x.1.1)) x.1.2
      (ENNReal.ofReal x.2 + ENNReal.ofReal (tiltConst g (μh x.1.1))) :=
    measurable_rootGen_joint.comp (f := fun x : (Ω × ZeroConeRoot.DyCoord) × ℝ =>
      (((tiltArea g (μh x.1.1), x.1.2) : Measure ℂ × ZeroConeRoot.DyCoord),
        ENNReal.ofReal x.2 + ENNReal.ofReal (tiltConst g (μh x.1.1))))
      ((((measurable_tiltArea hg).comp (hμh.comp (measurable_fst.comp measurable_fst))).prodMk
        (measurable_snd.comp measurable_fst)).prodMk
        ((ENNReal.measurable_ofReal.comp measurable_snd).add (ENNReal.measurable_ofReal.comp
          ((measurable_tiltConst hg hg0).comp (hμh.comp (measurable_fst.comp measurable_fst))))))
  have hB : Measurable fun x : (Ω × ZeroConeRoot.DyCoord) × ℝ =>
      ZeroConeRoot.rootGen (μh x.1.1) x.1.2 (ENNReal.ofReal x.2) :=
    measurable_rootGen_joint.comp (f := fun x : (Ω × ZeroConeRoot.DyCoord) × ℝ =>
      (((μh x.1.1, x.1.2) : Measure ℂ × ZeroConeRoot.DyCoord), ENNReal.ofReal x.2))
      (((hμh.comp (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst)).prodMk
        (ENNReal.measurable_ofReal.comp measurable_snd))
  exact measurableSet_eq_fun hA hB

end DataDefs

section DataMeasurable

variable {Ω : Type} [MeasurableSpace Ω]

theorem tilt_isFiniteMeasureOnCompacts {g : ℂ → ℝ} {C : ℝ} (hgC : ∀ z, g z ≤ C) {ν : Measure ℂ}
    (hν : IsFiniteMeasureOnCompacts ν) : IsFiniteMeasureOnCompacts (tiltArea g ν) :=
  have := hν
  ⟨fun _ hK => tiltArea_lt_top hgC hK⟩

theorem measurable_Yfun {Φ : GMSSpace → ℝ} (hΦm : Measurable Φ) {H₀ : GMSSpace}
    (hK : Measurable (polygonalConfig H₀)) {g : ℂ → ℝ} (hg : Measurable g) {C : ℝ} (hgC : ∀ z, g z ≤ C)
    {d : Measure ℂ × C(ℝ, ℂ) → ℝ} (hd : Measurable d) {μh : Ω → Measure ℂ} (hμh : Measurable μh)
    (hfin : ∀ ω, IsFiniteMeasureOnCompacts (μh ω)) {e : Ω → C(ℝ, ℂ)} (he : Measurable e) :
    Measurable (Yfun Φ H₀ g d μh e) := by
  have hQ : Measurable fun s : Ω × ℝ => massReparamCurve (μh s.1) (e s.1) :=
    measurable_massReparamCurve (μ := fun s : Ω × ℝ => μh s.1) (hμh.comp measurable_fst)
      (fun s => hfin s.1) (L := fun s => e s.1) (he.comp measurable_fst)
  have hQ' : Measurable fun s : Ω × ℝ => massReparamCurve (tiltArea g (μh s.1)) (e s.1) :=
    measurable_massReparamCurve (μ := fun s : Ω × ℝ => tiltArea g (μh s.1))
      ((measurable_tiltArea hg).comp (hμh.comp measurable_fst))
      (fun s => tilt_isFiniteMeasureOnCompacts hgC (hfin s.1)) (L := fun s => e s.1) (he.comp measurable_fst)
  have hθ : Measurable fun s : Ω × ℝ => toIcoMod (zero_lt_one' ℝ) 0 (s.2 + d (μh s.1, e s.1)) :=
    (LatticeProb.DyadicOffset.measurable_toIcoMod (zero_lt_one' ℝ)).comp
      (f := fun s : Ω × ℝ => s.2 + d (μh s.1, e s.1))
      (measurable_snd.add (hd.comp ((hμh.comp measurable_fst).prodMk (he.comp measurable_fst))))
  have hV : Measurable fun y : C(ℝ, ℂ) × ℝ => phaseObs Φ H₀ y.1 y.2 := measurable_phaseObs hK hΦm
  have h1 : Measurable fun s : Ω × ℝ => phaseObs Φ H₀ (massReparamCurve (tiltArea g (μh s.1)) (e s.1))
      (toIcoMod (zero_lt_one' ℝ) 0 (s.2 + d (μh s.1, e s.1))) :=
    hV.comp (f := fun s : Ω × ℝ => ((massReparamCurve (tiltArea g (μh s.1)) (e s.1),
      toIcoMod (zero_lt_one' ℝ) 0 (s.2 + d (μh s.1, e s.1))) : C(ℝ, ℂ) × ℝ)) (hQ'.prodMk hθ)
  have h2 : Measurable fun s : Ω × ℝ => phaseObs Φ H₀ (massReparamCurve (μh s.1) (e s.1)) s.2 :=
    hV.comp (f := fun s : Ω × ℝ => ((massReparamCurve (μh s.1) (e s.1), s.2) : C(ℝ, ℂ) × ℝ))
      (hQ.prodMk measurable_snd)
  have h3 : Measurable fun s : Ω × ℝ => |phaseObs Φ H₀ (massReparamCurve (tiltArea g (μh s.1)) (e s.1))
      (toIcoMod (zero_lt_one' ℝ) 0 (s.2 + d (μh s.1, e s.1))) -
      phaseObs Φ H₀ (massReparamCurve (μh s.1) (e s.1)) s.2| := (h1.sub h2).abs
  exact ENNReal.measurable_ofReal.comp h3

theorem measurable_Rdata {Φ : GMSSpace → ℝ} (hΦm : Measurable Φ) {H₀ : GMSSpace}
    (hK : Measurable (polygonalConfig H₀)) (L : ℕ) {F : (Icc (-(L : ℝ)) L → ℂ) × ℝ → ℝ} (hF : Measurable F)
    {μh : Ω → Measure ℂ} (hμh : Measurable μh) (hfin : ∀ ω, IsFiniteMeasureOnCompacts (μh ω))
    {e : Ω → C(ℝ, ℂ)} (he : Measurable e) : Measurable (Rdata Φ H₀ L F μh e) := by
  have hZ : Measurable fun x : AvgIdx Ω => ZeroConeRoot.rootSample (μh x.1.1.1) x.2.1 (ENNReal.ofReal x.1.2) x.2.2 :=
    measurable_rootSample_joint (N := fun x : AvgIdx Ω => μh x.1.1.1) (q := fun x => x.2.1) (u := fun x => x.2.2)
      (M := fun x => ENNReal.ofReal x.1.2) (hμh.comp (measurable_fst.comp (measurable_fst.comp measurable_fst)))
      measurable_snd.fst measurable_snd.snd (ENNReal.measurable_ofReal.comp (measurable_snd.comp measurable_fst))
  have hQ : Measurable fun x : AvgIdx Ω => massReparamCurve (μh x.1.1.1) (e x.1.1.1) :=
    measurable_massReparamCurve (μ := fun x : AvgIdx Ω => μh x.1.1.1)
      (hμh.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))) (fun x => hfin _)
      (L := fun x => e x.1.1.1) (he.comp (measurable_fst.comp (measurable_fst.comp measurable_fst)))
  exact ENNReal.measurable_ofReal.comp (f := fun x : AvgIdx Ω => rootErr Φ H₀ L F
    (ZeroConeRoot.rootSample (μh x.1.1.1) x.2.1 (ENNReal.ofReal x.1.2) x.2.2)
    (massReparamCurve (μh x.1.1.1) (e x.1.1.1)) x.1.1.2)
    ((measurable_rootErr hΦm hK L hF).comp
      (f := fun x : AvgIdx Ω => (ZeroConeRoot.rootSample (μh x.1.1.1) x.2.1 (ENNReal.ofReal x.1.2) x.2.2,
        massReparamCurve (μh x.1.1.1) (e x.1.1.1), x.1.1.2))
      (hZ.prodMk (hQ.prodMk (measurable_snd.comp (measurable_fst.comp measurable_fst)))))

theorem measurable_R'data {Φ : GMSSpace → ℝ} (hΦm : Measurable Φ) {H₀ : GMSSpace}
    (hK : Measurable (polygonalConfig H₀)) (L : ℕ) {F : (Icc (-(L : ℝ)) L → ℂ) × ℝ → ℝ} (hF : Measurable F)
    {g : ℂ → ℝ} (hg : Measurable g) {C : ℝ} (hgC : ∀ z, g z ≤ C) {d : Measure ℂ × C(ℝ, ℂ) → ℝ}
    (hd : Measurable d) {μh : Ω → Measure ℂ} (hμh : Measurable μh)
    (hfin : ∀ ω, IsFiniteMeasureOnCompacts (μh ω)) {e : Ω → C(ℝ, ℂ)} (he : Measurable e) :
    Measurable (R'data Φ H₀ L F g d μh e) := by
  have hT : Measurable fun x : AvgIdx Ω => tiltArea g (μh x.1.1.1) :=
    (measurable_tiltArea hg).comp (hμh.comp (measurable_fst.comp (measurable_fst.comp measurable_fst)))
  have hZ : Measurable fun x : AvgIdx Ω =>
      ZeroConeRoot.rootSample (tiltArea g (μh x.1.1.1)) x.2.1 (ENNReal.ofReal x.1.2) x.2.2 :=
    measurable_rootSample_joint (N := fun x : AvgIdx Ω => tiltArea g (μh x.1.1.1)) (q := fun x => x.2.1)
      (u := fun x => x.2.2) (M := fun x => ENNReal.ofReal x.1.2) hT
      measurable_snd.fst measurable_snd.snd (ENNReal.measurable_ofReal.comp (measurable_snd.comp measurable_fst))
  have hQ : Measurable fun x : AvgIdx Ω => massReparamCurve (tiltArea g (μh x.1.1.1)) (e x.1.1.1) :=
    measurable_massReparamCurve (μ := fun x : AvgIdx Ω => tiltArea g (μh x.1.1.1)) hT
      (fun x => tilt_isFiniteMeasureOnCompacts hgC (hfin _))
      (L := fun x => e x.1.1.1) (he.comp (measurable_fst.comp (measurable_fst.comp measurable_fst)))
  have hθ : Measurable fun x : AvgIdx Ω =>
      toIcoMod (zero_lt_one' ℝ) 0 (x.1.1.2 + d (μh x.1.1.1, e x.1.1.1)) :=
    (LatticeProb.DyadicOffset.measurable_toIcoMod (zero_lt_one' ℝ)).comp
      (f := fun x : AvgIdx Ω => x.1.1.2 + d (μh x.1.1.1, e x.1.1.1))
      ((measurable_snd.comp (measurable_fst.comp measurable_fst)).add (hd.comp
        ((hμh.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
          (he.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))))))
  exact ENNReal.measurable_ofReal.comp (f := fun x : AvgIdx Ω => rootErr Φ H₀ L F
    (ZeroConeRoot.rootSample (tiltArea g (μh x.1.1.1)) x.2.1 (ENNReal.ofReal x.1.2) x.2.2)
    (massReparamCurve (tiltArea g (μh x.1.1.1)) (e x.1.1.1))
    (toIcoMod (zero_lt_one' ℝ) 0 (x.1.1.2 + d (μh x.1.1.1, e x.1.1.1))))
    ((measurable_rootErr hΦm hK L hF).comp
      (f := fun x : AvgIdx Ω => (ZeroConeRoot.rootSample (tiltArea g (μh x.1.1.1)) x.2.1 (ENNReal.ofReal x.1.2)
        x.2.2, massReparamCurve (tiltArea g (μh x.1.1.1)) (e x.1.1.1),
        toIcoMod (zero_lt_one' ℝ) 0 (x.1.1.2 + d (μh x.1.1.1, e x.1.1.1))))
      (hZ.prodMk (hQ.prodMk hθ)))

theorem measurableSet_goodData {g : ℂ → ℝ} (hg : Measurable g) (hg0 : ∀ z, 0 ≤ g z) (b : Bool)
    {μh : Ω → Measure ℂ} (hμh : Measurable μh) {e : Ω → C(ℝ, ℂ)} (he : Measurable e) {Rad : Ω → ℕ}
    (hRad : Measurable Rad) {Tc : Set Ω} (hTc : MeasurableSet Tc) : MeasurableSet (goodData g b μh e Rad Tc) := by
  have h1 : MeasurableSet {x : AvgIdx Ω | x.1.1.1 ∈ Tc} := hTc.preimage (measurable_fst.comp (measurable_fst.comp
    measurable_fst))
  have h2 : MeasurableSet {x : AvgIdx Ω | 0 < x.1.2} :=
    measurableSet_lt measurable_const (measurable_snd.comp measurable_fst)
  have hZ : Measurable fun x : AvgIdx Ω => ZeroConeRoot.rootSample (μh x.1.1.1) x.2.1 (ENNReal.ofReal x.1.2) x.2.2 :=
    measurable_rootSample_joint (N := fun x : AvgIdx Ω => μh x.1.1.1) (q := fun x => x.2.1) (u := fun x => x.2.2)
      (M := fun x => ENNReal.ofReal x.1.2) (hμh.comp (measurable_fst.comp (measurable_fst.comp measurable_fst)))
      measurable_snd.fst measurable_snd.snd (ENNReal.measurable_ofReal.comp (measurable_snd.comp measurable_fst))
  have h3 : MeasurableSet {x : AvgIdx Ω |
      ZeroConeRoot.rootSample (μh x.1.1.1) x.2.1 (ENNReal.ofReal x.1.2) x.2.2 ∈ halfSet (e x.1.1.1) b (Rad x.1.1.1)} :=
    (measurableSet_mem_halfSet b).preimage (f := fun x : AvgIdx Ω =>
      (((e x.1.1.1, Rad x.1.1.1), ZeroConeRoot.rootSample (μh x.1.1.1) x.2.1 (ENNReal.ofReal x.1.2) x.2.2) :
        (C(ℝ, ℂ) × ℕ) × ℂ))
      (((he.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
        (hRad.comp (measurable_fst.comp (measurable_fst.comp measurable_fst)))).prodMk hZ)
  have h4 : MeasurableSet {x : AvgIdx Ω | LevelOK g (μh x.1.1.1) x.2.1 x.1.2} :=
    (measurableSet_levelOK_joint hg hg0 hμh).preimage (f := fun x : AvgIdx Ω =>
      (((x.1.1.1, x.2.1) : Ω × ZeroConeRoot.DyCoord), x.1.2))
      (((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd.fst).prodMk
        (measurable_snd.comp measurable_fst))
  exact h1.inter (h2.inter (h3.inter h4))

end DataMeasurable

section AverageHyp

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {X X₀ hIG₀ : Ω → Field} {B B' B₀ B₀' : ℝ≥0 → Ω → ℝ} {U : Ω → ℝ}
  {ηL η η₀ : Ω → C(ℝ, ℂ)} {bm : Ω → Path2}

/-- **The data of the averaged comparison.** For a bounded measurable similarity-invariant observable, a smooth
nonnegative tilt, a time half `b`, a measurable version `μh` of the area and a measurable version `d` of the clock
offset, the hypothesis of `lintegral_eq_zero_of_average` holds for the comparison `Yfun` of the observables of the two
reparametrized curves. -/
theorem average_hyp (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm) (hγ : γ ∈ Ioo (0 : ℝ) 2)
    (h1 : ZeroConePairSquareIdentity D hγ) {Φ : GMSSpace → ℝ} (hΦm : Measurable Φ)
    (hΦsim : ∀ (s : ℝ) (u) (hs : 0 < s) (H H' : GMSSpace), IsSimilar s u hs H H' → Φ H' = Φ H) {H₀ : GMSSpace}
    (hK : Measurable (polygonalConfig H₀)) (hcov : PolygonalCodeCovariant H₀) {M : ℝ} (hM : 0 < M)
    (hΦb : ∀ H, |Φ H| ≤ M) {g : ℂ → ℝ} (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (hs : tsupport g ⊆ Metric.ball (0 : ℂ) 1 \ {0}) (hg0 : ∀ z, 0 ≤ g z) (b : Bool) {μh : Ω → Measure ℂ}
    (hμh : Measurable μh) (hfin : ∀ ω, IsFiniteMeasureOnCompacts (μh ω))
    (hae : ∀ᵐ ω ∂P, μh ω = zeroConeArea γ X₀ B₀ B₀' ω) {d : Measure ℂ × C(ℝ, ℂ) → ℝ} (hd : Measurable d)
    (hdcl : ∀ (μ : Measure ℂ) (e : C(ℝ, ℂ)) (φ : ℝ ≃o ℝ), ClockDatum g μ e φ → d (μ, e) = clockOffset g μ e b) :
    ∀ η : ℝ≥0∞, η ≠ 0 → η ≠ ⊤ → ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ δ ≠ ⊤ ∧ ∀ ζ : ℝ≥0∞, ζ ≠ 0 →
      ∃ (R R' : AvgIdx Ω → ℝ≥0∞) (B'' : ℝ≥0∞) (good : Set (AvgIdx Ω)) (a a' : ℝ≥0∞),
        Measurable R ∧ Measurable R' ∧ (∀ x, R' x ≤ B'') ∧ B'' ≠ ⊤ ∧ MeasurableSet good ∧
        (∀ (s : Ω × ℝ) (m : ℝ) (u : ZeroConeRoot.DyCoord × (ℝ × ℝ)), ((s, m), u) ∈ good →
          Yfun Φ H₀ g d μh ηL s ≤ R ((s, m), u) + R' ((s, m + tiltConst g (μh s.1)), u)) ∧
        (∀ m : ℝ, 0 < m → ∫⁻ x, R ((x.1, m), x.2)
          ∂((P.prod zeroConePhase).prod (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)) ≤ a) ∧
        (∀ m : ℝ, 0 < m → ∫⁻ x, R' ((x.1, m), x.2)
          ∂((P.prod zeroConePhase).prod (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)) ≤ a') ∧
        a + a' ≤ ζ ∧
        ∀ᶠ m in atTop, (P.prod zeroConePhase) {s | (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)
          (Prod.mk (s, m) ⁻¹' good) < δ} ≤ η := by
  intro η hη0 hηtop
  have hP : IsProbabilityMeasure P := D.isProbabilityMeasure
  have hηLm : Measurable ηL := D.measurable_curves.1
  have hgm : Measurable g := hg.continuous.measurable
  have hgcs : HasCompactSupport g :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (isClosed_tsupport _)
      (hs.trans fun z hz => Metric.ball_subset_closedBall hz.1)
  obtain ⟨C, hC⟩ := hgcs.exists_bound_of_continuous hg.continuous
  have hgC : ∀ z, g z ≤ C := fun z => (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC z)
  have hg1 : ∀ z : ℂ, 1 ≤ ‖z‖ → g z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun hmem => by
      have := (hs hmem).1
      rw [Metric.mem_ball, dist_zero_right] at this
      linarith
  -- the almost sure facts
  have hfacts : ∀ᵐ ω ∂P, ∃ φ φ' : ℝ ≃o ℝ, ClockDatum g (μh ω) (ηL ω) φ ∧ IsTiltParam g (μh ω) (ηL ω) φ' ∧
      massReparamCurve (μh ω) (ηL ω) = timeChange (ηL ω) φ ∧
      massReparamCurve (tiltArea g (μh ω)) (ηL ω) = timeChange (ηL ω) φ' ∧
      ∀ s t : ℝ, s ≤ t → volume (ηL ω '' Icc s t) = ENNReal.ofReal (t - s) := by
    filter_upwards [ae_clockDatum D hγ hfin hae hg.continuous hgcs] with ω hω
    obtain ⟨φ, φ', Hd, hφ', hq, hq', -, hvol⟩ := hω
    exact ⟨φ, φ', Hd, hφ', hq, hq', hvol⟩
  obtain ⟨T, hTsub, hTm, hT0⟩ := exists_measurable_superset_of_null (ae_iff.1 hfacts)
  have hTc : MeasurableSet Tᶜ := hTm.compl
  -- the parameters of the covering fraction
  have hηr : 0 < η.toReal := ENNReal.toReal_pos hη0 hηtop
  have hε₀ : 0 < η.toReal / 4 := by positivity
  obtain ⟨δ₁, hδ₁, hF⟩ := exists_rootFrac_lt_le D hγ hae b hε₀
  have hfrac := ae_hfrac D hγ hae
  have hlev := ae_hlev D hg.continuous hgcs hg0 hfin
  have hvol : ∀ᵐ ω ∂P, ∀ s t : ℝ, s ≤ t → volume (ηL ω '' Icc s t) = ENNReal.ofReal (t - s) := by
    filter_upwards [hfacts] with ω hω
    obtain ⟨φ, φ', -, -, -, -, hv⟩ := hω
    exact hv
  refine ⟨ENNReal.ofReal (δ₁ / 4), (ENNReal.ofReal_pos.2 (by positivity)).ne', ENNReal.ofReal_ne_top,
    fun ζ hζ0 => ?_⟩
  -- the accuracy of the approximation
  have hmin0 : min ζ 1 ≠ 0 := by
    intro h
    rcases min_eq_iff.1 h with ⟨h1', -⟩ | ⟨h1', -⟩
    · exact hζ0 h1'
    · exact one_ne_zero h1'
  have hmintop : min ζ 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hζpos : 0 < (min ζ 1).toReal := ENNReal.toReal_pos hmin0 hmintop
  have hζle : ENNReal.ofReal (min ζ 1).toReal ≤ ζ := by
    rw [ENNReal.ofReal_toReal hmintop]
    exact min_le_left _ _
  obtain ⟨δ', hδ', hTilt⟩ := lintegral_rootErr_tilt_le D hγ hg hs hgcs hΦm hK hM hΦb hμh hfin hae hd
    ((min ζ 1).toReal / 2) (by positivity)
  have hapos : 0 < min δ' ((min ζ 1).toReal / 2) := lt_min hδ' (by positivity)
  obtain ⟨L, F, hFm, hFb, hwin⟩ := exists_window_data D hΦm hK hΦb hapos
  -- the radius
  obtain ⟨Rw, hRwm, hRw0, hRw⟩ := exists_measurable_windowRadius hgm hg1 ((L : ℝ) + 1)
  set Rad : Ω → ℕ := fun ω => ⌈Rw (μh ω, ηL ω)⌉₊ with hRaddef
  have hRad : Measurable Rad := Nat.measurable_ceil.comp (hRwm.comp (hμh.prodMk hηLm))
  have hH2 : ∀ m : ℝ, 0 < m → ∫⁻ x, Rdata Φ H₀ L F μh ηL ((x.1, m), x.2)
      ∂((P.prod zeroConePhase).prod (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)) ≤
      ENNReal.ofReal (min δ' ((min ζ 1).toReal / 2)) := fun m hm =>
    lintegral_rootErr_le D hγ h1 hΦm hΦsim hK hcov L hFm hfin hae hwin m hm
  refine ⟨Rdata Φ H₀ L F μh ηL, R'data Φ H₀ L F g d μh ηL, ENNReal.ofReal (2 * M), goodData g b μh ηL Rad Tᶜ,
    ENNReal.ofReal (min δ' ((min ζ 1).toReal / 2)), ENNReal.ofReal ((min ζ 1).toReal / 2),
    measurable_Rdata hΦm hK L hFm hμh hfin hηLm, measurable_R'data hΦm hK L hFm hgm hgC hd hμh hfin hηLm,
    fun x => ENNReal.ofReal_le_ofReal (rootErr_le_two_mul hFb hΦb _ _ _), ENNReal.ofReal_ne_top,
    measurableSet_goodData hgm hg0 b hμh hηLm hRad hTc, ?_, hH2, fun m hm => ?_, ?_, ?_⟩
  · -- the pointwise comparison
    intro s m u hx
    obtain ⟨hTcs, hm, hz, hl⟩ := hx
    have hPf : ∃ φ φ' : ℝ ≃o ℝ, ClockDatum g (μh s.1) (ηL s.1) φ ∧ IsTiltParam g (μh s.1) (ηL s.1) φ' ∧
        massReparamCurve (μh s.1) (ηL s.1) = timeChange (ηL s.1) φ ∧
        massReparamCurve (tiltArea g (μh s.1)) (ηL s.1) = timeChange (ηL s.1) φ' ∧
        ∀ s' t : ℝ, s' ≤ t → volume (ηL s.1 '' Icc s' t) = ENNReal.ofReal (t - s') := by
      by_contra hcon
      exact hTcs (hTsub hcon)
    obtain ⟨φ, φ', Hd, hφ', hq, hq', -⟩ := hPf
    have hdd : d (μh s.1, ηL s.1) = clockOffset g (μh s.1) (ηL s.1) b := hdcl _ _ _ Hd
    have hWA : WindowAgree g (μh s.1) (ηL s.1) φ φ' ((L : ℝ) + 1) (Rw (μh s.1, ηL s.1)) :=
      hRw (μh s.1) (ηL s.1) φ φ' Hd hφ'
    have hcmp := abs_phaseObs_sub_le_of_good Φ H₀ L F Hd hq hq' hWA b (n := Rad s.1)
      (Nat.le_ceil _) hz s.2
    have hDnn : 0 ≤ tiltConst g (μh s.1) := tiltConst_nonneg hg0 _
    have hlev' : ZeroConeRoot.rootSample (tiltArea g (μh s.1)) u.1
        (ENNReal.ofReal (m + tiltConst g (μh s.1))) u.2 =
        ZeroConeRoot.rootSample (μh s.1) u.1 (ENNReal.ofReal m) u.2 := by
      unfold ZeroConeRoot.rootSample
      rw [ENNReal.ofReal_add hm.le hDnn]
      unfold LevelOK at hl
      rw [hl]
    unfold Yfun R'data Rdata
    simp only [hdd]
    rw [hlev']
    refine le_trans (ENNReal.ofReal_le_ofReal hcmp) ?_
    rw [ENNReal.ofReal_add (rootErr_nonneg _ _ _ _ _ _ _) (rootErr_nonneg _ _ _ _ _ _ _)]
  · -- the tilted error
    refine hTilt L F hFm hFb m hm ((hH2 m hm).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
  · -- the sum of the bounds
    calc ENNReal.ofReal (min δ' ((min ζ 1).toReal / 2)) + ENNReal.ofReal ((min ζ 1).toReal / 2)
        ≤ ENNReal.ofReal ((min ζ 1).toReal / 2) + ENNReal.ofReal ((min ζ 1).toReal / 2) := by
          gcongr
          exact min_le_right _ _
      _ = ENNReal.ofReal (min ζ 1).toReal := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
      _ ≤ ζ := hζle
  · -- the tail
    have htail := tail_bound (P := P) hgm hg0 hμh hηLm hRad b hvol hfrac hlev hδ₁ hF (ε' := η.toReal / 2)
      (by positivity)
    filter_upwards [htail, eventually_gt_atTop 0] with m hm hm0
    have hsub : {s : Ω × ℝ | (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)
        (Prod.mk (s, m) ⁻¹' goodData g b μh ηL Rad Tᶜ) < ENNReal.ofReal (δ₁ / 4)} ⊆
        ({ω | (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw) (goodSec g μh ηL b Rad ω m) <
          ENNReal.ofReal (δ₁ / 4)} ×ˢ (univ : Set ℝ)) ∪ (T ×ˢ (univ : Set ℝ)) := by
      rintro ⟨ω, θ⟩ hs'
      by_cases hω : ω ∈ T
      · exact Or.inr ⟨hω, trivial⟩
      · refine Or.inl ⟨?_, trivial⟩
        have hsec : Prod.mk (((ω, θ) : Ω × ℝ), m) ⁻¹' goodData g b μh ηL Rad Tᶜ = goodSec g μh ηL b Rad ω m := by
          ext x
          simp only [mem_preimage, goodData, goodSec, mem_ofPred_eq, mem_compl_iff, hω, not_false_eq_true,
            true_and, hm0]
        have hs'' : (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)
            (Prod.mk (((ω, θ) : Ω × ℝ), m) ⁻¹' goodData g b μh ηL Rad Tᶜ) < ENNReal.ofReal (δ₁ / 4) := hs'
        rw [hsec] at hs''
        exact hs''
    have hPT : P T = 0 := hT0
    calc (P.prod zeroConePhase) {s : Ω × ℝ | (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)
          (Prod.mk (s, m) ⁻¹' goodData g b μh ηL Rad Tᶜ) < ENNReal.ofReal (δ₁ / 4)}
        ≤ (P.prod zeroConePhase) (({ω | (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)
          (goodSec g μh ηL b Rad ω m) < ENNReal.ofReal (δ₁ / 4)} ×ˢ (univ : Set ℝ)) ∪ (T ×ˢ (univ : Set ℝ))) :=
          measure_mono hsub
      _ ≤ (P.prod zeroConePhase) ({ω | (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)
          (goodSec g μh ηL b Rad ω m) < ENNReal.ofReal (δ₁ / 4)} ×ˢ (univ : Set ℝ)) +
          (P.prod zeroConePhase) (T ×ˢ (univ : Set ℝ)) := measure_union_le _ _
      _ ≤ (2 * ENNReal.ofReal (η.toReal / 4) + ENNReal.ofReal (η.toReal / 2)) + 0 := by
          rw [Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, mul_one, hPT]
          gcongr
      _ = η := by
          rw [add_zero, two_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          have : η.toReal / 4 + η.toReal / 4 + η.toReal / 2 = η.toReal := by ring
          rw [this, ENNReal.ofReal_toReal hηtop]

end AverageHyp

section Main

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {X X₀ hIG₀ : Ω → Field} {B B' B₀ B₀' : ℝ≥0 → Ω → ℝ} {U : Ω → ℝ}
  {ηL η η₀ : Ω → C(ℝ, ℂ)} {bm : Ω → Path2}

/-- **The two-clock equality from the exact rerooting identity** (steps 1-3 of the comparison of the two quantum
clocks of the Lebesgue-parametrized curve, Gwynne-Miller-Sheffield, arXiv:1705.11161v5, proof of Proposition 3.1,
p. 23). Assume that the polygonal configuration is measurable and covariant under the coordinate changes of the
curve, and that the zero-cone curve recentred at its first visit to the uniform root of a capped square, with the phase
shifted by that visit time, has the law of the curve and the phase for test functions invariant under dilations
(`ZeroConePairSquareIdentity`). Then for every bounded measurable similarity-invariant observable, every smooth
nonnegative bump `g` supported in the punctured unit disk and each time tail `b`, the observable of the curve
reparametrized by the tilted area measure, read at the phase shifted by the clock offset of the tail, is almost
surely the observable of the zero-cone curve. -/
theorem zeroConeTiltPhaseEquality_of_pairSquareIdentity
    (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm) (hγ : γ ∈ Ioo (0 : ℝ) 2)
    (H₀ : GMSSpace) (hK : Measurable (polygonalConfig H₀)) (hsim : PolygonalCodeCovariant H₀)
    (h1 : ZeroConePairSquareIdentity D hγ) : ZeroConeTiltPhaseEquality D hγ H₀ := by
  intro Φ hΦm ⟨M₀, hM₀⟩ hΦsim g hg hs hg0 b
  have hP : IsProbabilityMeasure P := D.isProbabilityMeasure
  have hηLm : Measurable ηL := D.measurable_curves.1
  have hgm : Measurable g := hg.continuous.measurable
  have hgcs : HasCompactSupport g :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (isClosed_tsupport _)
      (hs.trans fun z hz => Metric.ball_subset_closedBall hz.1)
  obtain ⟨C, hC⟩ := hgcs.exists_bound_of_continuous hg.continuous
  have hgC : ∀ z, g z ≤ C := fun z => (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC z)
  set M : ℝ := max M₀ 1 with hMdef
  have hM : 0 < M := lt_max_of_lt_right one_pos
  have hΦb : ∀ H, |Φ H| ≤ M := fun H => (hM₀ H).trans (le_max_left _ _)
  obtain ⟨μh, hμh, hfin, hae⟩ := exists_measurable_area D hγ
  obtain ⟨dall, hdm, hdcl⟩ := exists_measurable_clockOffset hgm
  have hdb : Measurable (dall b) := hdm b
  have hYm := measurable_Yfun hΦm hK hgm hgC hdb hμh hfin hηLm
  have hV : ∀ (q : C(ℝ, ℂ)) (t : ℝ), |phaseObs Φ H₀ q t| ≤ M := fun q t => hΦb _
  have hYB : ∀ s, Yfun Φ H₀ g (dall b) μh ηL s ≤ ENNReal.ofReal (2 * M) := fun s => by
    unfold Yfun
    refine ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans ?_)
    have := hV (massReparamCurve (tiltArea g (μh s.1)) (ηL s.1))
      (toIcoMod (zero_lt_one' ℝ) 0 (s.2 + dall b (μh s.1, ηL s.1)))
    have := hV (massReparamCurve (μh s.1) (ηL s.1)) s.2
    linarith
  have hDm : Measurable fun s : Ω × ℝ => tiltConst g (μh s.1) :=
    (measurable_tiltConst hgm hg0).comp (hμh.comp measurable_fst)
  have hint := lintegral_eq_zero_of_average (P.prod zeroConePhase)
    (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw) (Y := Yfun Φ H₀ g (dall b) μh ηL) hYm
    (B := ENNReal.ofReal (2 * M)) ENNReal.ofReal_ne_top hYB hDm (fun s => tiltConst_nonneg hg0 _)
    (average_hyp D hγ h1 hΦm hΦsim hK hsim hM hΦb hg hs hg0 b hμh hfin hae hdb
      (fun μ e φ H => hdcl b μ e φ H))
  have hae0 := (lintegral_eq_zero_iff hYm).1 hint
  have hfacts : ∀ᵐ ω ∂P, massReparamCurve (μh ω) (ηL ω) = η₀ ω ∧
      dall b (μh ω, ηL ω) = clockOffset g (μh ω) (ηL ω) b := by
    filter_upwards [ae_clockDatum D hγ hfin hae hg.continuous hgcs] with ω hω
    obtain ⟨φ, φ', Hd, hφ', hq, hq', hφη, hvol⟩ := hω
    refine ⟨?_, hdcl b _ _ φ Hd⟩
    rw [hq]
    ext t
    exact (hφη t).symm
  have hlift : ∀ᵐ p ∂(P.prod zeroConePhase), massReparamCurve (μh p.1) (ηL p.1) = η₀ p.1 ∧
      dall b (μh p.1, ηL p.1) = clockOffset g (μh p.1) (ηL p.1) b ∧ μh p.1 = zeroConeArea γ X₀ B₀ B₀' p.1 :=
    ZeroConeRoot.ae_prod_fst_of_ae (p := fun ω => massReparamCurve (μh ω) (ηL ω) = η₀ ω ∧
      dall b (μh ω, ηL ω) = clockOffset g (μh ω) (ηL ω) b ∧ μh ω = zeroConeArea γ X₀ B₀ B₀' ω)
      (by filter_upwards [hfacts, hae] with ω h1' h2'; exact ⟨h1'.1, h1'.2, h2'⟩)
  filter_upwards [hae0, hlift] with p hp ⟨hQ, hdd, hμ⟩
  have hp' : Yfun Φ H₀ g (dall b) μh ηL p = 0 := hp
  unfold Yfun at hp'
  have habs : |phaseObs Φ H₀ (massReparamCurve (tiltArea g (μh p.1)) (ηL p.1))
        (toIcoMod (zero_lt_one' ℝ) 0 (p.2 + dall b (μh p.1, ηL p.1))) -
      phaseObs Φ H₀ (massReparamCurve (μh p.1) (ηL p.1)) p.2| ≤ 0 := by
    have := ENNReal.ofReal_eq_zero.1 hp'
    exact this
  have heq := abs_nonpos_iff.1 habs
  rw [hQ, hdd] at heq
  have heq' := sub_eq_zero.1 heq
  rw [hμ] at heq'
  exact heq'

/-- **The two-clock equality, without the covariance hypothesis.** The covariance of the polygonal configuration of a
curve under the coordinate changes is a theorem (`polygonalCodeCovariant`). -/
theorem zeroConeTiltPhaseEquality_of_pairSquareIdentity'
    (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm) (hγ : γ ∈ Ioo (0 : ℝ) 2)
    (H₀ : GMSSpace) (hK : Measurable (polygonalConfig H₀)) (h1 : ZeroConePairSquareIdentity D hγ) :
    ZeroConeTiltPhaseEquality D hγ H₀ :=
  zeroConeTiltPhaseEquality_of_pairSquareIdentity D hγ H₀ hK (polygonalCodeCovariant H₀) h1

end Main

end MatedCRT.ZeroConePolygonal
