import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawShrink
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawPartition
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawHelpers
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawDefs
import LatticeProb.Prob.GaussianConcentrationAndLogSobolev.GaussianShiftTotalVariation

/-!
# Re-rooting at the uniform point of the capped square

For the approximating field `H = X + A (1 + v)` of the law clause of Gwynne–Miller–Sheffield
(arXiv:1705.11161, Lemma A.4), a base point `w = boxPoint u` uniform on the box `[−1/4, 1/4)²`, an
independent uniform dyadic system `D` and an independent uniform point `U ∈ [0, 1)²`, replacing `w` by the
point `cellPoint (cellAt (areaMap γ H) D m w) U` of the capped square of `w` changes the law of any
observable of `(H, root)` by at most twice the probability that the capped square at `w` is missing or not
contained in the box.

This corresponds to the step of the proof of Lemma A.4 of Gwynne–Miller–Sheffield (arXiv:1705.11161, pp. 38–39)
in which the base point, uniform and independent of the dyadic system, is replaced by a uniform point of its capped
square. The printed proof states it for the conditional law of the base point given the rerooted field and the
capped square. Here the conditioning is on the field `H` and the dyadic system `D` (the proof fixes `(X, v, D)`
and integrates over the base point): the laws of an observable of `(H, root)` at `w` and at the uniform point of
the capped square of `w` differ by at most `2 P (¬ capGood)` (`tvDist_map_cellPoint_le`). This departs from the
printed conditioning.

## Main statements

* `ZeroConeLaw.measurableSet_capGood`: the good event `capGood` is measurable.
* `ZeroConeLaw.tvDist_map_cellPoint_le`: the total variation bound `2 P (¬ capGood)` between the laws of the
  observable at the base point and at the uniform point of its capped square.

The proof fixes `(X, v, D)`, reduces the integral over the base point to the box, where
`abs_setIntegral_sub_setIntegral_cellPoint_le` applies, and integrates over `(X, v, D)`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace MatedCRT.ZeroConeLaw

open MatedCRTHarmonic MatedCRTHarmonic.MatedCRT ConeAreaCovariance
open ZeroConeRoot (DyCoord uniformDyadicLaw unifSquareLaw)
open LatticeProb.DyadicOffset (dyadicSquares IsOffGrid IsCompatible gridFloor gridPoints squareAt
  cornerSquare unifIco)
open LatticeProb.CappedSquare (IsCappedSquare)

namespace Fubini

/-! ### Squares -/

/-- A square of nonnegative side is contained in another square exactly when its corners are. -/
theorem cornerSquare_subset_iff {a b ℓ a' b' ℓ' : ℝ} (hℓ : 0 ≤ ℓ) :
    cornerSquare a b ℓ ⊆ cornerSquare a' b' ℓ' ↔
      a' ≤ a ∧ a + ℓ ≤ a' + ℓ' ∧ b' ≤ b ∧ b + ℓ ≤ b' + ℓ' := by
  constructor
  · intro h
    have h₁ : (⟨a, b⟩ : ℂ) ∈ cornerSquare a b ℓ :=
      ⟨le_rfl, le_add_of_nonneg_right hℓ, le_rfl, le_add_of_nonneg_right hℓ⟩
    have h₂ : (⟨a + ℓ, b + ℓ⟩ : ℂ) ∈ cornerSquare a b ℓ :=
      ⟨le_add_of_nonneg_right hℓ, le_rfl, le_add_of_nonneg_right hℓ, le_rfl⟩
    obtain ⟨q1, -, q3, -⟩ := LatticeProb.DyadicOffset.mem_cornerSquare.1 (h h₁)
    obtain ⟨-, q2, -, q4⟩ := LatticeProb.DyadicOffset.mem_cornerSquare.1 (h h₂)
    exact ⟨q1, q2, q3, q4⟩
  · rintro ⟨h1, h2, h3, h4⟩ z hz
    obtain ⟨hz1, hz2, hz3, hz4⟩ := LatticeProb.DyadicOffset.mem_cornerSquare.1 hz
    exact LatticeProb.DyadicOffset.mem_cornerSquare.2
      ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- A square of nonnegative side is contained in the box exactly when its corners are. -/
theorem cornerSquare_subset_baseBox_iff {a b ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    cornerSquare a b ℓ ⊆ baseBox ↔
      -(1 / 4 : ℝ) ≤ a ∧ a + ℓ < 1 / 4 ∧ -(1 / 4 : ℝ) ≤ b ∧ b + ℓ < 1 / 4 := by
  constructor
  · intro h
    have h₁ : (⟨a, b⟩ : ℂ) ∈ cornerSquare a b ℓ :=
      ⟨le_rfl, le_add_of_nonneg_right hℓ, le_rfl, le_add_of_nonneg_right hℓ⟩
    have h₂ : (⟨a + ℓ, b + ℓ⟩ : ℂ) ∈ cornerSquare a b ℓ :=
      ⟨le_add_of_nonneg_right hℓ, le_rfl, le_add_of_nonneg_right hℓ, le_rfl⟩
    obtain ⟨q1, -, q3, -⟩ := h h₁
    obtain ⟨-, q2, -, q4⟩ := h h₂
    exact ⟨q1, q2, q3, q4⟩
  · rintro ⟨h1, h2, h3, h4⟩ z hz
    obtain ⟨hz1, hz2, hz3, hz4⟩ := LatticeProb.DyadicOffset.mem_cornerSquare.1 hz
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The box is contained in the closed square `[−1/4, 1/4]²`. -/
theorem baseBox_subset_cornerSquare :
    baseBox ⊆ cornerSquare (-(1 / 4 : ℝ)) (-(1 / 4 : ℝ)) (1 / 2) := by
  rintro z ⟨h1, h2, h3, h4⟩
  exact LatticeProb.DyadicOffset.mem_cornerSquare.2 ⟨h1, by linarith, h3, by linarith⟩

theorem measurableSet_baseBox : MeasurableSet baseBox :=
  (measurableSet_le measurable_const Complex.measurable_re).inter
    ((measurableSet_lt Complex.measurable_re measurable_const).inter
      ((measurableSet_le measurable_const Complex.measurable_im).inter
        (measurableSet_lt Complex.measurable_im measurable_const)))

theorem volume_baseBox_ne_top : volume baseBox ≠ ⊤ :=
  ne_top_of_le_ne_top
    (LatticeProb.DyadicOffset.isCompact_cornerSquare (-(1 / 4 : ℝ)) (-(1 / 4 : ℝ)) (1 / 2)).measure_lt_top.ne
    (measure_mono baseBox_subset_cornerSquare)

/-! ### The base point -/

/-- The closed square `[−1/4, 1/4]²` and the box differ by a null set. -/
theorem cornerSquare_ae_eq_baseBox :
    cornerSquare (-(1 / 4 : ℝ)) (-(1 / 4 : ℝ)) (1 / 2) =ᵐ[volume] baseBox := by
  refine ae_eq_set.2 ⟨?_, by rw [sdiff_eq_empty.2 baseBox_subset_cornerSquare, measure_empty]⟩
  refine measure_mono_null (t := Complex.re ⁻¹' {1 / 4} ∪ Complex.im ⁻¹' {1 / 4}) ?_
    (measure_union_null
      (LatticeProb.DyadicOffset.volume_re_preimage_of_countable (countable_singleton _))
      (LatticeProb.DyadicOffset.volume_im_preimage_of_countable (countable_singleton _)))
  rintro z ⟨hz, hzb⟩
  obtain ⟨h1, h2, h3, h4⟩ := LatticeProb.DyadicOffset.mem_cornerSquare.1 hz
  by_contra hne
  simp only [mem_union, mem_preimage, mem_singleton_iff, not_or] at hne
  exact hzb ⟨h1, lt_of_le_of_ne (by linarith) hne.1, h3, lt_of_le_of_ne (by linarith) hne.2⟩

/-- **The base point `boxPoint u`, `u` uniform on `[0, 1)²`, is uniform on the box**: its law is `4` times
Lebesgue measure restricted to `[−1/4, 1/4)²`. This is `map_unifSquareLaw_affine` for the corner `−1/4 − i/4`
and the side `1/2`. -/
theorem map_boxPoint_unifSquareLaw :
    unifSquareLaw.map boxPoint = (4 : ℝ≥0∞) • volume.restrict baseBox := by
  have e : boxPoint = fun u : ℝ × ℝ => (((-(1 / 4 : ℝ) + (1 / 2 : ℝ) * u.1 : ℝ) : ℂ)) +
      (((-(1 / 4 : ℝ) + (1 / 2 : ℝ) * u.2 : ℝ) : ℂ)) * Complex.I := by
    funext u
    have h1 : (u.1 - 1 / 2) / 2 = -(1 / 4 : ℝ) + (1 / 2 : ℝ) * u.1 := by ring
    have h2 : (u.2 - 1 / 2) / 2 = -(1 / 4 : ℝ) + (1 / 2 : ℝ) * u.2 := by ring
    simp only [boxPoint, h1, h2]
  have hc : (volume (cornerSquare (-(1 / 4 : ℝ)) (-(1 / 4 : ℝ)) (1 / 2)))⁻¹ = 4 := by
    rw [LatticeProb.DyadicOffset.volume_cornerSquare,
      ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 1 / 2 by norm_num),
      ← ENNReal.ofReal_inv_of_pos (show (0 : ℝ) < 1 / 2 * (1 / 2) by norm_num)]
    norm_num
  rw [e, map_unifSquareLaw_affine (-(1 / 4 : ℝ)) (-(1 / 4 : ℝ)) (by norm_num : (0 : ℝ) < 1 / 2), hc,
    Measure.restrict_congr_set cornerSquare_ae_eq_baseBox]

/-- The integral against the law of the base point is `4` times the integral over the box. -/
theorem integral_comp_boxPoint {F : ℂ → ℝ} (hF : Measurable F) :
    ∫ u, F (boxPoint u) ∂unifSquareLaw = 4 * ∫ w in baseBox, F w := by
  rw [← integral_map measurable_boxPoint.aemeasurable hF.aestronglyMeasurable,
    map_boxPoint_unifSquareLaw, integral_smul_measure]
  simp

/-! ### The event at a point -/

/-- **The good event at a point**: `w` lies on no grid line of the dyadic system `D`, and the capped square of
mass `m` of the area measure of `H` at `w` exists and lies in the box. For `H = approxField A y.1`,
`D = y.2` and `w = boxPoint y.1.2.1` this is `capGood γ m A y`. -/
def goodPt (γ : ℝ) (m : ℝ≥0∞) (H : Field) (D : DyCoord) (w : ℂ) : Prop :=
  IsOffGrid D.1 D.2.1 D.2.2 w ∧
    ∃ S, IsCappedSquare (dyadicSquares D.1 D.2.1 D.2.2) ⇑(areaMap γ H) m w S ∧ S ⊆ baseBox

/-- The area map of every field is finite on compact sets (it is `0` off the good set). -/
theorem areaMap_lt_top_compact (γ : ℝ) (H : Field) : ∀ K : Set ℂ, IsCompact K → areaMap γ H K < ⊤ := by
  by_cases h : H ∈ goodSet γ
  · exact areaMap_lt_top_of_mem_goodSet h
  · rw [areaMap_of_not_mem h]
    intro K _
    simp

/-- At an off-grid point, the capped square is one of the squares `squareAt j w` of the chain. -/
theorem goodPt_iff_squareAt {γ : ℝ} {m : ℝ≥0∞} {H : Field} {D : DyCoord} {w : ℂ} :
    goodPt γ m H D w ↔ IsOffGrid D.1 D.2.1 D.2.2 w ∧ ∃ j : ℤ, chainMassAt (areaMap γ H) D j w ≤ m ∧
      squareAt D.1 D.2.1 D.2.2 j w ⊆ baseBox ∧
      ∀ j' : ℤ, chainMassAt (areaMap γ H) D j' w ≤ m →
        squareAt D.1 D.2.1 D.2.2 j' w ⊆ squareAt D.1 D.2.1 D.2.2 j w := by
  have hcm : ∀ j : ℤ, chainMassAt (areaMap γ H) D j w = areaMap γ H (squareAt D.1 D.2.1 D.2.2 j w) := by
    intro j
    rw [chainMassAt, ZeroConeRoot.sqMass_eq (areaMap_lt_top_compact γ H), squareAt]
  refine and_congr_right fun hw => ?_
  constructor
  · rintro ⟨S, hS, hSb⟩
    obtain ⟨j, rfl⟩ := LatticeProb.DyadicOffset.eq_squareAt_of_mem hw hS.mem_family hS.mem
    refine ⟨j, ?_, hSb, fun j' hj' => ?_⟩
    · rw [hcm]
      exact hS.mass_le
    · rw [hcm] at hj'
      exact hS.subset (LatticeProb.DyadicOffset.squareAt_mem_dyadicSquares j' w)
        (LatticeProb.DyadicOffset.mem_squareAt j' w) hj'
  · rintro ⟨j, hj, hb, hmax⟩
    refine ⟨squareAt D.1 D.2.1 D.2.2 j w, ⟨⟨LatticeProb.DyadicOffset.squareAt_mem_dyadicSquares j w,
      LatticeProb.DyadicOffset.mem_squareAt j w, by rw [← hcm]; exact hj⟩, ?_⟩, hb⟩
    rintro S' ⟨hS'f, hwS', hmS'⟩
    obtain ⟨j', rfl⟩ := LatticeProb.DyadicOffset.eq_squareAt_of_mem hw hS'f hwS'
    exact hmax j' (by rw [hcm]; exact hmS')

/-- The event at a point in terms of the corners of the squares of the chain. -/
theorem goodPt_iff_corner {γ : ℝ} {m : ℝ≥0∞} {H : Field} {D : DyCoord} {w : ℂ} :
    goodPt γ m H D w ↔ IsOffGrid D.1 D.2.1 D.2.2 w ∧ ∃ j : ℤ, chainMassAt (areaMap γ H) D j w ≤ m ∧
      (-(1 / 4 : ℝ) ≤ gridFloor D.1 D.2.1 j w.re ∧
        gridFloor D.1 D.2.1 j w.re + (2 : ℝ) ^ (D.1 + (j : ℝ)) < 1 / 4 ∧
        -(1 / 4 : ℝ) ≤ gridFloor D.1 D.2.2 j w.im ∧
        gridFloor D.1 D.2.2 j w.im + (2 : ℝ) ^ (D.1 + (j : ℝ)) < 1 / 4) ∧
      ∀ j' : ℤ, chainMassAt (areaMap γ H) D j' w ≤ m →
        (gridFloor D.1 D.2.1 j w.re ≤ gridFloor D.1 D.2.1 j' w.re ∧
          gridFloor D.1 D.2.1 j' w.re + (2 : ℝ) ^ (D.1 + (j' : ℝ)) ≤
            gridFloor D.1 D.2.1 j w.re + (2 : ℝ) ^ (D.1 + (j : ℝ)) ∧
          gridFloor D.1 D.2.2 j w.im ≤ gridFloor D.1 D.2.2 j' w.im ∧
          gridFloor D.1 D.2.2 j' w.im + (2 : ℝ) ^ (D.1 + (j' : ℝ)) ≤
            gridFloor D.1 D.2.2 j w.im + (2 : ℝ) ^ (D.1 + (j : ℝ))) := by
  rw [goodPt_iff_squareAt]
  refine and_congr_right fun _ => exists_congr fun j => and_congr Iff.rfl (and_congr ?_ ?_)
  · exact cornerSquare_subset_baseBox_iff (Real.rpow_nonneg two_pos.le _)
  · refine forall_congr' fun j' => imp_congr Iff.rfl ?_
    exact cornerSquare_subset_iff (Real.rpow_nonneg two_pos.le _)

/-- The predicate "a capped square in the box exists" is measurable in the data of the chain. -/
theorem measurable_pred_cap {P : Type*} [MeasurableSpace P] {M : ℤ → P → ℝ≥0∞} {a b ℓ : ℤ → P → ℝ}
    (hM : ∀ j, Measurable (M j)) (ha : ∀ j, Measurable (a j)) (hb : ∀ j, Measurable (b j))
    (hℓ : ∀ j, Measurable (ℓ j)) (m : ℝ≥0∞) :
    Measurable fun p : P => ∃ j : ℤ, M j p ≤ m ∧
      (-(1 / 4 : ℝ) ≤ a j p ∧ a j p + ℓ j p < 1 / 4 ∧ -(1 / 4 : ℝ) ≤ b j p ∧ b j p + ℓ j p < 1 / 4) ∧
      ∀ j' : ℤ, M j' p ≤ m → (a j p ≤ a j' p ∧ a j' p + ℓ j' p ≤ a j p + ℓ j p ∧
        b j p ≤ b j' p ∧ b j' p + ℓ j' p ≤ b j p + ℓ j p) := by
  refine Measurable.exists fun j => ?_
  have hMm : ∀ j, Measurable fun p : P => M j p ≤ m := fun j =>
    measurableSet_setOfPred.1 (measurableSet_le (hM j) measurable_const)
  have hle : ∀ f g : P → ℝ, Measurable f → Measurable g → Measurable fun p : P => f p ≤ g p :=
    fun f g hf hg => measurableSet_setOfPred.1 (measurableSet_le hf hg)
  have hlt : ∀ f g : P → ℝ, Measurable f → Measurable g → Measurable fun p : P => f p < g p :=
    fun f g hf hg => measurableSet_setOfPred.1 (measurableSet_lt hf hg)
  refine (hMm j).and (Measurable.and ?_ (Measurable.forall fun j' => (hMm j').imp ?_))
  · exact (hle _ _ measurable_const (ha j)).and (((hlt _ _ ((ha j).add (hℓ j)) measurable_const)).and
      ((hle _ _ measurable_const (hb j)).and (hlt _ _ ((hb j).add (hℓ j)) measurable_const)))
  · exact (hle _ _ (ha j) (ha j')).and ((hle _ _ ((ha j').add (hℓ j')) ((ha j).add (hℓ j))).and
      ((hle _ _ (hb j) (hb j')).and (hle _ _ ((hb j').add (hℓ j')) ((hb j).add (hℓ j)))))

/-- The set of triples (field, dyadic system, point) with the point on no grid line is measurable. -/
theorem measurableSet_isOffGrid_prod :
    MeasurableSet {p : Field × DyCoord × ℂ | IsOffGrid p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2} := by
  have hs : Measurable fun p : Field × DyCoord × ℂ => p.2.1.1 := measurable_snd.fst.fst
  have ho₁ : Measurable fun p : Field × DyCoord × ℂ => p.2.1.2.1 := measurable_snd.fst.snd.fst
  have ho₂ : Measurable fun p : Field × DyCoord × ℂ => p.2.1.2.2 := measurable_snd.fst.snd.snd
  have hw : Measurable fun p : Field × DyCoord × ℂ => p.2.2 := measurable_snd.snd
  have e : {p : Field × DyCoord × ℂ | IsOffGrid p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2} =
      ⋂ j : ℤ, ({p : Field × DyCoord × ℂ | p.2.2.re ∈ gridPoints p.2.1.1 p.2.1.2.1 j}ᶜ ∩
        {p : Field × DyCoord × ℂ | p.2.2.im ∈ gridPoints p.2.1.1 p.2.1.2.2 j}ᶜ) := by
    ext p
    simp only [IsOffGrid, mem_ofPred_eq, mem_iInter, mem_inter_iff, mem_compl_iff]
  rw [e]
  exact MeasurableSet.iInter fun j =>
    (measurableSet_mem_gridPoints_of_measurable hs ho₁ (Complex.measurable_re.comp hw) j).compl.inter
      (measurableSet_mem_gridPoints_of_measurable hs ho₂ (Complex.measurable_im.comp hw) j).compl

/-- The approximating field `X + A (1 + v)` is measurable in `(X, u, v)`. -/
theorem measurable_approxField (A : ℝ) : Measurable fun x : Field × (ℝ × ℝ) × ℝ => approxField A x := by
  have h1 : Measurable fun x : Field × (ℝ × ℝ) × ℝ => x.2.2 := measurable_snd.snd
  have h2 : Measurable fun x : Field × (ℝ × ℝ) × ℝ => A * (1 + x.2.2) :=
    measurable_const.mul (measurable_const.add h1)
  have h := MoTPort.NormMod.measurable_addConst_prod.comp
    (f := fun x : Field × (ℝ × ℝ) × ℝ => (x.1, A * (1 + x.2.2))) (measurable_fst.prodMk h2)
  simp only [Function.comp_def] at h
  exact h

theorem measurable_approxField_fst (A : ℝ) :
    Measurable fun y : (Field × (ℝ × ℝ) × ℝ) × DyCoord => approxField A y.1 :=
  (measurable_approxField A).comp measurable_fst

theorem measurable_boxPoint_fst :
    Measurable fun y : (Field × (ℝ × ℝ) × ℝ) × DyCoord => boxPoint y.1.2.1 :=
  measurable_boxPoint.comp measurable_fst.snd.fst

/-- The event at a point is measurable in the field, the system and the point. -/
theorem measurableSet_goodPt (γ : ℝ) (m : ℝ≥0∞) :
    MeasurableSet {p : Field × DyCoord × ℂ | goodPt γ m p.1 p.2.1 p.2.2} := by
  have hs : Measurable fun p : Field × DyCoord × ℂ => p.2.1.1 := measurable_snd.fst.fst
  have ho₁ : Measurable fun p : Field × DyCoord × ℂ => p.2.1.2.1 := measurable_snd.fst.snd.fst
  have ho₂ : Measurable fun p : Field × DyCoord × ℂ => p.2.1.2.2 := measurable_snd.fst.snd.snd
  have hw : Measurable fun p : Field × DyCoord × ℂ => p.2.2 := measurable_snd.snd
  have hM : ∀ j : ℤ, Measurable fun p : Field × DyCoord × ℂ => chainMassAt (areaMap γ p.1) p.2.1 j p.2.2 := by
    intro j
    have h := (measurable_chainMassAt j).comp (f := fun p : Field × DyCoord × ℂ => (areaMap γ p.1, p.2.1, p.2.2))
      (((measurable_areaMap γ).comp measurable_fst).prodMk measurable_snd)
    simp only [Function.comp_def] at h
    exact h
  have ha : ∀ j : ℤ, Measurable fun p : Field × DyCoord × ℂ => gridFloor p.2.1.1 p.2.1.2.1 j p.2.2.re :=
    fun j => ZeroConeRoot.measurable_gridFloor j hs ho₁ (Complex.measurable_re.comp hw)
  have hb : ∀ j : ℤ, Measurable fun p : Field × DyCoord × ℂ => gridFloor p.2.1.1 p.2.1.2.2 j p.2.2.im :=
    fun j => ZeroConeRoot.measurable_gridFloor j hs ho₂ (Complex.measurable_im.comp hw)
  have hℓ : ∀ j : ℤ, Measurable fun p : Field × DyCoord × ℂ => (2 : ℝ) ^ (p.2.1.1 + (j : ℝ)) :=
    fun j => measurable_const.pow (hs.add_const _)
  have hpred := measurable_pred_cap (M := fun (j : ℤ) (p : Field × DyCoord × ℂ) => chainMassAt (areaMap γ p.1) p.2.1 j p.2.2)
    (a := fun (j : ℤ) (p : Field × DyCoord × ℂ) => gridFloor p.2.1.1 p.2.1.2.1 j p.2.2.re)
    (b := fun (j : ℤ) (p : Field × DyCoord × ℂ) => gridFloor p.2.1.1 p.2.1.2.2 j p.2.2.im)
    (ℓ := fun (j : ℤ) (p : Field × DyCoord × ℂ) => (2 : ℝ) ^ (p.2.1.1 + (j : ℝ))) hM ha hb hℓ m
  have hoff : Measurable fun p : Field × DyCoord × ℂ => IsOffGrid p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2 :=
    measurableSet_setOfPred.1 measurableSet_isOffGrid_prod
  refine measurableSet_setOfPred.2 ?_
  simp_rw [goodPt_iff_corner]
  exact hoff.and hpred

end Fubini

open Fubini

/-- The good event `capGood` is measurable. -/
theorem measurableSet_capGood (γ : ℝ) (m : ℝ≥0∞) (A : ℝ) : MeasurableSet {y | capGood γ m A y} := by
  have hf : Measurable fun y : (Field × (ℝ × ℝ) × ℝ) × DyCoord =>
      ((approxField A y.1, y.2, boxPoint y.1.2.1) : Field × DyCoord × ℂ) :=
    (measurable_approxField A |>.comp measurable_fst).prodMk
      (measurable_snd.prodMk (measurable_boxPoint.comp measurable_fst.snd.fst))
  exact (measurableSet_goodPt γ m).preimage hf

namespace Fubini

/-! ### The pointwise bound -/

/-- **Re-rooting at the uniform point of the capped square, for a fixed field and system.** For a compatible
dyadic system `D`, a field `H` and a bounded measurable observable `G` of the root, replacing the base point
`boxPoint u`, `u` uniform on `[0, 1)²`, by the point `cellPoint (cellAt (areaMap γ H) D m (boxPoint u)) U` of its
capped square, `U` uniform on `[0, 1)²`, changes the mean of `G` by at most twice the probability that the capped
square at the base point is missing or not contained in the box. The capped squares of two points are equal or
disjoint up to the grid lines (`isCappedSquare_of_mem_of_isOffGrid`), so
`abs_setIntegral_sub_setIntegral_cellPoint_le` applies on the box, where the base point has density `4`. -/
theorem abs_integral_boxPoint_sub_le (γ : ℝ) (m : ℝ≥0∞) (H : Field) (D : DyCoord)
    (h₁ : IsCompatible D.2.1) (h₂ : IsCompatible D.2.2) {G : ℂ → ℝ} (hG : Measurable G)
    (hK : ∀ x, |G x| ≤ 1) :
    |(∫ u, G (boxPoint u) ∂unifSquareLaw) -
        ∫ u, ∫ U, G (cellPoint (cellAt (areaMap γ H) D m (boxPoint u)) U) ∂unifSquareLaw ∂unifSquareLaw| ≤
      2 * unifSquareLaw.real {u | ¬ goodPt γ m H D (boxPoint u)} := by
  have hκm : Measurable (cellAt (areaMap γ H) D m) := by
    have h := (measurable_cellAt m).comp (f := fun w : ℂ => (areaMap γ H, D, w))
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    simp only [Function.comp_def] at h
    exact h
  have hκc : (Set.range (cellAt (areaMap γ H) D m)).Countable := countable_range_cellAt _ _ _
  have hκℓ : ∀ w, 0 < (cellAt (areaMap γ H) D m w).2.2 := fun w => Real.rpow_pos_of_pos two_pos _
  have hloc := areaMap_lt_top_compact γ H
  set E : Set ℂ := {w | goodPt γ m H D w}
  have hEm : MeasurableSet E := (measurableSet_goodPt γ m).preimage
    (measurable_const.prodMk (measurable_const.prodMk measurable_id) :
      Measurable fun w : ℂ => ((H, D, w) : Field × DyCoord × ℂ))
  -- the capped square of a point of `E` is the square of its cell
  have hsq : ∀ w ∈ E, ∃ S, IsCappedSquare (dyadicSquares D.1 D.2.1 D.2.2) ⇑(areaMap γ H) m w S ∧
      S ⊆ baseBox ∧ S = cornerSquare (cellAt (areaMap γ H) D m w).1 (cellAt (areaMap γ H) D m w).2.1
        (cellAt (areaMap γ H) D m w).2.2 := by
    intro w hw
    obtain ⟨hoff, S, hS, hSb⟩ : goodPt γ m H D w := hw
    exact ⟨S, hS, hSb, isCappedSquare_cornerSquare_cellAt hloc hoff hS⟩
  have hEmem : ∀ w ∈ E, w ∈ cornerSquare (cellAt (areaMap γ H) D m w).1 (cellAt (areaMap γ H) D m w).2.1
      (cellAt (areaMap γ H) D m w).2.2 := by
    intro w hw
    obtain ⟨S, hS, -, hSe⟩ := hsq w hw
    rw [← hSe]
    exact hS.mem
  have hEB : ∀ w ∈ E, cornerSquare (cellAt (areaMap γ H) D m w).1 (cellAt (areaMap γ H) D m w).2.1
      (cellAt (areaMap γ H) D m w).2.2 ⊆ baseBox := by
    intro w hw
    obtain ⟨S, -, hSb, hSe⟩ := hsq w hw
    rw [← hSe]
    exact hSb
  have hEcell : ∀ w ∈ E, ∀ᵐ w' ∂(volume : Measure ℂ),
      w' ∈ cornerSquare (cellAt (areaMap γ H) D m w).1 (cellAt (areaMap γ H) D m w).2.1
        (cellAt (areaMap γ H) D m w).2.2 → w' ∈ E ∧ cellAt (areaMap γ H) D m w' = cellAt (areaMap γ H) D m w := by
    intro w hw
    obtain ⟨S, hS, hSb, hSe⟩ := hsq w hw
    filter_upwards [LatticeProb.DyadicOffset.ae_isOffGrid_volume D.1 D.2.1 D.2.2] with w' hw'off hw'mem
    rw [← hSe] at hw'mem
    have hS' := isCappedSquare_of_mem_of_isOffGrid h₁ h₂ hS hw'mem hw'off
    refine ⟨⟨hw'off, S, hS', hSb⟩, ?_⟩
    have hSe' := isCappedSquare_cornerSquare_cellAt hloc hw'off hS'
    have heq := hSe.symm.trans hSe'
    have key := (cornerSquare_subset_iff (hκℓ w).le).1 heq.subset
    have key' := (cornerSquare_subset_iff (hκℓ w').le).1 heq.superset
    exact Prod.ext (by linarith [key.1, key'.1]) (Prod.ext (by linarith [key.2.2.1, key'.2.2.1])
      (by linarith [key.1, key.2.1, key'.1, key'.2.1]))
  have hM4 := abs_setIntegral_sub_setIntegral_cellPoint_le hκm hκc hκℓ hEm hEmem hEcell measurableSet_baseBox
    volume_baseBox_ne_top hEB hG hK
  have hFm : Measurable fun w => ∫ U, G (cellPoint (cellAt (areaMap γ H) D m w) U) ∂unifSquareLaw :=
    measurable_integral_cellPoint hκm hG
  have h1 : ∫ u, G (boxPoint u) ∂unifSquareLaw = 4 * ∫ w in baseBox, G w := integral_comp_boxPoint (F := G) hG
  have h2 : ∫ u, ∫ U, G (cellPoint (cellAt (areaMap γ H) D m (boxPoint u)) U) ∂unifSquareLaw ∂unifSquareLaw =
      4 * ∫ w in baseBox, ∫ U, G (cellPoint (cellAt (areaMap γ H) D m w) U) ∂unifSquareLaw :=
    integral_comp_boxPoint (F := fun w => ∫ U, G (cellPoint (cellAt (areaMap γ H) D m w) U) ∂unifSquareLaw) hFm
  have hreal : unifSquareLaw.real {u | ¬ goodPt γ m H D (boxPoint u)} = 4 * (volume (baseBox \ E)).toReal := by
    have hpre : {u | ¬ goodPt γ m H D (boxPoint u)} = boxPoint ⁻¹' Eᶜ := Set.ext fun _ => Iff.rfl
    rw [measureReal_def, hpre, ← Measure.map_apply measurable_boxPoint hEm.compl, map_boxPoint_unifSquareLaw,
      Measure.smul_apply, Measure.restrict_apply hEm.compl, smul_eq_mul, ENNReal.toReal_mul, sdiff_eq,
      inter_comm baseBox]
    simp
  rw [h1, h2, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), hreal]
  linarith

/-! ### Reordering the factors -/

/-- The reordering `((X, (u, v)), D) ↦ ((X, (v, D)), u)` of the factors of the law of the base point, the field
level and the dyadic system. -/
def rearr : ((Field × (ℝ × ℝ) × ℝ) × DyCoord) ≃ᵐ ((Field × ℝ × DyCoord) × (ℝ × ℝ)) where
  toFun x := ((x.1.1, x.1.2.2, x.2), x.1.2.1)
  invFun s := ((s.1.1, s.2, s.1.2.1), s.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    show Measurable fun x : (Field × (ℝ × ℝ) × ℝ) × DyCoord => ((x.1.1, x.1.2.2, x.2), x.1.2.1)
    fun_prop
  measurable_invFun := by
    show Measurable fun s : (Field × ℝ × DyCoord) × (ℝ × ℝ) => ((s.1.1, s.2, s.1.2.1), s.1.2.2)
    fun_prop

theorem measurePreserving_rearr (μX : Measure Field) [IsProbabilityMeasure μX] :
    MeasurePreserving rearr ((μX.prod (unifSquareLaw.prod (unifIco 1))).prod uniformDyadicLaw)
      ((μX.prod ((unifIco 1).prod uniformDyadicLaw)).prod unifSquareLaw) := by
  have h1 := measurePreserving_prodAssoc μX (unifSquareLaw.prod (unifIco 1)) uniformDyadicLaw
  have h2 := (MeasurePreserving.id μX).prod
    (measurePreserving_prodAssoc unifSquareLaw (unifIco 1) uniformDyadicLaw)
  have h3 := (MeasurePreserving.id μX).prod
    (Measure.measurePreserving_swap (μ := unifSquareLaw) (ν := (unifIco 1).prod uniformDyadicLaw))
  have h4 := MeasurePreserving.symm _
    (measurePreserving_prodAssoc μX ((unifIco 1).prod uniformDyadicLaw) unifSquareLaw)
  exact h4.comp (h3.comp (h2.comp h1))

/-- **Fubini with the base point innermost**: the integral of a bounded measurable function of `((X, (u, v)), D)`
is the integral over `(X, (v, D))` of its integral over the base point coordinate `u`. -/
theorem integral_eq_integral_integral (μX : Measure Field) [IsProbabilityMeasure μX]
    {R : (Field × (ℝ × ℝ) × ℝ) × DyCoord → ℝ} (hR : Measurable R) {K : ℝ} (hK : ∀ y, |R y| ≤ K) :
    ∫ y, R y ∂((μX.prod (unifSquareLaw.prod (unifIco 1))).prod uniformDyadicLaw) =
      ∫ t, ∫ u, R ((t.1, u, t.2.1), t.2.2) ∂unifSquareLaw ∂(μX.prod ((unifIco 1).prod uniformDyadicLaw)) := by
  have hmp := measurePreserving_rearr μX
  have hRs : Measurable (R ∘ rearr.symm) := hR.comp rearr.symm.measurable
  have h1 : ∫ y, R y ∂((μX.prod (unifSquareLaw.prod (unifIco 1))).prod uniformDyadicLaw) =
      ∫ s, (R ∘ rearr.symm) s ∂((μX.prod ((unifIco 1).prod uniformDyadicLaw)).prod unifSquareLaw) := by
    rw [← hmp.integral_comp' (R ∘ rearr.symm)]
    simp
  rw [h1, integral_prod _ (integrable_of_abs_le hRs fun s => hK _)]
  rfl

theorem abs_integral_le_one {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : ∀ x, |f x| ≤ 1) : |∫ x, f x ∂μ| ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := 1)
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hf x))
  simpa using h

theorem abs_indicator_one_le {β : Type*} (S : Set β) (x : β) : |S.indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by
  by_cases h : x ∈ S
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

/-- **The Fubini step for three bounded observables.** If, for almost every `(X, (v, D))`, the integral over the
base point of `R₁ - R₂` is at most twice the integral of `R₃`, then the same holds for the integrals over the
whole law. -/
theorem abs_integral_sub_integral_le_of_ae (μX : Measure Field) [IsProbabilityMeasure μX]
    {R₁ R₂ R₃ : (Field × (ℝ × ℝ) × ℝ) × DyCoord → ℝ} (h₁ : Measurable R₁) (h₂ : Measurable R₂)
    (h₃ : Measurable R₃) (hK₁ : ∀ y, |R₁ y| ≤ 1) (hK₂ : ∀ y, |R₂ y| ≤ 1) (hK₃ : ∀ y, |R₃ y| ≤ 1)
    (hae : ∀ᵐ t ∂(μX.prod ((unifIco 1).prod uniformDyadicLaw)),
      |(∫ u, R₁ ((t.1, u, t.2.1), t.2.2) ∂unifSquareLaw) - ∫ u, R₂ ((t.1, u, t.2.1), t.2.2) ∂unifSquareLaw| ≤
        2 * ∫ u, R₃ ((t.1, u, t.2.1), t.2.2) ∂unifSquareLaw) :
    |(∫ y, R₁ y ∂((μX.prod (unifSquareLaw.prod (unifIco 1))).prod uniformDyadicLaw)) -
        ∫ y, R₂ y ∂((μX.prod (unifSquareLaw.prod (unifIco 1))).prod uniformDyadicLaw)| ≤
      2 * ∫ y, R₃ y ∂((μX.prod (unifSquareLaw.prod (unifIco 1))).prod uniformDyadicLaw) := by
  have hq : Measurable fun s : (Field × ℝ × DyCoord) × (ℝ × ℝ) => ((s.1.1, s.2, s.1.2.1), s.1.2.2) := by
    fun_prop
  have hm : ∀ {R : (Field × (ℝ × ℝ) × ℝ) × DyCoord → ℝ}, Measurable R →
      Measurable fun t : Field × ℝ × DyCoord => ∫ u, R ((t.1, u, t.2.1), t.2.2) ∂unifSquareLaw :=
    fun hR => (hR.comp hq).stronglyMeasurable.integral_prod_right'.measurable
  have hi : ∀ {R : (Field × (ℝ × ℝ) × ℝ) × DyCoord → ℝ}, Measurable R → (∀ y, |R y| ≤ 1) →
      Integrable (fun t : Field × ℝ × DyCoord => ∫ u, R ((t.1, u, t.2.1), t.2.2) ∂unifSquareLaw)
        (μX.prod ((unifIco 1).prod uniformDyadicLaw)) :=
    fun hR hK => integrable_of_abs_le (hm hR) fun t => abs_integral_le_one fun u => hK _
  rw [integral_eq_integral_integral μX h₁ hK₁, integral_eq_integral_integral μX h₂ hK₂,
    integral_eq_integral_integral μX h₃ hK₃, ← integral_sub (hi h₁ hK₁) (hi h₂ hK₂),
    ← integral_const_mul, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [Real.norm_eq_abs]
  exact integral_mono_ae ((hi h₁ hK₁).sub (hi h₂ hK₂)).abs ((hi h₃ hK₃).const_mul 2) hae

/-! ### The observable and the re-rooted observable -/

/-- The point `cellPoint (cellAt ..) U` of the capped-square cell of the base point is measurable in
`((X, (u, v)), D)` and `U`. -/
theorem measurable_cellPointRoot (γ : ℝ) (m : ℝ≥0∞) (A : ℝ) :
    Measurable fun z : ((Field × (ℝ × ℝ) × ℝ) × DyCoord) × (ℝ × ℝ) =>
      cellPoint (cellAt (areaMap γ (approxField A z.1.1)) z.1.2 m (boxPoint z.1.1.2.1)) z.2 := by
  have hH : Measurable fun z : ((Field × (ℝ × ℝ) × ℝ) × DyCoord) × (ℝ × ℝ) => approxField A z.1.1 :=
    (measurable_approxField A).comp measurable_fst.fst
  have hc : Measurable fun z : ((Field × (ℝ × ℝ) × ℝ) × DyCoord) × (ℝ × ℝ) =>
      cellAt (areaMap γ (approxField A z.1.1)) z.1.2 m (boxPoint z.1.1.2.1) := by
    have h := (measurable_cellAt m).comp
      (f := fun z : ((Field × (ℝ × ℝ) × ℝ) × DyCoord) × (ℝ × ℝ) =>
        (areaMap γ (approxField A z.1.1), z.1.2, boxPoint z.1.1.2.1))
      (((measurable_areaMap γ).comp hH).prodMk
        (measurable_fst.snd.prodMk (measurable_boxPoint.comp measurable_fst.fst.snd.fst)))
    simp only [Function.comp_def] at h
    exact h
  have h := measurable_cellPoint.comp
    (f := fun z : ((Field × (ℝ × ℝ) × ℝ) × DyCoord) × (ℝ × ℝ) =>
      (cellAt (areaMap γ (approxField A z.1.1)) z.1.2 m (boxPoint z.1.1.2.1), z.2))
    (hc.prodMk measurable_snd)
  simp only [Function.comp_def] at h
  exact h

theorem integral_indicator_not_capGood (γ : ℝ) (m : ℝ≥0∞) (A : ℝ) (t : Field × ℝ × DyCoord) :
    ∫ u, {y | ¬ capGood γ m A y}.indicator (fun _ => (1 : ℝ)) ((t.1, u, t.2.1), t.2.2) ∂unifSquareLaw =
      unifSquareLaw.real {u | ¬ capGood γ m A ((t.1, u, t.2.1), t.2.2)} := by
  have hq : Measurable fun u : ℝ × ℝ => ((t.1, u, t.2.1), t.2.2) := by fun_prop
  have hm : MeasurableSet {u : ℝ × ℝ | ¬ capGood γ m A ((t.1, u, t.2.1), t.2.2)} :=
    (measurableSet_capGood γ m A).compl.preimage hq
  have h := integral_indicator_const (μ := unifSquareLaw) (1 : ℝ) hm
  rw [smul_eq_mul, mul_one] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  by_cases hu : capGood γ m A ((t.1, u, t.2.1), t.2.2) <;> simp [Set.indicator, hu]

/-- The bound of `abs_integral_boxPoint_sub_le` for almost every `(X, (v, D))`. -/
theorem ae_abs_sub_le (γ : ℝ) (m : ℝ≥0∞) (A : ℝ) (μX : Measure Field) [IsProbabilityMeasure μX]
    {g : Field × ℂ → ℝ} (hg : Measurable g) (hK : ∀ x, |g x| ≤ 1) :
    ∀ᵐ t ∂(μX.prod ((unifIco 1).prod uniformDyadicLaw)),
      |(∫ u, g (approxField A (t.1, u, t.2.1), boxPoint u) ∂unifSquareLaw) -
        ∫ u, ∫ U, g (approxField A (t.1, u, t.2.1),
          cellPoint (cellAt (areaMap γ (approxField A (t.1, u, t.2.1))) t.2.2 m (boxPoint u)) U)
            ∂unifSquareLaw ∂unifSquareLaw| ≤
        2 * unifSquareLaw.real {u | ¬ capGood γ m A ((t.1, u, t.2.1), t.2.2)} := by
  have hae : ∀ᵐ t ∂(μX.prod ((unifIco 1).prod uniformDyadicLaw)),
      IsCompatible t.2.2.2.1 ∧ IsCompatible t.2.2.2.2 :=
    ZeroConeRoot.ae_prod_snd_of_ae
      (p := fun x : ℝ × DyCoord => IsCompatible x.2.2.1 ∧ IsCompatible x.2.2.2)
      (ZeroConeRoot.ae_prod_snd_of_ae (p := fun D : DyCoord => IsCompatible D.2.1 ∧ IsCompatible D.2.2)
        LatticeProb.DyadicOffset.ae_isCompatible_system)
  filter_upwards [hae] with t ht
  have hG : Measurable fun w : ℂ => g (LQGMetric.addConst t.1 (A * (1 + t.2.1)), w) :=
    hg.comp (measurable_const.prodMk measurable_id)
  exact abs_integral_boxPoint_sub_le γ m (LQGMetric.addConst t.1 (A * (1 + t.2.1))) t.2.2 ht.1 ht.2 hG
    fun x => hK _

/-- **The core bound.** Re-rooting a bounded measurable observable of `(H, root)` at the uniform point of the
capped square of the base point changes its mean by at most twice the probability that `capGood` fails. -/
theorem abs_integral_sub_integral_le (γ : ℝ) (m : ℝ≥0∞) (A : ℝ) (μX : Measure Field)
    [IsProbabilityMeasure μX] {g : Field × ℂ → ℝ} (hg : Measurable g) (hK : ∀ x, |g x| ≤ 1) :
    |(∫ y, g (approxField A y.1, boxPoint y.1.2.1)
        ∂((μX.prod (unifSquareLaw.prod (unifIco 1))).prod uniformDyadicLaw)) -
      ∫ y, ∫ U, g (approxField A y.1,
        cellPoint (cellAt (areaMap γ (approxField A y.1)) y.2 m (boxPoint y.1.2.1)) U) ∂unifSquareLaw
        ∂((μX.prod (unifSquareLaw.prod (unifIco 1))).prod uniformDyadicLaw)| ≤
      2 * ((μX.prod (unifSquareLaw.prod (unifIco 1))).prod uniformDyadicLaw).real
        {y | ¬ capGood γ m A y} := by
  have hH : Measurable fun z : ((Field × (ℝ × ℝ) × ℝ) × DyCoord) × (ℝ × ℝ) => approxField A z.1.1 :=
    (measurable_approxField A).comp measurable_fst.fst
  have hR₁ : Measurable fun y : (Field × (ℝ × ℝ) × ℝ) × DyCoord => g (approxField A y.1, boxPoint y.1.2.1) := by
    have h := hg.comp (f := fun y : (Field × (ℝ × ℝ) × ℝ) × DyCoord => (approxField A y.1, boxPoint y.1.2.1))
      ((measurable_approxField_fst A).prodMk measurable_boxPoint_fst)
    simp only [Function.comp_def] at h
    exact h
  have hF₂ : Measurable fun z : ((Field × (ℝ × ℝ) × ℝ) × DyCoord) × (ℝ × ℝ) =>
      g (approxField A z.1.1,
        cellPoint (cellAt (areaMap γ (approxField A z.1.1)) z.1.2 m (boxPoint z.1.1.2.1)) z.2) := by
    have h := hg.comp
      (f := fun z : ((Field × (ℝ × ℝ) × ℝ) × DyCoord) × (ℝ × ℝ) => (approxField A z.1.1,
        cellPoint (cellAt (areaMap γ (approxField A z.1.1)) z.1.2 m (boxPoint z.1.1.2.1)) z.2))
      (hH.prodMk (measurable_cellPointRoot γ m A))
    simp only [Function.comp_def] at h
    exact h
  have hR₂ : Measurable fun y : (Field × (ℝ × ℝ) × ℝ) × DyCoord => ∫ U, g (approxField A y.1,
      cellPoint (cellAt (areaMap γ (approxField A y.1)) y.2 m (boxPoint y.1.2.1)) U) ∂unifSquareLaw :=
    hF₂.stronglyMeasurable.integral_prod_right'.measurable
  have hN : MeasurableSet {y : (Field × (ℝ × ℝ) × ℝ) × DyCoord | ¬ capGood γ m A y} :=
    (measurableSet_capGood γ m A).compl
  have hR₃ : Measurable ({y : (Field × (ℝ × ℝ) × ℝ) × DyCoord | ¬ capGood γ m A y}.indicator
      fun _ => (1 : ℝ)) := (measurable_const (a := (1 : ℝ))).indicator hN
  have h := abs_integral_sub_integral_le_of_ae μX hR₁ hR₂ hR₃ (fun y => hK _)
    (fun y => abs_integral_le_one fun U => hK _) (fun y => abs_indicator_one_le _ _) (by
      refine (ae_abs_sub_le γ m A μX hg hK).mono fun t ht => ?_
      rw [integral_indicator_not_capGood γ m A t]
      exact ht)
  have h3 := integral_indicator_const (μ := (μX.prod (unifSquareLaw.prod (unifIco 1))).prod uniformDyadicLaw)
    (1 : ℝ) hN
  rw [smul_eq_mul, mul_one] at h3
  rw [h3] at h
  exact h

/-- The real mass of a set under a pushforward is the mean of the indicator of its preimage. -/
theorem real_map_eq_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {f : α → β} (hf : Measurable f) {S : Set β} (hS : MeasurableSet S) :
    (μ.map f).real S = ∫ x, S.indicator (fun _ => (1 : ℝ)) (f x) ∂μ := by
  have hm : MeasurableSet (f ⁻¹' S) := hf hS
  have h := integral_indicator_const (μ := μ) (1 : ℝ) hm
  rw [smul_eq_mul, mul_one] at h
  rw [measureReal_def, Measure.map_apply hf hS, ← measureReal_def, ← h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : f x ∈ S <;> simp [Set.indicator, hx]

end Fubini

/-- **Re-rooting at the uniform point of the capped square.** Let `H = approxField A (X, u, v)`, `w = boxPoint u`
the base point, `D` an independent uniform dyadic system and `U` an independent uniform point of `[0, 1)²`. The
law of any observable `Θ (H, root)` at the root `w` differs in total variation from its law at the root
`cellPoint (cellAt (areaMap γ H) D m w) U`, the uniform point of the capped square of `w`, by at most twice the
probability that the capped square at `w` is missing or not contained in the box (`capGood` fails).

This corresponds to the step of the proof of Lemma A.4 of Gwynne–Miller–Sheffield (arXiv:1705.11161, pp. 38–39)
in which the base point is replaced by a uniform point of its capped square. The printed proof states it for the
conditional law of the base point given the rerooted field and the capped square; here the conditioning is on
`H` and `D`, which departs from the printed conditioning. -/
theorem tvDist_map_cellPoint_le (γ : ℝ) (m : ℝ≥0∞) (A : ℝ) (μX : Measure Field) [IsProbabilityMeasure μX]
    {β : Type*} [MeasurableSpace β] {Θ : Field × ℂ → β} (hΘ : Measurable Θ) :
    QuantumZipper.TV.tvDist
      (((μX.prod (ZeroConeRoot.unifSquareLaw.prod (unifIco 1))).prod ZeroConeRoot.uniformDyadicLaw).map
        fun y => Θ (approxField A y.1, boxPoint y.1.2.1))
      ((((μX.prod (ZeroConeRoot.unifSquareLaw.prod (unifIco 1))).prod ZeroConeRoot.uniformDyadicLaw).prod
          ZeroConeRoot.unifSquareLaw).map
        fun z => Θ (approxField A z.1.1,
          cellPoint (cellAt (ConeAreaCovariance.areaMap γ (approxField A z.1.1)) z.1.2 m (boxPoint z.1.1.2.1)) z.2)) ≤
      2 * ((μX.prod (ZeroConeRoot.unifSquareLaw.prod (unifIco 1))).prod ZeroConeRoot.uniformDyadicLaw)
        {y | ¬ capGood γ m A y} := by
  refine (LatticeProb.tvDist_le_ofReal_of_forall_abs_le _ _
    (c := 2 * ((μX.prod (unifSquareLaw.prod (unifIco 1))).prod uniformDyadicLaw).real
      {y | ¬ capGood γ m A y}) ?_).trans ?_
  · intro S hS
    have hg : Measurable fun p : Field × ℂ => S.indicator (fun _ => (1 : ℝ)) (Θ p) :=
      ((measurable_const (a := (1 : ℝ))).indicator hS).comp hΘ
    have hH : Measurable fun z : ((Field × (ℝ × ℝ) × ℝ) × DyCoord) × (ℝ × ℝ) => approxField A z.1.1 :=
      (measurable_approxField A).comp measurable_fst.fst
    have hf₁ : Measurable fun y : (Field × (ℝ × ℝ) × ℝ) × DyCoord => Θ (approxField A y.1, boxPoint y.1.2.1) := by
      have h := hΘ.comp (f := fun y : (Field × (ℝ × ℝ) × ℝ) × DyCoord => (approxField A y.1, boxPoint y.1.2.1))
        ((measurable_approxField_fst A).prodMk measurable_boxPoint_fst)
      simp only [Function.comp_def] at h
      exact h
    have hf₂ : Measurable fun z : ((Field × (ℝ × ℝ) × ℝ) × DyCoord) × (ℝ × ℝ) => Θ (approxField A z.1.1,
        cellPoint (cellAt (areaMap γ (approxField A z.1.1)) z.1.2 m (boxPoint z.1.1.2.1)) z.2) := by
      have h := hΘ.comp
        (f := fun z : ((Field × (ℝ × ℝ) × ℝ) × DyCoord) × (ℝ × ℝ) => (approxField A z.1.1,
          cellPoint (cellAt (areaMap γ (approxField A z.1.1)) z.1.2 m (boxPoint z.1.1.2.1)) z.2))
        (hH.prodMk (measurable_cellPointRoot γ m A))
      simp only [Function.comp_def] at h
      exact h
    have hint : Measurable fun z : ((Field × (ℝ × ℝ) × ℝ) × DyCoord) × (ℝ × ℝ) =>
        S.indicator (fun _ => (1 : ℝ)) (Θ (approxField A z.1.1,
          cellPoint (cellAt (areaMap γ (approxField A z.1.1)) z.1.2 m (boxPoint z.1.1.2.1)) z.2)) :=
      ((measurable_const (a := (1 : ℝ))).indicator hS).comp hf₂
    rw [Fubini.real_map_eq_integral hf₁ hS, Fubini.real_map_eq_integral hf₂ hS,
      integral_prod _ (integrable_of_abs_le hint fun z => Fubini.abs_indicator_one_le _ _)]
    exact Fubini.abs_integral_sub_integral_le γ m A μX hg fun x => Fubini.abs_indicator_one_le _ _
  · refine le_of_eq ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp

end MatedCRT.ZeroConeLaw
