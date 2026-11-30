import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawArea
import LatticeProb.LQG.MatedCRT.LQGCone.OpenSupport
import LatticeProb.LQG.MatedCRT.MoTPort.Foundations.GFFMod

/-!
# The capped square at the uniform base point exists and lies in the box

For the approximating field `H_A = X + A (1 + v)` of the law clause of Gwynne–Miller–Sheffield
(arXiv:1705.11161, Lemma A.4), with `X` the whole-plane GFF normalized by its circle average on the unit
circle and `v` uniform on `[0, 1)`, a base point `w` uniform on the box `[−1/4, 1/4)²` and an independent
uniform dyadic system, the capped square `Ŝ_m(w)` of mass `m` of the area measure of `H_A` at `w` (the
largest square of the system containing `w` of mass at most `m`, arXiv:1705.11161, (A.2)) exists and lies
in the box with probability tending to one as `A → ∞`. This corresponds to the step "`Ŝ^A_m(w)` is contained
in `D` with probability tending to 1" of the proof of Lemma A.4 (arXiv:1705.11161, p. 39), here for the box and
the whole-plane field. The printed proof obtains that step from (A.3), the total variation convergence of the
rerooted field together with the square `Ŝ^A_m(w)`. Here it is proved directly from the areas of the chain of
squares at `w` (below), for the square `Ŝ_m(w)` of the field `H_A`. The Lean form of the comparison of the
rerooted field with the square uses `c_A⁻¹(Ŝ^A_m(w) − w)`, `c_A = massScale γ H_A w`: the capped square at `0` of
the rerooted field for the transported dyadic system `c_A⁻¹(𝒟 − w)` (`isCappedSquare_simCoord_zero`,
`tvDist_cellPoint_simCoord_le`, `tendsto_tvDist_transport`). This departs from the printed (A.3), which uses
`Ŝ^A_m(w)`.

The area measure of `H_A` is `e^{γ A (1 + v)} μ` for the area measure `μ` of `X`. The measure `μ` is finite
on compacts, has no atom at `w` almost surely (it has at most countably many atoms and `w` has a density)
and charges every nonempty open set (`LQGCone.ae_qAreaC_open_pos`). Along the chain of squares of the
system at `w` the masses increase with the generation, tend to `μ {w} = 0` as the generation decreases and
are positive, so for `A` large the capped square exists and is a square of the chain inside a fixed square
of the chain contained in the box.

## Main definitions

* `ZeroConeLaw.baseBox`: the box `[−1/4, 1/4)²` of the base points `boxPoint u`.
* `ZeroConeLaw.capGood`: the base point is off the grid lines, and the capped square at it exists and lies
  in the box.
* `ZeroConeLaw.capLevel`: some square of the chain at the base point lies in the box and has mass more
  than `m` for the area measure of `X` multiplied by `e^{γ n}`.

## Main statements

* `ZeroConeLaw.tendsto_measure_not_capGood`: the probability that the capped square at the base point is
  missing or not contained in the box tends to `0` as `A → ∞`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace MatedCRT.ZeroConeLaw

open MatedCRTHarmonic MatedCRTHarmonic.MatedCRT ConeAreaCovariance
open ZeroConeRoot (DyCoord uniformDyadicLaw unifSquareLaw)
open LatticeProb.DyadicOffset (dyadicSquares IsOffGrid IsCompatible gridFloor gridPoints squareAt
  cornerSquare unifIco)
open LatticeProb.CappedSquare (IsCappedSquare)

/-! ### The box and the good event -/

/-- The box `[−1/4, 1/4)²` of the base points `boxPoint u`. -/
def baseBox : Set ℂ := {z | -(1 / 4 : ℝ) ≤ z.re ∧ z.re < 1 / 4 ∧ -(1 / 4 : ℝ) ≤ z.im ∧ z.im < 1 / 4}

/-- The good event at level `A`: the base point is off the grid lines, and the capped square of mass `m` of
the area measure of the approximating field at the base point exists and lies in `baseBox`. -/
def capGood (γ : ℝ) (m : ℝ≥0∞) (A : ℝ) (y : (Field × (ℝ × ℝ) × ℝ) × ZeroConeRoot.DyCoord) : Prop :=
  IsOffGrid y.2.1 y.2.2.1 y.2.2.2 (boxPoint y.1.2.1) ∧
    ∃ S, IsCappedSquare (dyadicSquares y.2.1 y.2.2.1 y.2.2.2)
      ⇑(ConeAreaCovariance.areaMap γ (approxField A y.1)) m (boxPoint y.1.2.1) S ∧ S ⊆ baseBox

theorem re_im_boxPoint (u : ℝ × ℝ) :
    (boxPoint u).re = (u.1 - 1 / 2) / 2 ∧ (boxPoint u).im = (u.2 - 1 / 2) / 2 := by
  refine ⟨?_, ?_⟩ <;> simp [boxPoint]

/-- The base points `boxPoint u`, `u ∈ [0, 1)²`, lie in the box `[−1/4, 1/4)²`. -/
theorem boxPoint_mem_baseBox (u : ℝ × ℝ) (hu : u ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) :
    boxPoint u ∈ baseBox := by
  obtain ⟨hre, him⟩ := re_im_boxPoint u
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hu
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-! ### Elementary facts -/

/-- Two points of a closed square of side `ℓ` are at distance at most `2 ℓ`. -/
theorem norm_sub_le_of_mem_cornerSquare {a b ℓ : ℝ} {z w : ℂ} (hz : z ∈ cornerSquare a b ℓ)
    (hw : w ∈ cornerSquare a b ℓ) : ‖z - w‖ ≤ 2 * ℓ := by
  obtain ⟨hz1, hz2, hz3, hz4⟩ := hz
  obtain ⟨hw1, hw2, hw3, hw4⟩ := hw
  have h1 : |z.re - w.re| ≤ ℓ := abs_le.2 ⟨by linarith, by linarith⟩
  have h2 : |z.im - w.im| ≤ ℓ := abs_le.2 ⟨by linarith, by linarith⟩
  have h3 := Complex.norm_le_abs_re_add_abs_im (z - w)
  rw [Complex.sub_re, Complex.sub_im] at h3
  linarith

/-- The sides `2^(s + J)` of the squares of a dyadic system become arbitrarily small. -/
theorem exists_two_rpow_add_lt (s : ℝ) {r : ℝ} (hr : 0 < r) : ∃ J : ℤ, (2 : ℝ) ^ (s + (J : ℝ)) < r := by
  have h2s : (0 : ℝ) < (2 : ℝ) ^ s := Real.rpow_pos_of_pos two_pos s
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hr h2s) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨-(k : ℤ), ?_⟩
  have e : (2 : ℝ) ^ (s + ((-(k : ℤ) : ℤ) : ℝ)) = (2 : ℝ) ^ s * (1 / 2) ^ k := by
    rw [Int.cast_neg, Int.cast_natCast, Real.rpow_add two_pos, Real.rpow_neg (by norm_num),
      Real.rpow_natCast, one_div, inv_pow]
  rw [e, mul_comm]
  exact (lt_div_iff₀ h2s).1 hk

/-- For `γ > 0`, `m < ∞` and `c ≠ 0`, `m < e^{γ n} c` for some `n ∈ ℕ`. -/
theorem exists_nat_lt_ofReal_exp_mul {γ : ℝ} (hγ : 0 < γ) {m c : ℝ≥0∞} (hm : m ≠ ⊤) (hc : c ≠ 0) :
    ∃ n : ℕ, m < ENNReal.ofReal (Real.exp (γ * n)) * c := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((m / c).toReal / γ)
  refine ⟨n, (ENNReal.div_lt_iff (Or.inl hc) (Or.inr hm)).1 ?_⟩
  rw [← ENNReal.ofReal_toReal (ENNReal.div_ne_top hm hc)]
  refine (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).2 ?_
  have h1 := (div_lt_iff₀ hγ).1 hn
  linarith [Real.add_one_le_exp (γ * n)]

/-- The uniform law on `[0, 1)` is carried by `(0, 1)`. -/
theorem ae_mem_Ioo_unifIco : ∀ᵐ x ∂unifIco 1, x ∈ Ioo (0 : ℝ) 1 := by
  have h0 : ∀ᵐ x ∂unifIco 1, x ≠ 0 :=
    ae_iff.2 (measure_mono_null (fun x hx => mem_singleton_iff.2 (not_not.1 hx))
      (LatticeProb.DyadicOffset.unifIco_of_countable 1 (countable_singleton 0)))
  filter_upwards [LatticeProb.DyadicOffset.ae_mem_Ico_unifIco, h0] with x hx hx0
  exact ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hx.2⟩

/-! ### The area map of the shifted field -/

/-- **Adding a constant to a field of the good set.** The field `h + c` lies in the good set and its area
map is `e^{γ c}` times the area map of `h` (`hasAreaLimitS_simField` with the coordinate change `r = 1`,
`z = 0`). -/
theorem areaMap_addConst_of_mem_goodSet {γ : ℝ} (hγ : γ ≠ 0) {h : Field} (hh : h ∈ goodSet γ) (c : ℝ) :
    LQGMetric.addConst h c ∈ goodSet γ ∧
      areaMap γ (LQGMetric.addConst h c) = ENNReal.ofReal (Real.exp (γ * c)) • areaMap γ h := by
  obtain ⟨hsr, μ, hμ⟩ := hh
  have hM : areaMap γ h = μ :=
    (areaMap_of_mem ⟨hsr, μ, hμ⟩).trans (MatedCRTHarmonic.LQGCoord.lqgArea_eq_of_hasAreaLimitS hμ)
  have htr := fun (ρ : ℝ) (hρ : 0 < ρ) (w : ℂ) => tendsto_mollAvgS_circleAvg_of_scaleRegular hsr hρ w
  have hlim := hasAreaLimitS_simField hγ htr hμ one_pos 0 c
  rw [Real.log_one, mul_zero, zero_add, affineComp_one_zero] at hlim
  have hsr' := scaleRegular_simField hsr one_pos 0 c
  rw [affineComp_one_zero] at hsr'
  have hmem : LQGMetric.addConst h c ∈ goodSet γ := ⟨hsr', _, hlim⟩
  have hid : ⇑(MatedCRTHarmonic.LQGCoord.affT (one_pos : (0 : ℝ) < 1) (0 : ℂ)).symm = id := by
    funext w
    rw [affT_symm_apply one_pos 0 w]
    simp
  refine ⟨hmem, ?_⟩
  rw [areaMap_of_mem hmem, MatedCRTHarmonic.LQGCoord.lqgArea_eq_of_hasAreaLimitS hlim, hM, hid,
    Measure.map_id]

/-! ### Almost sure properties of the field and the base point -/

theorem measurableSet_goodSet_charges (γ : ℝ) :
    MeasurableSet {h : Field | h ∈ goodSet γ ∧
      ∀ V : TopologicalSpace.countableBasis ℂ, 0 < areaMap γ h (V : Set ℂ)} := by
  have e : {h : Field | h ∈ goodSet γ ∧
      ∀ V : TopologicalSpace.countableBasis ℂ, 0 < areaMap γ h (V : Set ℂ)} =
      goodSet γ ∩ ⋂ V : TopologicalSpace.countableBasis ℂ, {h | 0 < areaMap γ h (V : Set ℂ)} := by
    ext h
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [e]
  exact (measurableSet_goodSet γ).inter (MeasurableSet.iInter fun V => measurableSet_lt measurable_const
    ((Measure.measurable_coe (TopologicalSpace.isOpen_of_mem_countableBasis V.2).measurableSet).comp
      (measurable_areaMap γ)))

/-- **The normalized whole-plane GFF lies in the good set and its area map charges every set of a countable
basis of the plane**, almost surely. The area measure of the whole-plane GFF charges every nonempty open
set (`LQGCone.ae_qAreaC_open_pos`), and the normalization adds a constant. -/
theorem ae_wpLaw_charges {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {Ω' : Type} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X₀' : Ω' → Field}
    (hX : LQGMetric.IsWholePlaneGFF X₀' P') :
    ∀ᵐ h ∂wpLaw P' X₀', h ∈ goodSet γ ∧
      ∀ V : TopologicalSpace.countableBasis ℂ, 0 < areaMap γ h (V : Set ℂ) := by
  have hc : Measurable fun ω => LQGMetric.circleAvg (X₀' ω) 1 0 :=
    (measurable_circleAvg_fixed_radius 1).comp (f := fun ω => (X₀' ω, (0 : ℂ)))
      (hX.measurable.prodMk measurable_const)
  have hf : Measurable fun ω => LQGMetric.addConst (X₀' ω) (-LQGMetric.circleAvg (X₀' ω) 1 0) :=
    MoTPort.NormMod.measurable_addConst_prod.comp (f := fun ω => (X₀' ω, -LQGMetric.circleAvg (X₀' ω) 1 0))
      (hX.measurable.prodMk hc.neg)
  unfold wpLaw
  refine (ae_map_iff hf.aemeasurable (measurableSet_goodSet_charges γ)).2 ?_
  filter_upwards [ae_scaleRegular_wp hX, LQGCoord.ae_hasAreaLimitS_wp hX hγ.1 hγ.2,
    LQGCone.ae_qAreaC_open_pos hX hγ.1 hγ.2] with ω hsr hμ hpos
  have hmem : X₀' ω ∈ goodSet γ := ⟨hsr, _, hμ⟩
  obtain ⟨hmem', hA⟩ :=
    areaMap_addConst_of_mem_goodSet hγ.1.ne' hmem (-LQGMetric.circleAvg (X₀' ω) 1 0)
  refine ⟨hmem', fun V => ?_⟩
  have hne : (V : Set ℂ).Nonempty :=
    nonempty_iff_ne_empty.2 fun he => TopologicalSpace.empty_notMem_countableBasis ℂ (he ▸ V.2)
  rw [hA, Measure.smul_apply, smul_eq_mul, areaMap_of_mem hmem, LQGCone.lqgArea_eq_qAreaC]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    (hpos _ (TopologicalSpace.isOpen_of_mem_countableBasis V.2) hne).ne'

theorem measurableSet_iInf_measure_ball_boxPoint (γ : ℝ) :
    MeasurableSet {x : Field × (ℝ × ℝ) × ℝ |
      ⨅ k : ℕ, areaMap γ x.1 (Metric.ball (boxPoint x.2.1) (1 / ((k : ℝ) + 1))) = 0} := by
  refine measurableSet_eq_fun (Measurable.iInf fun k => ?_) measurable_const
  exact ZeroConeRoot.measurable_measure_ball.comp (f := fun x : Field × (ℝ × ℝ) × ℝ =>
      (areaMap γ x.1, boxPoint x.2.1, 1 / ((k : ℝ) + 1)))
    (((measurable_areaMap γ).comp measurable_fst).prodMk
      ((measurable_boxPoint.comp measurable_snd.fst).prodMk measurable_const))

/-- **The area map has almost surely no atom at a uniform base point**, in the form that the masses of the
balls of radii `1/(k+1)` about it have infimum `0`. A measure finite on compacts has at most countably many
atoms (a σ-finite measure has at most countably many atoms, `Measure.countable_meas_pos_of_disjoint_iUnion`),
and a countable set of base points has probability `0`. -/
theorem ae_iInf_measure_ball_boxPoint {γ : ℝ} {h : Field} (hh : h ∈ goodSet γ) :
    ∀ᵐ u ∂unifSquareLaw, ⨅ k : ℕ, areaMap γ h (Metric.ball (boxPoint u) (1 / ((k : ℝ) + 1))) = 0 := by
  have hloc : ∀ K : Set ℂ, IsCompact K → areaMap γ h K < ⊤ := by
    obtain ⟨hsr, μ', hμ'⟩ := hh
    rw [areaMap_of_mem ⟨hsr, μ', hμ'⟩, MatedCRTHarmonic.LQGCoord.lqgArea_eq_of_hasAreaLimitS hμ']
    exact hμ'.1
  have : IsFiniteMeasureOnCompacts (areaMap γ h) := ⟨hloc⟩
  have hC : {z : ℂ | 0 < areaMap γ h {z}}.Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion (As := fun z : ℂ => ({z} : Set ℂ))
      (fun _ => measurableSet_singleton _) fun _ _ hxy => disjoint_singleton.2 hxy
  -- the base points at an atom
  have hnull : unifSquareLaw {u : ℝ × ℝ | 0 < areaMap γ h {boxPoint u}} = 0 := by
    refine measure_mono_null
      (t := ((fun z : ℂ => 2 * z.re + 1 / 2) '' {z : ℂ | 0 < areaMap γ h {z}}) ×ˢ univ)
      (fun u hu => ⟨⟨boxPoint u, hu, ?_⟩, mem_univ _⟩) ?_
    · show 2 * (boxPoint u).re + 1 / 2 = u.1
      rw [(re_im_boxPoint u).1]
      ring
    · rw [Measure.prod_prod, LatticeProb.DyadicOffset.unifIco_of_countable 1 (hC.image _), zero_mul]
  refine ae_iff.2 (measure_mono_null (fun u hu => ?_) hnull)
  have hu' : ¬ ⨅ k : ℕ, areaMap γ h (Metric.ball (boxPoint u) (1 / ((k : ℝ) + 1))) = 0 := hu
  show 0 < areaMap γ h {boxPoint u}
  refine pos_iff_ne_zero.2 fun h0 => hu' ?_
  -- off the atoms, the masses of the small balls decrease to `0`
  have hanti : Antitone fun n : ℕ => Metric.ball (boxPoint u) (1 / ((n : ℝ) + 1)) := fun a b hab =>
    Metric.ball_subset_ball (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hab 1))
  have hinter : ⋂ n : ℕ, Metric.ball (boxPoint u) (1 / ((n : ℝ) + 1)) = {boxPoint u} := by
    ext x
    simp only [mem_iInter, Metric.mem_ball, mem_singleton_iff]
    constructor
    · intro hx
      by_contra hxz
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 hxz)
      exact absurd (hx n) (not_lt.2 hn.le)
    · rintro rfl n
      rw [dist_self]
      positivity
  have hfin : ∃ n : ℕ, areaMap γ h (Metric.ball (boxPoint u) (1 / ((n : ℝ) + 1))) ≠ ⊤ :=
    ⟨0, ((measure_mono Metric.ball_subset_closedBall).trans_lt (hloc _ (isCompact_closedBall _ _))).ne⟩
  rw [← hanti.measure_iInter (fun n => measurableSet_ball.nullMeasurableSet) hfin, hinter, h0]

theorem measurableSet_mem_gridPoints_of_measurable {β : Type*} [MeasurableSpace β] {f x : β → ℝ}
    {g : β → ℕ → ℝ} (hf : Measurable f) (hg : Measurable g) (hx : Measurable x) (j : ℤ) :
    MeasurableSet {b | x b ∈ gridPoints (f b) (g b) j} := by
  have h : {b | x b ∈ gridPoints (f b) (g b) j} =
      ⋃ n : ℤ, {b | x b = -((2 : ℝ) ^ f b * g b j.toNat) + (n : ℝ) * (2 : ℝ) ^ (f b + (j : ℝ))} := by
    ext b
    rw [mem_iUnion]
    exact Iff.rfl
  rw [h]
  refine MeasurableSet.iUnion fun n => measurableSet_eq_fun hx ?_
  exact (((measurable_const.pow hf).mul ((measurable_pi_apply j.toNat).comp hg)).neg).add
    (measurable_const.mul (measurable_const.pow (hf.add_const _)))

theorem measurableSet_isOffGrid_boxPoint :
    MeasurableSet {y : (Field × (ℝ × ℝ) × ℝ) × DyCoord |
      IsOffGrid y.2.1 y.2.2.1 y.2.2.2 (boxPoint y.1.2.1)} := by
  have hs : Measurable fun y : (Field × (ℝ × ℝ) × ℝ) × DyCoord => y.2.1 := measurable_snd.fst
  have ho₁ : Measurable fun y : (Field × (ℝ × ℝ) × ℝ) × DyCoord => y.2.2.1 := measurable_snd.snd.fst
  have ho₂ : Measurable fun y : (Field × (ℝ × ℝ) × ℝ) × DyCoord => y.2.2.2 := measurable_snd.snd.snd
  have hw : Measurable fun y : (Field × (ℝ × ℝ) × ℝ) × DyCoord => boxPoint y.1.2.1 :=
    measurable_boxPoint.comp measurable_fst.snd.fst
  have e : {y : (Field × (ℝ × ℝ) × ℝ) × DyCoord | IsOffGrid y.2.1 y.2.2.1 y.2.2.2 (boxPoint y.1.2.1)} =
      ⋂ j : ℤ, ({y : (Field × (ℝ × ℝ) × ℝ) × DyCoord |
          (boxPoint y.1.2.1).re ∈ gridPoints y.2.1 y.2.2.1 j}ᶜ ∩
        {y : (Field × (ℝ × ℝ) × ℝ) × DyCoord | (boxPoint y.1.2.1).im ∈ gridPoints y.2.1 y.2.2.2 j}ᶜ) := by
    ext y
    simp only [IsOffGrid, mem_ofPred_eq, mem_iInter, mem_inter_iff, mem_compl_iff]
  rw [e]
  exact MeasurableSet.iInter fun j =>
    (measurableSet_mem_gridPoints_of_measurable hs ho₁ (Complex.measurable_re.comp hw) j).compl.inter
      (measurableSet_mem_gridPoints_of_measurable hs ho₂ (Complex.measurable_im.comp hw) j).compl

/-! ### The events of the chain at the base point -/

/-- **The event at level `n`**: some square of the chain of the dyadic system at the base point lies in the
box `baseBox` and has mass more than `m` for the area measure of the field multiplied by `e^{γ n}`. -/
def capLevel (γ : ℝ) (m : ℝ≥0∞) (n : ℕ) : Set ((Field × (ℝ × ℝ) × ℝ) × DyCoord) :=
  ⋃ J : ℤ, {y | -(1 / 4 : ℝ) ≤ gridFloor y.2.1 y.2.2.1 J (boxPoint y.1.2.1).re ∧
    gridFloor y.2.1 y.2.2.1 J (boxPoint y.1.2.1).re + (2 : ℝ) ^ (y.2.1 + (J : ℝ)) < 1 / 4 ∧
    -(1 / 4 : ℝ) ≤ gridFloor y.2.1 y.2.2.2 J (boxPoint y.1.2.1).im ∧
    gridFloor y.2.1 y.2.2.2 J (boxPoint y.1.2.1).im + (2 : ℝ) ^ (y.2.1 + (J : ℝ)) < 1 / 4 ∧
    m < ENNReal.ofReal (Real.exp (γ * n)) * ZeroConeRoot.sqMass (areaMap γ y.1.1)
      (gridFloor y.2.1 y.2.2.1 J (boxPoint y.1.2.1).re) (gridFloor y.2.1 y.2.2.2 J (boxPoint y.1.2.1).im)
      ((2 : ℝ) ^ (y.2.1 + (J : ℝ)))}

theorem measurableSet_capLevel (γ : ℝ) (m : ℝ≥0∞) (n : ℕ) : MeasurableSet (capLevel γ m n) := by
  refine MeasurableSet.iUnion fun J => ?_
  have hs : Measurable fun y : (Field × (ℝ × ℝ) × ℝ) × DyCoord => y.2.1 := measurable_snd.fst
  have ho₁ : Measurable fun y : (Field × (ℝ × ℝ) × ℝ) × DyCoord => y.2.2.1 := measurable_snd.snd.fst
  have ho₂ : Measurable fun y : (Field × (ℝ × ℝ) × ℝ) × DyCoord => y.2.2.2 := measurable_snd.snd.snd
  have hw : Measurable fun y : (Field × (ℝ × ℝ) × ℝ) × DyCoord => boxPoint y.1.2.1 :=
    measurable_boxPoint.comp measurable_fst.snd.fst
  have ha : Measurable fun y : (Field × (ℝ × ℝ) × ℝ) × DyCoord =>
      gridFloor y.2.1 y.2.2.1 J (boxPoint y.1.2.1).re :=
    ZeroConeRoot.measurable_gridFloor J hs ho₁ (Complex.measurable_re.comp hw)
  have hb : Measurable fun y : (Field × (ℝ × ℝ) × ℝ) × DyCoord =>
      gridFloor y.2.1 y.2.2.2 J (boxPoint y.1.2.1).im :=
    ZeroConeRoot.measurable_gridFloor J hs ho₂ (Complex.measurable_im.comp hw)
  have hℓ : Measurable fun y : (Field × (ℝ × ℝ) × ℝ) × DyCoord => (2 : ℝ) ^ (y.2.1 + (J : ℝ)) :=
    measurable_const.pow (hs.add_const _)
  have hM : Measurable fun y : (Field × (ℝ × ℝ) × ℝ) × DyCoord =>
      ZeroConeRoot.sqMass (areaMap γ y.1.1) (gridFloor y.2.1 y.2.2.1 J (boxPoint y.1.2.1).re)
        (gridFloor y.2.1 y.2.2.2 J (boxPoint y.1.2.1).im) ((2 : ℝ) ^ (y.2.1 + (J : ℝ))) :=
    ZeroConeRoot.measurable_sqMass.comp (f := fun y : (Field × (ℝ × ℝ) × ℝ) × DyCoord =>
        (areaMap γ y.1.1, gridFloor y.2.1 y.2.2.1 J (boxPoint y.1.2.1).re,
          gridFloor y.2.1 y.2.2.2 J (boxPoint y.1.2.1).im, (2 : ℝ) ^ (y.2.1 + (J : ℝ))))
      (((measurable_areaMap γ).comp measurable_fst.fst).prodMk (ha.prodMk (hb.prodMk hℓ)))
  exact (measurableSet_le measurable_const ha).inter ((measurableSet_lt (ha.add hℓ) measurable_const).inter
    ((measurableSet_le measurable_const hb).inter ((measurableSet_lt (hb.add hℓ) measurable_const).inter
      (measurableSet_lt measurable_const (hM.const_mul _)))))

theorem capLevel_mono {γ : ℝ} (hγ : 0 ≤ γ) (m : ℝ≥0∞) : Monotone (capLevel γ m) := by
  intro n n' hnn' y hy
  simp only [capLevel, mem_iUnion, mem_ofPred_eq] at hy ⊢
  obtain ⟨J, h1, h2, h3, h4, h5⟩ := hy
  refine ⟨J, h1, h2, h3, h4, h5.trans_le (mul_le_mul_of_nonneg_right ?_ zero_le)⟩
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hnn') hγ))

/-- **The capped square exists and lies in the box at every level `A ≥ n`** on the event `capLevel γ m n`,
for a field of the good set whose area map has no atom at the base point, a compatible dyadic system off the
grid at the base point, and `v ≥ 0`. The masses of the chain at the base point increase with the generation
(the squares are nested), are at most `m` at small generations (no atom) and exceed `m` at the generation of
the event, so the capped square is a square of the chain inside the square of the event
(`LatticeProb.DyadicOffset.exists_isCappedSquare_squareAt`). -/
theorem capGood_of_mem_capLevel {γ : ℝ} (hγ : 0 < γ) {m : ℝ≥0∞} (hm0 : m ≠ 0) {A : ℝ} {n : ℕ}
    (hnA : (n : ℝ) ≤ A) {X : Field} {u : ℝ × ℝ} {v : ℝ} {q : DyCoord} (hX : X ∈ goodSet γ)
    (hv : 0 ≤ v) (h₁ : IsCompatible q.2.1) (h₂ : IsCompatible q.2.2)
    (hw : IsOffGrid q.1 q.2.1 q.2.2 (boxPoint u))
    (h0 : ⨅ k : ℕ, areaMap γ X (Metric.ball (boxPoint u) (1 / ((k : ℝ) + 1))) = 0)
    (hy : ((X, u, v), q) ∈ capLevel γ m n) : capGood γ m A ((X, u, v), q) := by
  simp only [capLevel, mem_iUnion, mem_ofPred_eq] at hy
  obtain ⟨J, hb1, hb2, hb3, hb4, hmass⟩ := hy
  have hloc : ∀ K : Set ℂ, IsCompact K → areaMap γ X K < ⊤ := (areaMap_spec hγ.ne' hX).1.1
  obtain ⟨-, hA⟩ := areaMap_addConst_of_mem_goodSet hγ.ne' hX (A * (1 + v))
  have hsq : ∀ j : ℤ,
      areaMap γ (LQGMetric.addConst X (A * (1 + v))) (squareAt q.1 q.2.1 q.2.2 j (boxPoint u)) =
        ENNReal.ofReal (Real.exp (γ * (A * (1 + v)))) *
          areaMap γ X (squareAt q.1 q.2.1 q.2.2 j (boxPoint u)) := by
    intro j
    rw [hA, Measure.smul_apply, smul_eq_mul]
  have hmono : Monotone fun j : ℤ =>
      areaMap γ (LQGMetric.addConst X (A * (1 + v))) (squareAt q.1 q.2.1 q.2.2 j (boxPoint u)) :=
    fun i j hij => measure_mono (LatticeProb.DyadicOffset.squareAt_mono h₁ h₂ hw hij)
  -- the square of generation `J` has mass more than `m`
  have hhigh : m <
      areaMap γ (LQGMetric.addConst X (A * (1 + v))) (squareAt q.1 q.2.1 q.2.2 J (boxPoint u)) := by
    rw [hsq J]
    rw [ZeroConeRoot.sqMass_eq hloc] at hmass
    refine hmass.trans_le (mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) zero_le)
    have hA0 : 0 ≤ A := (Nat.cast_nonneg n).trans hnA
    have hAv : A ≤ A * (1 + v) := by nlinarith
    exact mul_le_mul_of_nonneg_left (hnA.trans hAv) hγ.le
  -- small squares of the chain have mass at most `m`
  have hlow : ∃ j : ℤ,
      areaMap γ (LQGMetric.addConst X (A * (1 + v))) (squareAt q.1 q.2.1 q.2.2 j (boxPoint u)) ≤ m := by
    have hlt : ⨅ k : ℕ, areaMap γ X (Metric.ball (boxPoint u) (1 / ((k : ℝ) + 1))) <
        m / ENNReal.ofReal (Real.exp (γ * (A * (1 + v)))) := by
      rw [h0]
      exact ENNReal.div_pos hm0 ENNReal.ofReal_ne_top
    obtain ⟨k, hk⟩ := iInf_lt_iff.1 hlt
    obtain ⟨j, hj⟩ := exists_two_rpow_add_lt q.1 (show (0 : ℝ) < 1 / ((k : ℝ) + 1) / 2 by positivity)
    have hsub : squareAt q.1 q.2.1 q.2.2 j (boxPoint u) ⊆
        Metric.ball (boxPoint u) (1 / ((k : ℝ) + 1)) := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm]
      have := norm_sub_le_of_mem_cornerSquare hz
        (LatticeProb.DyadicOffset.mem_squareAt (s := q.1) (o₁ := q.2.1) (o₂ := q.2.2) j (boxPoint u))
      linarith
    refine ⟨j, ?_⟩
    rw [hsq j]
    exact ENNReal.mul_le_of_le_div' ((measure_mono hsub).trans hk.le)
  obtain ⟨j, hjle, -, hcap⟩ := LatticeProb.DyadicOffset.exists_isCappedSquare_squareAt h₁ h₂ hw
    (ν := ⇑(areaMap γ (LQGMetric.addConst X (A * (1 + v))))) (m := m) hmono hlow ⟨J, hhigh⟩
  have hjJ : j ≤ J := by
    by_contra hlt
    exact absurd (hhigh.trans_le ((hmono (not_le.1 hlt).le).trans hjle)) (lt_irrefl _)
  -- the square of generation `J` lies in the box
  have hJbox : squareAt q.1 q.2.1 q.2.2 J (boxPoint u) ⊆ baseBox := by
    intro z hz
    obtain ⟨hz1, hz2, hz3, hz4⟩ := hz
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  show IsOffGrid q.1 q.2.1 q.2.2 (boxPoint u) ∧
    ∃ S, IsCappedSquare (dyadicSquares q.1 q.2.1 q.2.2)
      ⇑(areaMap γ (LQGMetric.addConst X (A * (1 + v)))) m (boxPoint u) S ∧ S ⊆ baseBox
  exact ⟨hw, _, hcap, fun z hz => hJbox (LatticeProb.DyadicOffset.squareAt_mono h₁ h₂ hw hjJ hz)⟩

/-- **Every good point lies in the event of some level.** For a field of the good set whose area map charges
every set of a countable basis of the plane, a base point in the open box and a dyadic system off the grid at
the base point, a square of the chain at the base point lies in the box, it has positive mass, and its mass
times `e^{γ n}` exceeds `m` for `n` large. -/
theorem exists_mem_capLevel {γ : ℝ} (hγ : 0 < γ) {m : ℝ≥0∞} (hm : m ≠ ⊤) {X : Field} {u : ℝ × ℝ}
    {v : ℝ} {q : DyCoord} (hX : X ∈ goodSet γ)
    (hpos : ∀ V : TopologicalSpace.countableBasis ℂ, 0 < areaMap γ X (V : Set ℂ))
    (hu₁ : u.1 ∈ Ioo (0 : ℝ) 1) (hu₂ : u.2 ∈ Ioo (0 : ℝ) 1)
    (hw : IsOffGrid q.1 q.2.1 q.2.2 (boxPoint u)) :
    ∃ n : ℕ, ((X, u, v), q) ∈ capLevel γ m n := by
  obtain ⟨hre, him⟩ := re_im_boxPoint u
  obtain ⟨h1, h2⟩ := hu₁
  obtain ⟨h3, h4⟩ := hu₂
  -- a square of the chain inside the box
  have hδ : 0 < min (min ((boxPoint u).re + 1 / 4) (1 / 4 - (boxPoint u).re))
      (min ((boxPoint u).im + 1 / 4) (1 / 4 - (boxPoint u).im)) :=
    lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
  obtain ⟨J, hJ⟩ := exists_two_rpow_add_lt q.1 hδ
  have hJ1 : (2 : ℝ) ^ (q.1 + (J : ℝ)) < (boxPoint u).re + 1 / 4 :=
    hJ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hJ2 : (2 : ℝ) ^ (q.1 + (J : ℝ)) < 1 / 4 - (boxPoint u).re :=
    hJ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hJ3 : (2 : ℝ) ^ (q.1 + (J : ℝ)) < (boxPoint u).im + 1 / 4 :=
    hJ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hJ4 : (2 : ℝ) ^ (q.1 + (J : ℝ)) < 1 / 4 - (boxPoint u).im :=
    hJ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hℓ : (0 : ℝ) < (2 : ℝ) ^ (q.1 + (J : ℝ)) := by positivity
  have ha1 : gridFloor q.1 q.2.1 J (boxPoint u).re ≤ (boxPoint u).re :=
    LatticeProb.DyadicOffset.latticeFloor_le hℓ _ _
  have ha2 : (boxPoint u).re < gridFloor q.1 q.2.1 J (boxPoint u).re + (2 : ℝ) ^ (q.1 + (J : ℝ)) :=
    LatticeProb.DyadicOffset.lt_latticeFloor_add hℓ _ _
  have hb1 : gridFloor q.1 q.2.2 J (boxPoint u).im ≤ (boxPoint u).im :=
    LatticeProb.DyadicOffset.latticeFloor_le hℓ _ _
  have hb2 : (boxPoint u).im < gridFloor q.1 q.2.2 J (boxPoint u).im + (2 : ℝ) ^ (q.1 + (J : ℝ)) :=
    LatticeProb.DyadicOffset.lt_latticeFloor_add hℓ _ _
  -- the square has positive mass: its interior contains the base point
  have hloc : ∀ K : Set ℂ, IsCompact K → areaMap γ X K < ⊤ := (areaMap_spec hγ.ne' hX).1.1
  have hc : 0 < ZeroConeRoot.sqMass (areaMap γ X) (gridFloor q.1 q.2.1 J (boxPoint u).re)
      (gridFloor q.1 q.2.2 J (boxPoint u).im) ((2 : ℝ) ^ (q.1 + (J : ℝ))) := by
    rw [ZeroConeRoot.sqMass_eq hloc]
    obtain ⟨V, hV, -, hVsub⟩ := (TopologicalSpace.isBasis_countableBasis ℂ).exists_subset_of_mem_open
      (LatticeProb.DyadicOffset.mem_interior_squareAt hw J) isOpen_interior
    exact (hpos ⟨V, hV⟩).trans_le (measure_mono (hVsub.trans interior_subset))
  obtain ⟨n, hn⟩ := exists_nat_lt_ofReal_exp_mul hγ hm hc.ne'
  refine ⟨n, ?_⟩
  simp only [capLevel, mem_iUnion, mem_ofPred_eq]
  exact ⟨J, by linarith, by linarith, by linarith, by linarith, hn⟩

/-! ### The capped square at the base point -/

/-- **The capped square at the base point exists and lies in the box with probability tending to one.**
For the approximating field `X + A (1 + v)` (`approxField`) of the normalized whole-plane GFF `X`, a base point
`boxPoint u` uniform on `[−1/4, 1/4)²` and an independent uniform dyadic system, the probability that the base
point lies on a grid line, or that the capped square `Ŝ_m` of mass `m` at the base point (the largest square of
the system containing it of mass at most `m`, Gwynne–Miller–Sheffield, arXiv:1705.11161, (A.2)) is missing or
not contained in the box, tends to `0` as `A → ∞`. This is the step "`Ŝ^A_m(w)` is contained in `D` with
probability tending to 1" of the proof of Lemma A.4 of Gwynne–Miller–Sheffield (arXiv:1705.11161, p. 39), here
for the box `[−1/4, 1/4)²` and the whole-plane field.

Almost surely the events `capLevel γ m n` increase to a set containing every good point
(`exists_mem_capLevel`), and on `capLevel γ m n` the capped square at level `A ≥ n` exists and lies in the box
(`capGood_of_mem_capLevel`); continuity from above of a finite measure concludes. -/
theorem tendsto_measure_not_capGood (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) {Ω' : Type} [MeasurableSpace Ω']
    (P' : Measure Ω') (X₀' : Ω' → Field) (hP : IsProbabilityMeasure P')
    (hX : LQGMetric.IsWholePlaneGFF X₀' P') {m : ℝ≥0∞} (hm0 : m ≠ 0) (hm : m ≠ ⊤) :
    Tendsto (fun A : ℝ => ((approxLaw P' X₀').prod ZeroConeRoot.uniformDyadicLaw) {y | ¬ capGood γ m A y})
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure P' := hP
  have : IsFiniteMeasure (wpLaw P' X₀') := by
    unfold wpLaw
    infer_instance
  have : IsFiniteMeasure (approxLaw P' X₀') := by
    unfold approxLaw
    infer_instance
  have hXg := ae_wpLaw_charges hγ hX
  -- the field and the base point
  have hfield : ∀ᵐ x ∂approxLaw P' X₀', (x.1 ∈ goodSet γ ∧
      ∀ V : TopologicalSpace.countableBasis ℂ, 0 < areaMap γ x.1 (V : Set ℂ)) ∧
      ⨅ k : ℕ, areaMap γ x.1 (Metric.ball (boxPoint x.2.1) (1 / ((k : ℝ) + 1))) = 0 := by
    unfold approxLaw
    have h1 : ∀ᵐ x ∂(wpLaw P' X₀').prod (unifSquareLaw.prod (unifIco 1)), x.1 ∈ goodSet γ ∧
        ∀ V : TopologicalSpace.countableBasis ℂ, 0 < areaMap γ x.1 (V : Set ℂ) :=
      ZeroConeRoot.ae_prod_fst_of_ae hXg
    have h2 : ∀ᵐ x ∂(wpLaw P' X₀').prod (unifSquareLaw.prod (unifIco 1)),
        ⨅ k : ℕ, areaMap γ x.1 (Metric.ball (boxPoint x.2.1) (1 / ((k : ℝ) + 1))) = 0 := by
      refine (Measure.ae_prod_iff_ae_ae (measurableSet_iInf_measure_ball_boxPoint γ)).2 ?_
      filter_upwards [hXg] with h hh
      exact ZeroConeRoot.ae_prod_fst_of_ae (ae_iInf_measure_ball_boxPoint hh.1)
    filter_upwards [h1, h2] with x hx1 hx2
    exact ⟨hx1, hx2⟩
  have hux : ∀ᵐ x ∂approxLaw P' X₀', x.2.1.1 ∈ Ioo (0 : ℝ) 1 ∧ x.2.1.2 ∈ Ioo (0 : ℝ) 1 ∧
      x.2.2 ∈ Ico (0 : ℝ) 1 := by
    unfold approxLaw
    have hu1 : ∀ᵐ u ∂unifSquareLaw, u.1 ∈ Ioo (0 : ℝ) 1 :=
      ZeroConeRoot.ae_prod_fst_of_ae ae_mem_Ioo_unifIco
    have hu2 : ∀ᵐ u ∂unifSquareLaw, u.2 ∈ Ioo (0 : ℝ) 1 :=
      ZeroConeRoot.ae_prod_snd_of_ae ae_mem_Ioo_unifIco
    have a1 : ∀ᵐ r ∂unifSquareLaw.prod (unifIco 1), r.1.1 ∈ Ioo (0 : ℝ) 1 :=
      ZeroConeRoot.ae_prod_fst_of_ae hu1
    have a2 : ∀ᵐ r ∂unifSquareLaw.prod (unifIco 1), r.1.2 ∈ Ioo (0 : ℝ) 1 :=
      ZeroConeRoot.ae_prod_fst_of_ae hu2
    have a3 : ∀ᵐ r ∂unifSquareLaw.prod (unifIco 1), r.2 ∈ Ico (0 : ℝ) 1 :=
      ZeroConeRoot.ae_prod_snd_of_ae LatticeProb.DyadicOffset.ae_mem_Ico_unifIco
    have a : ∀ᵐ r ∂unifSquareLaw.prod (unifIco 1), r.1.1 ∈ Ioo (0 : ℝ) 1 ∧ r.1.2 ∈ Ioo (0 : ℝ) 1 ∧
        r.2 ∈ Ico (0 : ℝ) 1 := by
      filter_upwards [a1, a2, a3] with r hr1 hr2 hr3
      exact ⟨hr1, hr2, hr3⟩
    exact ZeroConeRoot.ae_prod_snd_of_ae a
  -- the good points
  have hG : ∀ᵐ y ∂(approxLaw P' X₀').prod uniformDyadicLaw,
      ((y.1.1 ∈ goodSet γ ∧ ∀ V : TopologicalSpace.countableBasis ℂ, 0 < areaMap γ y.1.1 (V : Set ℂ)) ∧
        ⨅ k : ℕ, areaMap γ y.1.1 (Metric.ball (boxPoint y.1.2.1) (1 / ((k : ℝ) + 1))) = 0) ∧
      (y.1.2.1.1 ∈ Ioo (0 : ℝ) 1 ∧ y.1.2.1.2 ∈ Ioo (0 : ℝ) 1 ∧ y.1.2.2 ∈ Ico (0 : ℝ) 1) ∧
      (IsCompatible y.2.2.1 ∧ IsCompatible y.2.2.2) ∧
      IsOffGrid y.2.1 y.2.2.1 y.2.2.2 (boxPoint y.1.2.1) := by
    have g1 := ZeroConeRoot.ae_prod_fst_of_ae (ν := uniformDyadicLaw) hfield
    have g2 := ZeroConeRoot.ae_prod_fst_of_ae (ν := uniformDyadicLaw) hux
    have g3 : ∀ᵐ y ∂(approxLaw P' X₀').prod uniformDyadicLaw,
        IsCompatible y.2.2.1 ∧ IsCompatible y.2.2.2 :=
      ZeroConeRoot.ae_prod_snd_of_ae LatticeProb.DyadicOffset.ae_isCompatible_system
    have g4 : ∀ᵐ y ∂(approxLaw P' X₀').prod uniformDyadicLaw,
        IsOffGrid y.2.1 y.2.2.1 y.2.2.2 (boxPoint y.1.2.1) :=
      (Measure.ae_prod_iff_ae_ae measurableSet_isOffGrid_boxPoint).2
        (Eventually.of_forall fun x => LatticeProb.DyadicOffset.ae_isOffGrid_system (boxPoint x.2.1))
    filter_upwards [g1, g2, g3, g4] with y hy1 hy2 hy3 hy4
    exact ⟨hy1, hy2, hy3, hy4⟩
  -- the events `capLevel γ m n` exhaust the good points
  have hanti : Antitone fun n : ℕ => (capLevel γ m n)ᶜ := fun n n' hnn' =>
    compl_subset_compl.2 (capLevel_mono hγ.1.le m hnn')
  have hlim := tendsto_measure_iInter_atTop (μ := (approxLaw P' X₀').prod uniformDyadicLaw)
    (fun n => (measurableSet_capLevel γ m n).compl.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have hinter : (approxLaw P' X₀').prod uniformDyadicLaw (⋂ n : ℕ, (capLevel γ m n)ᶜ) = 0 := by
    refine measure_mono_null (fun y hy => ?_) (ae_iff.1 hG)
    obtain ⟨⟨X, u, v⟩, q⟩ := y
    intro hgood
    obtain ⟨⟨⟨hX, hpos⟩, -⟩, ⟨hu₁, hu₂, -⟩, -, hw⟩ := hgood
    obtain ⟨n, hn⟩ := exists_mem_capLevel hγ.1 hm (X := X) (u := u) (v := v) (q := q) hX hpos hu₁ hu₂ hw
    exact mem_iInter.1 hy n hn
  rw [hinter] at hlim
  have hlim' : Tendsto (fun A : ℝ => (approxLaw P' X₀').prod uniformDyadicLaw ((capLevel γ m ⌊A⌋₊)ᶜ))
      atTop (𝓝 0) := hlim.comp tendsto_nat_floor_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with A hA
  -- off a null set, a point outside the good event at level `A` lies outside `capLevel γ m ⌊A⌋₊`
  refine measure_mono_ae (hG.mono fun y hy => ?_)
  obtain ⟨⟨X, u, v⟩, q⟩ := y
  obtain ⟨⟨⟨hX, -⟩, h0⟩, ⟨-, -, hv⟩, ⟨h₁, h₂⟩, hw⟩ := hy
  intro hcap hlev
  exact hcap (capGood_of_mem_capLevel hγ.1 hm0 (Nat.floor_le hA) (X := X) (u := u) (v := v) (q := q) hX
    hv.1 h₁ h₂ hw h0 hlev)

end MatedCRT.ZeroConeLaw
