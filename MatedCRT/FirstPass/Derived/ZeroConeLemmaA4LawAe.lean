import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawDilation
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawShrink
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawCertBase
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawFubini

/-!
# Almost sure and vanishing-probability facts for the law clause of Lemma A.4

Elementary almost sure facts and limits of probabilities used in the proof of the law clause of
Gwynne–Miller–Sheffield (arXiv:1705.11161, Lemma A.4). Each is assembled from existing lemmas.

Two groups of statements.

For the approximating field `X + A (1 + v)` (`X` the normalized whole-plane GFF, `v` uniform on `[0, 1)`, base
point `boxPoint u`, `u` uniform on `[0, 1)²`):

* `ZeroConeLaw.ae_approxField_mem_goodSet`: the approximating field lies in the good set almost surely.
* `ZeroConeLaw.tendsto_measure_areaMap_approxField_le_one`: the probability that the total area is at most `1`
  tends to `0` as `A → ∞`.
* `ZeroConeLaw.tendsto_measure_not_massScale_pos_boxPoint`: the probability that the mass radius at the base point
  is not positive tends to `0`.
* `ZeroConeLaw.tendsto_measure_not_massScale_pos_cellPoint`: the same at the uniform point of the capped-square
  cell of the base point, for an independent uniform dyadic system and an independent uniform point of the cell.

For the `0`-quantum cone `h` with law `μ₀` and the mass rooting `massRoot γ h 0` with law `ν₁`:

* `ZeroConeLaw.ae_zeroCone_massScale_pos`: the mass radius at `0` is positive almost surely.
* `ZeroConeLaw.ae_massRootZero_mem_goodSet`: the mass rooting at `0` lies in the good set almost surely.
* `ZeroConeLaw.ae_massRootZero_cap`: under `ν₁ ⊗ (uniform dyadic system ⊗ uniform point of the square)`, almost
  surely the system is compatible and off the grid at `0`, the capped square of mass `m` at `0` exists, and the mass
  radius is positive at the uniform point of its cell.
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

/-! ### The approximating field: good set and total area -/

instance isFiniteMeasure_wpLaw {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') (X₀' : Ω' → Field)
    [IsFiniteMeasure P'] : IsFiniteMeasure (wpLaw P' X₀') := by
  unfold wpLaw
  infer_instance

instance isFiniteMeasure_approxLaw {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') (X₀' : Ω' → Field)
    [IsFiniteMeasure P'] : IsFiniteMeasure (approxLaw P' X₀') := by
  unfold approxLaw
  infer_instance

/-- The total area of a measurable family of fields is measurable. -/
theorem measurable_areaMap_univ (γ : ℝ) {β : Type*} [MeasurableSpace β] {h : β → Field} (hh : Measurable h) :
    Measurable fun x => areaMap γ (h x) univ := by
  have h0 := (Measure.measurable_coe MeasurableSet.univ).comp ((measurable_areaMap γ).comp hh)
  simp only [Function.comp_def] at h0
  exact h0

/-- Almost surely under the law of `(X, u, v)`: `X` is good and charges every set of a countable basis of ℂ, and `v ∈ [0, 1)`. -/
theorem ae_approxLaw_charges {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {Ω' : Type} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X₀' : Ω' → Field}
    (hX : LQGMetric.IsWholePlaneGFF X₀' P') :
    ∀ᵐ x ∂approxLaw P' X₀', (x.1 ∈ goodSet γ ∧ ∀ V : TopologicalSpace.countableBasis ℂ,
      0 < areaMap γ x.1 (V : Set ℂ)) ∧ x.2.2 ∈ Ico (0 : ℝ) 1 := by
  have h1 : ∀ᵐ x ∂approxLaw P' X₀', x.1 ∈ goodSet γ ∧ ∀ V : TopologicalSpace.countableBasis ℂ,
      0 < areaMap γ x.1 (V : Set ℂ) :=
    ZeroConeRoot.ae_prod_fst_of_ae (ae_wpLaw_charges hγ hX)
  have h2 : ∀ᵐ x ∂approxLaw P' X₀', x.2.2 ∈ Ico (0 : ℝ) 1 :=
    ZeroConeRoot.ae_prod_snd_of_ae (ZeroConeRoot.ae_prod_snd_of_ae LatticeProb.DyadicOffset.ae_mem_Ico_unifIco)
  filter_upwards [h1, h2] with x hx1 hx2
  exact ⟨hx1, hx2⟩

/-- **The approximating field lies in the good set almost surely**: `X + A (1 + v)` with `X` the normalized
whole-plane GFF (`ae_wpLaw_charges`, `areaMap_addConst_of_mem_goodSet`). -/
theorem ae_approxField_mem_goodSet (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) {Ω' : Type} [MeasurableSpace Ω']
    (P' : Measure Ω') (X₀' : Ω' → Field) (hP : IsProbabilityMeasure P')
    (hX : LQGMetric.IsWholePlaneGFF X₀' P') (A : ℝ) :
    ∀ᵐ x ∂approxLaw P' X₀', approxField A x ∈ ConeAreaCovariance.goodSet γ := by
  have : IsProbabilityMeasure P' := hP
  filter_upwards [ae_approxLaw_charges hγ hX] with x hx
  exact (areaMap_addConst_of_mem_goodSet hγ.1.ne' hx.1.1 _).1

/-- The total area of the approximating field is at least `e^{γ A}` times that of `X`, for `A ≥ 0`. -/
theorem areaMap_approxField_univ_ge {γ : ℝ} (hγ : 0 < γ) {x : Field × (ℝ × ℝ) × ℝ}
    (hx : x.1 ∈ goodSet γ) (hv : x.2.2 ∈ Ico (0 : ℝ) 1) {A : ℝ} (hA : 0 ≤ A) :
    ENNReal.ofReal (Real.exp (γ * A)) * areaMap γ x.1 univ ≤ areaMap γ (approxField A x) univ := by
  have e : approxField A x = LQGMetric.addConst x.1 (A * (1 + x.2.2)) := rfl
  obtain ⟨-, hM⟩ := areaMap_addConst_of_mem_goodSet hγ.ne' hx (A * (1 + x.2.2))
  rw [e, hM, Measure.smul_apply, smul_eq_mul]
  refine mul_le_mul' ?_ le_rfl
  have hAv : A ≤ A * (1 + x.2.2) := by nlinarith [mul_nonneg hA hv.1]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hAv hγ.le))

/-- Almost surely `X` is good, `v ∈ [0, 1)` and the total area of `X` is positive. -/
theorem ae_approxLaw_areaMap_univ_ne_zero {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {Ω' : Type} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X₀' : Ω' → Field}
    (hX : LQGMetric.IsWholePlaneGFF X₀' P') :
    ∀ᵐ x ∂approxLaw P' X₀', (x.1 ∈ goodSet γ ∧ x.2.2 ∈ Ico (0 : ℝ) 1) ∧ areaMap γ x.1 univ ≠ 0 := by
  filter_upwards [ae_approxLaw_charges hγ hX] with x hx
  refine ⟨⟨hx.1.1, hx.2⟩, ?_⟩
  obtain ⟨V, hV, h0, hsub⟩ := (TopologicalSpace.isBasis_countableBasis ℂ).exists_subset_of_mem_open
    (Set.mem_univ (0 : ℂ)) isOpen_univ
  have hpos := hx.1.2 ⟨V, hV⟩
  exact (lt_of_lt_of_le hpos (measure_mono hsub)).ne'

/-- **The total area of the approximating field exceeds `1` with probability tending to `1`**: the probability
that `areaMap γ (X + A (1 + v)) ℂ ≤ 1` tends to `0` as `A → ∞`. Almost surely the area of `X` is positive and the
area of `X + A (1 + v)` is at least `e^{γ A}` times it; the events `{e^{γ n} μ_X(ℂ) ≤ 1}` decrease to a null
set. -/
theorem tendsto_measure_areaMap_approxField_le_one (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) {Ω' : Type}
    [MeasurableSpace Ω'] (P' : Measure Ω') (X₀' : Ω' → Field) (hP : IsProbabilityMeasure P')
    (hX : LQGMetric.IsWholePlaneGFF X₀' P') :
    Tendsto (fun A : ℝ => approxLaw P' X₀'
      {x | ConeAreaCovariance.areaMap γ (approxField A x) Set.univ ≤ 1}) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P' := hP
  have hae := ae_approxLaw_areaMap_univ_ne_zero hγ hX
  have hM : Measurable fun x : Field × (ℝ × ℝ) × ℝ => areaMap γ x.1 univ :=
    measurable_areaMap_univ γ measurable_fst
  set F : ℕ → Set (Field × (ℝ × ℝ) × ℝ) :=
    fun n => {x | ENNReal.ofReal (Real.exp (γ * n)) * areaMap γ x.1 univ ≤ 1} with hFdef
  have hFm : ∀ n, MeasurableSet (F n) := fun n => measurableSet_le (measurable_const.mul hM) measurable_const
  have hanti : Antitone F := by
    intro n n' hnn' x hx
    have hle : ENNReal.ofReal (Real.exp (γ * n)) ≤ ENNReal.ofReal (Real.exp (γ * n')) :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hnn') hγ.1.le))
    exact (mul_le_mul' hle le_rfl).trans hx
  have hlim := tendsto_measure_iInter_atTop (μ := approxLaw P' X₀')
    (fun n => (hFm n).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have hinter : approxLaw P' X₀' (⋂ n : ℕ, F n) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hae)
    intro hgood
    obtain ⟨n, hn⟩ := exists_nat_lt_ofReal_exp_mul hγ.1 ENNReal.one_ne_top hgood.2
    exact absurd (mem_iInter.1 hx n) (not_le.2 hn)
  rw [hinter] at hlim
  have hlim' : Tendsto (fun A : ℝ => approxLaw P' X₀' (F ⌊A⌋₊)) atTop (𝓝 0) :=
    hlim.comp tendsto_nat_floor_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with A hA
  refine measure_mono_ae (hae.mono fun x hx hxE => ?_)
  have h1 := areaMap_approxField_univ_ge hγ.1 hx.1.1 hx.1.2 hA
  have h2 : ENNReal.ofReal (Real.exp (γ * (⌊A⌋₊ : ℝ))) ≤ ENNReal.ofReal (Real.exp (γ * A)) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Nat.floor_le hA) hγ.1.le))
  exact (mul_le_mul' h2 le_rfl).trans (h1.trans hxE)

/-! ### Positivity of the mass radius at the base point -/

theorem injective_boxPoint : Function.Injective boxPoint := by
  intro u v h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  rw [(re_im_boxPoint u).1, (re_im_boxPoint v).1] at h1
  rw [(re_im_boxPoint u).2, (re_im_boxPoint v).2] at h2
  exact Prod.ext (by linarith) (by linarith)

/-- For a field of the good set with total area more than `1`, the mass radius is positive at the base point
`boxPoint u` for almost every `u` (the exceptional points form a countable set and `boxPoint` is injective). -/
theorem ae_unifSquareLaw_massScale_pos_boxPoint {γ : ℝ} {h : Field} (hh : h ∈ goodSet γ)
    (h1 : (1 : ℝ≥0∞) < areaMap γ h univ) :
    ∀ᵐ u ∂unifSquareLaw, 0 < massScale γ h (boxPoint u) :=
  ae_iff.2 (unifSquareLaw_eq_zero_of_countable
    ((countable_setOf_not_massScale_pos hh h1).preimage injective_boxPoint))

/-- Almost surely under the law of `(X, u, v)`, the mass radius of the approximating field is positive at the base
point as soon as its total area is more than `1`. -/
theorem ae_approxLaw_massScale_pos_boxPoint (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) {Ω' : Type}
    [MeasurableSpace Ω'] (P' : Measure Ω') (X₀' : Ω' → Field) (hP : IsProbabilityMeasure P')
    (hX : LQGMetric.IsWholePlaneGFF X₀' P') (A : ℝ) :
    ∀ᵐ x ∂approxLaw P' X₀', 1 < areaMap γ (approxField A x) univ →
      0 < massScale γ (approxField A x) (boxPoint x.2.1) := by
  have : IsProbabilityMeasure P' := hP
  have hf := Fubini.measurable_approxField A
  have h1 : Measurable fun x : Field × (ℝ × ℝ) × ℝ => areaMap γ (approxField A x) univ :=
    measurable_areaMap_univ γ hf
  have hb : Measurable fun x : Field × (ℝ × ℝ) × ℝ => boxPoint x.2.1 :=
    measurable_boxPoint.comp measurable_snd.fst
  have h2 : Measurable fun x : Field × (ℝ × ℝ) × ℝ => massScale γ (approxField A x) (boxPoint x.2.1) :=
    measurable_massScale_comp γ hf hb
  have hmeas : MeasurableSet {x : Field × (ℝ × ℝ) × ℝ | 1 < areaMap γ (approxField A x) univ →
      0 < massScale γ (approxField A x) (boxPoint x.2.1)} :=
    measurableSet_setOfPred.2 (Measurable.imp (measurableSet_setOfPred.1 (measurableSet_lt measurable_const h1))
      (measurableSet_setOfPred.1 (measurableSet_lt measurable_const h2)))
  unfold approxLaw
  refine (Measure.ae_prod_iff_ae_ae hmeas).2 ?_
  filter_upwards [ae_wpLaw_charges hγ hX] with X hX'
  have hsec := measurable_prodMk_left (x := X) hmeas
  refine (Measure.ae_prod_iff_ae_ae hsec).2 ((Measure.ae_ae_comm (μ := unifSquareLaw) (ν := unifIco 1)
    (p := fun (u : ℝ × ℝ) (v : ℝ) => 1 < areaMap γ (approxField A (X, (u, v))) univ →
      0 < massScale γ (approxField A (X, (u, v))) (boxPoint (X, (u, v)).2.1)) hsec).2 ?_)
  refine Eventually.of_forall fun v => ?_
  have hgood : LQGMetric.addConst X (A * (1 + v)) ∈ goodSet γ :=
    (areaMap_addConst_of_mem_goodSet hγ.1.ne' hX'.1 _).1
  by_cases h1v : 1 < areaMap γ (LQGMetric.addConst X (A * (1 + v))) univ
  · filter_upwards [ae_unifSquareLaw_massScale_pos_boxPoint hgood h1v] with u hu _
    exact hu
  · exact Eventually.of_forall fun u hu => absurd hu h1v

/-- **The mass radius at the base point is positive with probability tending to `1`**: the probability that
`massScale γ (X + A (1 + v)) (boxPoint u) ≤ 0` tends to `0` as `A → ∞`. Off the event that the total area is at most
`1` (`tendsto_measure_areaMap_approxField_le_one`) and a null event (the atoms of the area measure, a countable set,
for the injective map `boxPoint`), the mass radius is positive. -/
theorem tendsto_measure_not_massScale_pos_boxPoint (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) {Ω' : Type}
    [MeasurableSpace Ω'] (P' : Measure Ω') (X₀' : Ω' → Field) (hP : IsProbabilityMeasure P')
    (hX : LQGMetric.IsWholePlaneGFF X₀' P') :
    Tendsto (fun A : ℝ => approxLaw P' X₀'
      {x | ¬ 0 < massScale γ (approxField A x) (boxPoint x.2.1)}) atTop (𝓝 0) := by
  have hB := tendsto_measure_areaMap_approxField_le_one γ hγ P' X₀' hP hX
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB (fun _ => zero_le) fun A => ?_
  refine measure_mono_ae ((ae_approxLaw_massScale_pos_boxPoint γ hγ P' X₀' hP hX A).mono fun x hx hxn => ?_)
  exact not_lt.1 fun h1 => hxn (hx h1)

/-! ### Positivity of the mass radius at the point of the capped-square cell -/

/-- For a field of the good set with total area more than `1`, the mass radius is positive at almost every point
of any cell `cellPoint (cellAt ν D m w) U`, `U` uniform on the unit square (the side of the cell is positive). -/
theorem ae_unifSquareLaw_massScale_pos_cellPoint {γ : ℝ} {h : Field} (hh : h ∈ goodSet γ)
    (h1 : (1 : ℝ≥0∞) < areaMap γ h univ) (ν : Measure ℂ) (D : DyCoord) (m : ℝ≥0∞) (w : ℂ) :
    ∀ᵐ U ∂unifSquareLaw, 0 < massScale γ h (cellPoint (cellAt ν D m w) U) :=
  ae_massScale_pos_affine hh h1 (Zq := fun U => cellPoint (cellAt ν D m w) U)
    (a := (cellAt ν D m w).1) (c := (cellAt ν D m w).2.1) (ℓ := (cellAt ν D m w).2.2)
    (Real.rpow_pos_of_pos two_pos _) fun _ => rfl

theorem measurable_massScale_cellPoint (γ : ℝ) {β : Type*} [MeasurableSpace β] {h : β → Field}
    {ν : β → Measure ℂ} {D : β → DyCoord} {w : β → ℂ} {U : β → ℝ × ℝ} (m : ℝ≥0∞)
    (hh : Measurable h) (hν : Measurable ν) (hD : Measurable D) (hw : Measurable w) (hU : Measurable U) :
    Measurable fun x => massScale γ (h x) (cellPoint (cellAt (ν x) (D x) m (w x)) (U x)) := by
  have hcell : Measurable fun x => cellAt (ν x) (D x) m (w x) := by
    have h0 := (measurable_cellAt m).comp (f := fun x => (ν x, D x, w x)) (hν.prodMk (hD.prodMk hw))
    simp only [Function.comp_def] at h0
    exact h0
  have hpt : Measurable fun x => cellPoint (cellAt (ν x) (D x) m (w x)) (U x) := by
    have h0 := measurable_cellPoint.comp (f := fun x => (cellAt (ν x) (D x) m (w x), U x)) (hcell.prodMk hU)
    simp only [Function.comp_def] at h0
    exact h0
  exact measurable_massScale_comp γ hh hpt

/-- Almost surely, the mass radius of the approximating field is positive at the point `cellPoint (cellAt ..) U`
of the cell of the base point, for an independent uniform dyadic system `D` and uniform point `U`, as soon as the
total area is more than `1`. -/
theorem ae_approxLaw_massScale_pos_cellPoint (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) {Ω' : Type}
    [MeasurableSpace Ω'] (P' : Measure Ω') (X₀' : Ω' → Field) (hP : IsProbabilityMeasure P')
    (hX : LQGMetric.IsWholePlaneGFF X₀' P') (m : ℝ≥0∞) (A : ℝ) :
    ∀ᵐ z ∂((approxLaw P' X₀').prod uniformDyadicLaw).prod unifSquareLaw,
      1 < areaMap γ (approxField A z.1.1) univ →
        0 < massScale γ (approxField A z.1.1)
          (cellPoint (cellAt (areaMap γ (approxField A z.1.1)) z.1.2 m (boxPoint z.1.1.2.1)) z.2) := by
  have hf : Measurable fun z : ((Field × (ℝ × ℝ) × ℝ) × DyCoord) × (ℝ × ℝ) => approxField A z.1.1 :=
    (Fubini.measurable_approxField A).comp (measurable_fst.fst)
  have h1 : Measurable fun z : ((Field × (ℝ × ℝ) × ℝ) × DyCoord) × (ℝ × ℝ) =>
      areaMap γ (approxField A z.1.1) univ :=
    measurable_areaMap_univ γ hf
  have h2 : Measurable fun z : ((Field × (ℝ × ℝ) × ℝ) × DyCoord) × (ℝ × ℝ) =>
      massScale γ (approxField A z.1.1)
        (cellPoint (cellAt (areaMap γ (approxField A z.1.1)) z.1.2 m (boxPoint z.1.1.2.1)) z.2) :=
    measurable_massScale_cellPoint γ m hf ((measurable_areaMap γ).comp hf) measurable_fst.snd
      (measurable_boxPoint.comp measurable_fst.fst.snd.fst) measurable_snd
  have hmeas : MeasurableSet {z : ((Field × (ℝ × ℝ) × ℝ) × DyCoord) × (ℝ × ℝ) |
      1 < areaMap γ (approxField A z.1.1) univ →
        0 < massScale γ (approxField A z.1.1)
          (cellPoint (cellAt (areaMap γ (approxField A z.1.1)) z.1.2 m (boxPoint z.1.1.2.1)) z.2)} :=
    measurableSet_setOfPred.2 (Measurable.imp (measurableSet_setOfPred.1 (measurableSet_lt measurable_const h1))
      (measurableSet_setOfPred.1 (measurableSet_lt measurable_const h2)))
  refine (Measure.ae_prod_iff_ae_ae hmeas).2 ?_
  have hgood : ∀ᵐ y ∂(approxLaw P' X₀').prod uniformDyadicLaw, approxField A y.1 ∈ goodSet γ :=
    ZeroConeRoot.ae_prod_fst_of_ae (ae_approxField_mem_goodSet γ hγ P' X₀' hP hX A)
  filter_upwards [hgood] with y hy
  by_cases h1y : 1 < areaMap γ (approxField A y.1) univ
  · filter_upwards [ae_unifSquareLaw_massScale_pos_cellPoint hy h1y (areaMap γ (approxField A y.1)) y.2 m
      (boxPoint y.1.2.1)] with U hU _
    exact hU
  · exact Eventually.of_forall fun U hu => absurd hu h1y

/-- **The mass radius at the point of the capped-square cell is positive with probability tending to `1`**: for an
independent uniform dyadic system and an independent uniform point of the cell of the base point, the probability
that the mass radius at the cell point is not positive tends to `0` as `A → ∞`. The event is, up to a null set,
contained in the product of the event of `tendsto_measure_areaMap_approxField_le_one` with the other factors. -/
theorem tendsto_measure_not_massScale_pos_cellPoint (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) {Ω' : Type}
    [MeasurableSpace Ω'] (P' : Measure Ω') (X₀' : Ω' → Field) (hP : IsProbabilityMeasure P')
    (hX : LQGMetric.IsWholePlaneGFF X₀' P') (m : ℝ≥0∞) :
    Tendsto (fun A : ℝ => (((approxLaw P' X₀').prod ZeroConeRoot.uniformDyadicLaw).prod
        ZeroConeRoot.unifSquareLaw)
      {z | ¬ 0 < massScale γ (approxField A z.1.1)
        (cellPoint (cellAt (ConeAreaCovariance.areaMap γ (approxField A z.1.1)) z.1.2 m
          (boxPoint z.1.1.2.1)) z.2)}) atTop (𝓝 0) := by
  have hB := tendsto_measure_areaMap_approxField_le_one γ hγ P' X₀' hP hX
  have heq : ∀ A : ℝ, (((approxLaw P' X₀').prod uniformDyadicLaw).prod unifSquareLaw)
      (({x | areaMap γ (approxField A x) univ ≤ 1} ×ˢ (univ : Set DyCoord)) ×ˢ (univ : Set (ℝ × ℝ))) =
      approxLaw P' X₀' {x | areaMap γ (approxField A x) univ ≤ 1} := by
    intro A
    rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, mul_one]
  have hB' : Tendsto (fun A : ℝ => (((approxLaw P' X₀').prod uniformDyadicLaw).prod unifSquareLaw)
      (({x | areaMap γ (approxField A x) univ ≤ 1} ×ˢ (univ : Set DyCoord)) ×ˢ (univ : Set (ℝ × ℝ))))
      atTop (𝓝 0) := hB.congr fun A => (heq A).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB' (fun _ => zero_le) fun A => ?_
  refine measure_mono_ae ((ae_approxLaw_massScale_pos_cellPoint γ hγ P' X₀' hP hX m A).mono
    fun z hz hzn => ?_)
  exact ⟨⟨not_lt.1 fun h1 => hzn (hz h1), trivial⟩, trivial⟩

/-! ### The `0`-quantum cone: mass radius and area data -/

/-- **The mass radius of the `0`-quantum cone at `0` is positive**, almost surely: its area measure is finite on
compacts, has no atom at `0` and infinite total mass. -/
theorem ae_zeroCone_massScale_pos (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) {Ω' : Type} [MeasurableSpace Ω']
    (P' : Measure Ω') (X₀' : Ω' → Field) (b b' : ℝ≥0 → Ω' → ℝ) (hP : IsProbabilityMeasure P')
    (hX : LQGMetric.IsWholePlaneGFF X₀' P') (hb : IsBrownianReal b P') (hb' : IsBrownianReal b' P')
    (hXbb : IndepFun X₀' (fun ω => ((fun t => b t ω), (fun t => b' t ω))) P')
    (hbb' : IndepFun (fun ω t => b t ω) (fun ω t => b' t ω) P') :
    ∀ᵐ f ∂P'.map (zeroConeFieldOf γ X₀' b b'), 0 < massScale γ f 0 := by
  filter_upwards [ae_zeroCone_areaData γ hγ P' X₀' b b' hP hX hb hb' hXbb hbb'] with f hf
  obtain ⟨hg, hinf, hno⟩ := hf
  exact massRadius_pos_of_one_lt (areaMap_lt_top_of_mem_goodSet hg) hno
    (by rw [hinf]; exact ENNReal.one_lt_top)

/-- **The mass rooting at `0` of the `0`-quantum cone lies in the good set and has infinite total area**, almost
surely. -/
theorem ae_massRootZero_areaData (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) {Ω' : Type} [MeasurableSpace Ω']
    (P' : Measure Ω') (X₀' : Ω' → Field) (b b' : ℝ≥0 → Ω' → ℝ) (hP : IsProbabilityMeasure P')
    (hX : LQGMetric.IsWholePlaneGFF X₀' P') (hb : IsBrownianReal b P') (hb' : IsBrownianReal b' P')
    (hXbb : IndepFun X₀' (fun ω => ((fun t => b t ω), (fun t => b' t ω))) P')
    (hbb' : IndepFun (fun ω t => b t ω) (fun ω t => b' t ω) P') :
    ∀ᵐ g ∂(P'.map (zeroConeFieldOf γ X₀' b b')).map (fun f => massRoot γ f 0),
      g ∈ ConeAreaCovariance.goodSet γ ∧ ConeAreaCovariance.areaMap γ g Set.univ = ⊤ := by
  have hF : Measurable fun f : Field => massRoot γ f 0 :=
    measurable_massRoot_comp γ measurable_id measurable_const
  have hset : MeasurableSet {g : Field | g ∈ goodSet γ ∧ areaMap γ g univ = ⊤} :=
    (measurableSet_goodSet γ).inter
      (measurableSet_eq_fun (measurable_areaMap_univ γ measurable_id) measurable_const)
  refine (ae_map_iff hF.aemeasurable hset).2 ?_
  filter_upwards [ae_zeroCone_areaData γ hγ P' X₀' b b' hP hX hb hb' hXbb hbb',
    ae_zeroCone_massScale_pos γ hγ P' X₀' b b' hP hX hb hb' hXbb hbb'] with f hf hc
  obtain ⟨hg, hinf, -⟩ := hf
  refine ⟨?_, ?_⟩
  · rw [massRoot_of_pos hc]
    exact lqgSimilarityField_mem_goodSet hγ.1.ne' hg hc 0
  · rw [areaMap_massRoot hγ.1.ne' hg hc, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ]
    exact hinf

/-- **The mass rooting at `0` of the `0`-quantum cone lies in the good set**, almost surely. -/
theorem ae_massRootZero_mem_goodSet (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) {Ω' : Type} [MeasurableSpace Ω']
    (P' : Measure Ω') (X₀' : Ω' → Field) (b b' : ℝ≥0 → Ω' → ℝ) (hP : IsProbabilityMeasure P')
    (hX : LQGMetric.IsWholePlaneGFF X₀' P') (hb : IsBrownianReal b P') (hb' : IsBrownianReal b' P')
    (hXbb : IndepFun X₀' (fun ω => ((fun t => b t ω), (fun t => b' t ω))) P')
    (hbb' : IndepFun (fun ω t => b t ω) (fun ω t => b' t ω) P') :
    ∀ᵐ g ∂(P'.map (zeroConeFieldOf γ X₀' b b')).map (fun f => massRoot γ f 0),
      g ∈ ConeAreaCovariance.goodSet γ :=
  (ae_massRootZero_areaData γ hγ P' X₀' b b' hP hX hb hb' hXbb hbb').mono fun _ hg => hg.1

/-! ### The capped square of the mass rooting at the origin -/

/-- **The event that the dyadic system is off the grid at `w` and the capped square of mass `m` at `w` exists.** -/
def cappedAt (γ : ℝ) (m : ℝ≥0∞) (H : Field) (D : DyCoord) (w : ℂ) : Prop :=
  IsOffGrid D.1 D.2.1 D.2.2 w ∧
    ∃ S, IsCappedSquare (dyadicSquares D.1 D.2.1 D.2.2) ⇑(areaMap γ H) m w S

/-- At an off-grid point, a capped square exists exactly when the generations of mass at most `m` have a largest
square. -/
theorem cappedAt_iff_squareAt {γ : ℝ} {m : ℝ≥0∞} {H : Field} {D : DyCoord} {w : ℂ} :
    cappedAt γ m H D w ↔ IsOffGrid D.1 D.2.1 D.2.2 w ∧ ∃ j : ℤ, chainMassAt (areaMap γ H) D j w ≤ m ∧
      ∀ j' : ℤ, chainMassAt (areaMap γ H) D j' w ≤ m →
        squareAt D.1 D.2.1 D.2.2 j' w ⊆ squareAt D.1 D.2.1 D.2.2 j w := by
  have hcm : ∀ j : ℤ, chainMassAt (areaMap γ H) D j w = areaMap γ H (squareAt D.1 D.2.1 D.2.2 j w) := by
    intro j
    rw [chainMassAt, ZeroConeRoot.sqMass_eq (Fubini.areaMap_lt_top_compact γ H), squareAt]
  refine and_congr_right fun hw => ?_
  constructor
  · rintro ⟨S, hS⟩
    obtain ⟨j, rfl⟩ := LatticeProb.DyadicOffset.eq_squareAt_of_mem hw hS.mem_family hS.mem
    refine ⟨j, ?_, fun j' hj' => ?_⟩
    · rw [hcm]
      exact hS.mass_le
    · rw [hcm] at hj'
      exact hS.subset (LatticeProb.DyadicOffset.squareAt_mem_dyadicSquares j' w)
        (LatticeProb.DyadicOffset.mem_squareAt j' w) hj'
  · rintro ⟨j, hj, hmax⟩
    refine ⟨squareAt D.1 D.2.1 D.2.2 j w, ⟨⟨LatticeProb.DyadicOffset.squareAt_mem_dyadicSquares j w,
      LatticeProb.DyadicOffset.mem_squareAt j w, by rw [← hcm]; exact hj⟩, ?_⟩⟩
    rintro S' ⟨hS'f, hwS', hmS'⟩
    obtain ⟨j', rfl⟩ := LatticeProb.DyadicOffset.eq_squareAt_of_mem hw hS'f hwS'
    exact hmax j' (by rw [hcm]; exact hmS')

/-- The event `cappedAt` in terms of the corners of the squares of the chain. -/
theorem cappedAt_iff_corner {γ : ℝ} {m : ℝ≥0∞} {H : Field} {D : DyCoord} {w : ℂ} :
    cappedAt γ m H D w ↔ IsOffGrid D.1 D.2.1 D.2.2 w ∧ ∃ j : ℤ, chainMassAt (areaMap γ H) D j w ≤ m ∧
      ∀ j' : ℤ, chainMassAt (areaMap γ H) D j' w ≤ m →
        (gridFloor D.1 D.2.1 j w.re ≤ gridFloor D.1 D.2.1 j' w.re ∧
          gridFloor D.1 D.2.1 j' w.re + (2 : ℝ) ^ (D.1 + (j' : ℝ)) ≤
            gridFloor D.1 D.2.1 j w.re + (2 : ℝ) ^ (D.1 + (j : ℝ)) ∧
          gridFloor D.1 D.2.2 j w.im ≤ gridFloor D.1 D.2.2 j' w.im ∧
          gridFloor D.1 D.2.2 j' w.im + (2 : ℝ) ^ (D.1 + (j' : ℝ)) ≤
            gridFloor D.1 D.2.2 j w.im + (2 : ℝ) ^ (D.1 + (j : ℝ))) := by
  rw [cappedAt_iff_squareAt]
  refine and_congr_right fun _ => exists_congr fun j => and_congr Iff.rfl ?_
  refine forall_congr' fun j' => imp_congr Iff.rfl ?_
  exact Fubini.cornerSquare_subset_iff (Real.rpow_nonneg two_pos.le _)

/-- The predicate "a capped square exists" is measurable in the data of the chain. -/
theorem measurable_pred_capped {P : Type*} [MeasurableSpace P] {M : ℤ → P → ℝ≥0∞} {a b ℓ : ℤ → P → ℝ}
    (hM : ∀ j, Measurable (M j)) (ha : ∀ j, Measurable (a j)) (hb : ∀ j, Measurable (b j))
    (hℓ : ∀ j, Measurable (ℓ j)) (m : ℝ≥0∞) :
    Measurable fun p : P => ∃ j : ℤ, M j p ≤ m ∧
      ∀ j' : ℤ, M j' p ≤ m → (a j p ≤ a j' p ∧ a j' p + ℓ j' p ≤ a j p + ℓ j p ∧
        b j p ≤ b j' p ∧ b j' p + ℓ j' p ≤ b j p + ℓ j p) := by
  refine Measurable.exists fun j => ?_
  have hMm : ∀ j, Measurable fun p : P => M j p ≤ m := fun j =>
    measurableSet_setOfPred.1 (measurableSet_le (hM j) measurable_const)
  have hle : ∀ f g : P → ℝ, Measurable f → Measurable g → Measurable fun p : P => f p ≤ g p :=
    fun f g hf hg => measurableSet_setOfPred.1 (measurableSet_le hf hg)
  refine (hMm j).and (Measurable.forall fun j' => (hMm j').imp ?_)
  exact (hle _ _ (ha j) (ha j')).and ((hle _ _ ((ha j').add (hℓ j')) ((ha j).add (hℓ j))).and
    ((hle _ _ (hb j) (hb j')).and (hle _ _ ((hb j').add (hℓ j')) ((hb j).add (hℓ j)))))

/-- The event `cappedAt` is measurable in the field, the system and the point. -/
theorem measurableSet_cappedAt (γ : ℝ) (m : ℝ≥0∞) :
    MeasurableSet {p : Field × DyCoord × ℂ | cappedAt γ m p.1 p.2.1 p.2.2} := by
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
  have hpred := measurable_pred_capped
    (M := fun (j : ℤ) (p : Field × DyCoord × ℂ) => chainMassAt (areaMap γ p.1) p.2.1 j p.2.2)
    (a := fun (j : ℤ) (p : Field × DyCoord × ℂ) => gridFloor p.2.1.1 p.2.1.2.1 j p.2.2.re)
    (b := fun (j : ℤ) (p : Field × DyCoord × ℂ) => gridFloor p.2.1.1 p.2.1.2.2 j p.2.2.im)
    (ℓ := fun (j : ℤ) (p : Field × DyCoord × ℂ) => (2 : ℝ) ^ (p.2.1.1 + (j : ℝ))) hM ha hb hℓ m
  have hoff : Measurable fun p : Field × DyCoord × ℂ => IsOffGrid p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2 :=
    measurableSet_setOfPred.1 Fubini.measurableSet_isOffGrid_prod
  refine measurableSet_setOfPred.2 ?_
  simp_rw [cappedAt_iff_corner]
  exact hoff.and hpred

/-- The event `cappedAt` at the origin is measurable in the field, the system and a further coordinate. -/
theorem measurableSet_cappedAt_zero (γ : ℝ) (m : ℝ≥0∞) :
    MeasurableSet {y : Field × DyCoord × (ℝ × ℝ) | cappedAt γ m y.1 y.2.1 0} := by
  have hf : Measurable fun y : Field × DyCoord × (ℝ × ℝ) => ((y.1, y.2.1, (0 : ℂ)) : Field × DyCoord × ℂ) :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_const)
  have h := (measurableSet_cappedAt γ m).preimage hf
  simpa only [preimage_ofPred_eq] using h

/-- **The capped square of the mass rooting at `0` exists almost surely**: for the law `ν₁` of the mass rooting at
`0` of the `0`-quantum cone and an independent uniform dyadic system, almost surely the system is off the grid at `0`
and the capped square of mass `m` at `0` exists. The capped squares of the cone exist almost surely
(`ae_exists_isCappedSquare_zeroCone`), those of the mass rooting are their images for the transported system
(`isCappedSquare_simCoord_zero`), and the transport of the system preserves the law
(`measurePreserving_simCoord_triple`). -/
theorem ae_massRootZero_cappedAt (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) {Ω' : Type} [MeasurableSpace Ω']
    (P' : Measure Ω') (X₀' : Ω' → Field) (b b' : ℝ≥0 → Ω' → ℝ) (hP : IsProbabilityMeasure P')
    (hX : LQGMetric.IsWholePlaneGFF X₀' P') (hb : IsBrownianReal b P') (hb' : IsBrownianReal b' P')
    (hXbb : IndepFun X₀' (fun ω => ((fun t => b t ω), (fun t => b' t ω))) P')
    (hbb' : IndepFun (fun ω t => b t ω) (fun ω t => b' t ω) P') {m : ℝ≥0∞} (hm0 : m ≠ 0) (hmT : m ≠ ∞) :
    ∀ᵐ x ∂((P'.map (zeroConeFieldOf γ X₀' b b')).map (fun f => massRoot γ f 0)).prod
        (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw),
      cappedAt γ m x.1 x.2.1 0 := by
  set μ := P'.map (zeroConeFieldOf γ X₀' b b') with hμ
  have : IsProbabilityMeasure P' := hP
  have hHm : AEMeasurable (zeroConeFieldOf γ X₀' b b') P' :=
    ZeroConeRoot.aemeasurable_zeroConeFieldOf γ hX hb hb' hbb'
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hHm).2 hP
  have hdata := ae_zeroCone_areaData γ hγ P' X₀' b b' hP hX hb hb' hXbb hbb'
  have hc := ae_zeroCone_massScale_pos γ hγ P' X₀' b b' hP hX hb hb' hXbb hbb'
  have hMv0 := hdata.mono fun f hf => (ConeAreaCovariance.areaMap_spec hγ.1.ne' hf.1).1
  have hA2 := ae_exists_isCappedSquare_zeroCone γ hγ P' X₀' b b' hP hX hb hb' hXbb hbb'
    (ConeAreaCovariance.areaMap γ) (ConeAreaCovariance.measurable_areaMap γ) hMv0
  have hS3 := ae_prod_assoc_of_ae μ uniformDyadicLaw unifSquareLaw
    (p := fun p : Field × DyCoord => ∃ S, IsCappedSquare (dyadicSquares p.2.1 p.2.2.1 p.2.2.2)
      (⇑(ConeAreaCovariance.areaMap γ p.1)) m 0 S) (hA2.mono fun p hp => hp m hm0 hmT)
  have hdata3 : ∀ᵐ x ∂μ.prod (uniformDyadicLaw.prod unifSquareLaw), x.1 ∈ goodSet γ :=
    ZeroConeRoot.ae_prod_fst_of_ae (hdata.mono fun f hf => hf.1)
  have hc3 : ∀ᵐ x ∂μ.prod (uniformDyadicLaw.prod unifSquareLaw), 0 < massScale γ x.1 0 :=
    ZeroConeRoot.ae_prod_fst_of_ae hc
  have hD1 : ∀ᵐ y ∂uniformDyadicLaw.prod unifSquareLaw, IsCompatible y.1.2.1 ∧ IsCompatible y.1.2.2 ∧
      IsOffGrid y.1.1 y.1.2.1 y.1.2.2 0 :=
    ZeroConeRoot.ae_prod_fst_of_ae (LatticeProb.DyadicOffset.ae_isCompatible_isOffGrid_system 0)
  have hD3 : ∀ᵐ x ∂μ.prod (uniformDyadicLaw.prod unifSquareLaw), IsCompatible x.2.1.2.1 ∧
      IsCompatible x.2.1.2.2 ∧ IsOffGrid x.2.1.1 x.2.1.2.1 x.2.1.2.2 0 :=
    ZeroConeRoot.ae_prod_snd_of_ae hD1
  -- the maps
  have hF : Measurable fun f : Field => massRoot γ f 0 :=
    measurable_massRoot_comp γ measurable_id measurable_const
  have hcm : Measurable fun f : Field => massScale γ f 0 :=
    measurable_massScale_comp γ measurable_id measurable_const
  have hG : Measurable fun x : Field × DyCoord × (ℝ × ℝ) =>
      ((massRoot γ x.1 0, x.2) : Field × DyCoord × (ℝ × ℝ)) :=
    (hF.comp measurable_fst).prodMk measurable_snd
  have hT := measurePreserving_simCoord_triple (μ := μ) hcm
  have hmap : ((μ.map fun f => massRoot γ f 0).prod (uniformDyadicLaw.prod unifSquareLaw)) =
      (μ.prod (uniformDyadicLaw.prod unifSquareLaw)).map
        (fun x : Field × DyCoord × (ℝ × ℝ) => ((massRoot γ x.1 0, x.2) : Field × DyCoord × (ℝ × ℝ))) := by
    have h := Measure.map_prod_map μ (uniformDyadicLaw.prod unifSquareLaw) (f := fun f : Field => massRoot γ f 0)
      (g := id) hF measurable_id
    rw [Measure.map_id] at h
    exact h
  have hCm := measurableSet_cappedAt_zero γ m
  -- the event holds after transporting the system
  have h1 : ∀ᵐ x ∂μ.prod (uniformDyadicLaw.prod unifSquareLaw),
      cappedAt γ m (massRoot γ x.1 0) (simCoord (massScale γ x.1 0) 0 x.2.1) 0 := by
    filter_upwards [hdata3, hc3, hD3, hS3] with x hx hcx hD hS
    obtain ⟨h₁, h₂, hw⟩ := hD
    obtain ⟨S, hS⟩ := hS
    exact ⟨isOffGrid_simCoord_zero hcx h₁ h₂ hw,
      _, isCappedSquare_simCoord_zero hγ.1.ne' hx h₁ h₂ hS hcx⟩
  have hGm : MeasurableSet {x : Field × DyCoord × (ℝ × ℝ) | cappedAt γ m (massRoot γ x.1 0) x.2.1 0} :=
    hCm.preimage hG
  have h2 : ∀ᵐ y ∂(μ.prod (uniformDyadicLaw.prod unifSquareLaw)).map
      (fun x : Field × DyCoord × (ℝ × ℝ) => (x.1, simCoord (massScale γ x.1 0) 0 x.2.1, x.2.2)),
      cappedAt γ m (massRoot γ y.1 0) y.2.1 0 :=
    (ae_map_iff hT.measurable.aemeasurable hGm).2 h1
  rw [hT.map_eq] at h2
  have h3 : ∀ᵐ y ∂(μ.prod (uniformDyadicLaw.prod unifSquareLaw)).map
      (fun x : Field × DyCoord × (ℝ × ℝ) => ((massRoot γ x.1 0, x.2) : Field × DyCoord × (ℝ × ℝ))),
      cappedAt γ m y.1 y.2.1 0 :=
    (ae_map_iff hG.aemeasurable hCm).2 h2
  rw [← hmap] at h3
  exact h3

/-- **The mass radius is positive at the point of the capped-square cell of the mass rooting at `0`**, almost
surely under `ν₁` and an independent uniform dyadic system and uniform point `U` of the cell: the area of the mass
rooting is infinite and the side of the cell is positive. -/
theorem ae_massRootZero_massScale_pos_cellPoint (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) {Ω' : Type}
    [MeasurableSpace Ω'] (P' : Measure Ω') (X₀' : Ω' → Field) (b b' : ℝ≥0 → Ω' → ℝ)
    (hP : IsProbabilityMeasure P') (hX : LQGMetric.IsWholePlaneGFF X₀' P') (hb : IsBrownianReal b P')
    (hb' : IsBrownianReal b' P')
    (hXbb : IndepFun X₀' (fun ω => ((fun t => b t ω), (fun t => b' t ω))) P')
    (hbb' : IndepFun (fun ω t => b t ω) (fun ω t => b' t ω) P') (m : ℝ≥0∞) :
    ∀ᵐ x ∂((P'.map (zeroConeFieldOf γ X₀' b b')).map (fun f => massRoot γ f 0)).prod
        (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw),
      0 < massScale γ x.1 (cellPoint (cellAt (ConeAreaCovariance.areaMap γ x.1) x.2.1 m 0) x.2.2) := by
  have hpt : Measurable fun x : Field × DyCoord × (ℝ × ℝ) =>
      massScale γ x.1 (cellPoint (cellAt (areaMap γ x.1) x.2.1 m 0) x.2.2) :=
    measurable_massScale_cellPoint γ m measurable_fst ((measurable_areaMap γ).comp measurable_fst)
      measurable_snd.fst measurable_const measurable_snd.snd
  have hmeas := measurableSet_lt (measurable_const (a := (0 : ℝ))) hpt
  refine (Measure.ae_prod_iff_ae_ae hmeas).2 ?_
  filter_upwards [ae_massRootZero_areaData γ hγ P' X₀' b b' hP hX hb hb' hXbb hbb'] with g hg
  refine (Measure.ae_prod_iff_ae_ae (measurable_prodMk_left hmeas)).2 (Eventually.of_forall fun D => ?_)
  exact ae_unifSquareLaw_massScale_pos_cellPoint hg.1 (by rw [hg.2]; exact ENNReal.one_lt_top)
    (areaMap γ g) D m 0

/-- **Almost sure properties of the mass rooting at `0` with an independent uniform dyadic system and uniform
point of the square**: almost surely the system is compatible and off the grid at `0`, the capped square of mass `m`
at `0` exists, and the mass radius is positive at the point of its cell with coordinates `U`. -/
theorem ae_massRootZero_cap (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) {Ω' : Type} [MeasurableSpace Ω']
    (P' : Measure Ω') (X₀' : Ω' → Field) (b b' : ℝ≥0 → Ω' → ℝ) (hP : IsProbabilityMeasure P')
    (hX : LQGMetric.IsWholePlaneGFF X₀' P') (hb : IsBrownianReal b P') (hb' : IsBrownianReal b' P')
    (hXbb : IndepFun X₀' (fun ω => ((fun t => b t ω), (fun t => b' t ω))) P')
    (hbb' : IndepFun (fun ω t => b t ω) (fun ω t => b' t ω) P') {m : ℝ≥0∞} (hm0 : m ≠ 0) (hmT : m ≠ ∞) :
    ∀ᵐ x ∂((P'.map (zeroConeFieldOf γ X₀' b b')).map (fun f => massRoot γ f 0)).prod
        (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw),
      IsCompatible x.2.1.2.1 ∧ IsCompatible x.2.1.2.2 ∧ IsOffGrid x.2.1.1 x.2.1.2.1 x.2.1.2.2 0 ∧
      (∃ S, IsCappedSquare (dyadicSquares x.2.1.1 x.2.1.2.1 x.2.1.2.2)
        ⇑(ConeAreaCovariance.areaMap γ x.1) m 0 S) ∧
      0 < massScale γ x.1 (cellPoint (cellAt (ConeAreaCovariance.areaMap γ x.1) x.2.1 m 0) x.2.2) := by
  have hD1 : ∀ᵐ y ∂uniformDyadicLaw.prod unifSquareLaw, IsCompatible y.1.2.1 ∧ IsCompatible y.1.2.2 ∧
      IsOffGrid y.1.1 y.1.2.1 y.1.2.2 0 :=
    ZeroConeRoot.ae_prod_fst_of_ae (LatticeProb.DyadicOffset.ae_isCompatible_isOffGrid_system 0)
  have hD3 : ∀ᵐ x ∂((P'.map (zeroConeFieldOf γ X₀' b b')).map (fun f => massRoot γ f 0)).prod
      (uniformDyadicLaw.prod unifSquareLaw), IsCompatible x.2.1.2.1 ∧ IsCompatible x.2.1.2.2 ∧
        IsOffGrid x.2.1.1 x.2.1.2.1 x.2.1.2.2 0 :=
    ZeroConeRoot.ae_prod_snd_of_ae hD1
  filter_upwards [hD3, ae_massRootZero_cappedAt γ hγ P' X₀' b b' hP hX hb hb' hXbb hbb' hm0 hmT,
    ae_massRootZero_massScale_pos_cellPoint γ hγ P' X₀' b b' hP hX hb hb' hXbb hbb' m] with x hD hcap hpos
  exact ⟨hD.1, hD.2.1, hD.2.2, hcap.2, hpos⟩

end MatedCRT.ZeroConeLaw
