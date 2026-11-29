import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawChain
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawCertSample
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawAe

/-!
# The law clause of Lemma A.4

The law clause of Gwynne–Miller–Sheffield (arXiv:1705.11161, Lemma A.4, p. 38): rooting the `0`-quantum cone at a
point sampled uniformly from Lebesgue measure on its capped square `Ŝ_m` and rescaling gives the law of the cone.

For every radius `r`, the law of the cone normalized by the mass at the origin, seen in `B_r(0)`, and the law of
the same field rooted at the uniform point of its capped square at the origin and normalized by the mass at the
root, seen in `B_r(0)`, are both limits in total variation, as `A → ∞`, of the laws of the approximating field
`X + A (1 + v)` normalized by the mass at the base point (`tendsto_tvDist_massRoot_boxPoint`), at the uniform point
of the capped square of the base point (`tvDist_map_cellPoint_le`, `tendsto_measure_not_capGood`), and transported to
the origin (`tvDist_cellPoint_simCoord_le`, `map_simCoord_eq`, `tendsto_tvDist_map_sampleObs`). Hence they agree, so
the two laws agree (`measure_eq_of_map_restrictTo_ballOpen_eq`), and removing the mass normalization at the origin
(`map_massRoot_rootSample_eq`) gives `MassRootRootingLaw γ`.

## Main statements

* `ZeroConeLaw.map_restrictTo_massRootZero_eq`: the two laws seen in `B_r(0)` agree.
* `ZeroConeLaw.massRootRootingLaw_holds`: the rooting law for the mass normalization.
* `zeroConeUniformRootLemmaA4Law_holds`: the law clause of Lemma A.4.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace MatedCRT.ZeroConeLaw

open MatedCRTHarmonic MatedCRTHarmonic.MatedCRT
open ZeroConeRoot (DyCoord uniformDyadicLaw unifSquareLaw)
open ConeAreaCovariance (goodSet areaMap)
open LatticeProb.DyadicOffset (IsCompatible unifIco)
open QuantumZipper.TV (tvDist)
open Fubini (measurable_approxField)

/-- The measure of a cylinder over the first factor of a product with a probability measure. -/
theorem prod_setOf_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [SFinite ν] [IsProbabilityMeasure ν] (p : α → Prop) : (μ.prod ν) {z | p z.1} = μ {x | p x} := by
  have e : {z : α × β | p z.1} = {x | p x} ×ˢ univ := by
    ext z
    simp
  rw [e, Measure.prod_prod, measure_univ, mul_one]

/-- **The bad event of the transport tends to `0`.** -/
theorem tendsto_measure_not_transportGood (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) {Ω' : Type} [MeasurableSpace Ω']
    (P' : Measure Ω') (X₀' : Ω' → Field) (hP : IsProbabilityMeasure P') (hX : LQGMetric.IsWholePlaneGFF X₀' P')
    {m : ℝ≥0∞} (hm0 : m ≠ 0) (hmT : m ≠ ⊤) :
    Tendsto (fun A : ℝ => (((approxLaw P' X₀').prod uniformDyadicLaw).prod unifSquareLaw)
      {z | transportGood γ m A z}ᶜ) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P' := hP
  have : IsProbabilityMeasure (wpLaw P' X₀') := isProbabilityMeasure_wpLaw
  have : IsProbabilityMeasure (approxLaw P' X₀') := by
    unfold approxLaw
    infer_instance
  set Q := (approxLaw P' X₀').prod uniformDyadicLaw with hQ
  have hcomp : ∀ A : ℝ, ∀ᵐ z ∂Q.prod unifSquareLaw, (IsCompatible z.1.2.2.1 ∧ IsCompatible z.1.2.2.2) ∧
      approxField A z.1.1 ∈ goodSet γ := by
    intro A
    have h1 : ∀ᵐ y ∂Q, IsCompatible y.2.2.1 ∧ IsCompatible y.2.2.2 :=
      ZeroConeRoot.ae_prod_snd_of_ae LatticeProb.DyadicOffset.ae_isCompatible_system
    have h2 : ∀ᵐ y ∂Q, approxField A y.1 ∈ goodSet γ :=
      ZeroConeRoot.ae_prod_fst_of_ae (ae_approxField_mem_goodSet γ hγ P' X₀' hP hX A)
    have h3 : ∀ᵐ y ∂Q, (IsCompatible y.2.2.1 ∧ IsCompatible y.2.2.2) ∧ approxField A y.1 ∈ goodSet γ := by
      filter_upwards [h1, h2] with y hy1 hy2
      exact ⟨hy1, hy2⟩
    exact ZeroConeRoot.ae_prod_fst_of_ae h3
  have hbound : ∀ A : ℝ, (Q.prod unifSquareLaw) {z | transportGood γ m A z}ᶜ ≤
      Q {y | ¬ capGood γ m A y} +
        approxLaw P' X₀' {x | ¬ 0 < massScale γ (approxField A x) (boxPoint x.2.1)} +
        (Q.prod unifSquareLaw) {z | ¬ 0 < massScale γ (approxField A z.1.1)
          (cellPoint (cellAt (areaMap γ (approxField A z.1.1)) z.1.2 m (boxPoint z.1.1.2.1)) z.2)} := by
    intro A
    have hnull := ae_iff.1 (hcomp A)
    calc (Q.prod unifSquareLaw) {z | transportGood γ m A z}ᶜ
        ≤ (Q.prod unifSquareLaw) ({z | ¬ capGood γ m A z.1} ∪
            {z | ¬ ((IsCompatible z.1.2.2.1 ∧ IsCompatible z.1.2.2.2) ∧ approxField A z.1.1 ∈ goodSet γ)} ∪
            {z | ¬ 0 < massScale γ (approxField A z.1.1) (boxPoint z.1.1.2.1)} ∪
            {z | ¬ 0 < massScale γ (approxField A z.1.1)
              (cellPoint (cellAt (areaMap γ (approxField A z.1.1)) z.1.2 m (boxPoint z.1.1.2.1)) z.2)}) := by
          refine measure_mono fun z hz => ?_
          simp only [mem_compl_iff, mem_ofPred_eq, transportGood, mem_union] at hz ⊢
          tauto
      _ ≤ (Q.prod unifSquareLaw) {z | ¬ capGood γ m A z.1} +
            (Q.prod unifSquareLaw) {z | ¬ ((IsCompatible z.1.2.2.1 ∧ IsCompatible z.1.2.2.2) ∧
              approxField A z.1.1 ∈ goodSet γ)} +
            (Q.prod unifSquareLaw) {z | ¬ 0 < massScale γ (approxField A z.1.1) (boxPoint z.1.1.2.1)} +
            (Q.prod unifSquareLaw) {z | ¬ 0 < massScale γ (approxField A z.1.1)
              (cellPoint (cellAt (areaMap γ (approxField A z.1.1)) z.1.2 m (boxPoint z.1.1.2.1)) z.2)} :=
          (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
            (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)
      _ = _ := by
          rw [hnull, add_zero, prod_setOf_fst Q unifSquareLaw (fun y => ¬ capGood γ m A y),
            prod_setOf_fst Q unifSquareLaw (fun y => ¬ 0 < massScale γ (approxField A y.1) (boxPoint y.1.2.1)),
            hQ, prod_setOf_fst (approxLaw P' X₀') uniformDyadicLaw
              (fun x => ¬ 0 < massScale γ (approxField A x) (boxPoint x.2.1))]
  have hlim := ((tendsto_measure_not_capGood γ hγ P' X₀' hP hX hm0 hmT).add
    (tendsto_measure_not_massScale_pos_boxPoint γ hγ P' X₀' hP hX)).add
      (tendsto_measure_not_massScale_pos_cellPoint γ hγ P' X₀' hP hX m)
  rw [add_zero, add_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) hbound

/-- The mass rooting of a field of the good set is in the good set. -/
theorem massRoot_mem_goodSet {γ : ℝ} (hγ : γ ≠ 0) {H : Field} (hH : H ∈ goodSet γ) (w : ℂ) :
    massRoot γ H w ∈ goodSet γ := by
  unfold massRoot lqgSimilarityAction
  split_ifs with h
  · exact lqgSimilarityField_mem_goodSet hγ hH h w
  · exact hH

/-- The base point and the uniform point of its capped square (`tvDist_map_cellPoint_le`), for the rooting
restricted to `B_r(0)`. -/
theorem tvDist_massRoot_cellPoint_le (γ : ℝ) (m : ℝ≥0∞) (A r : ℝ) {Ω' : Type} [MeasurableSpace Ω']
    (P' : Measure Ω') (X₀' : Ω' → Field) [IsProbabilityMeasure (wpLaw P' X₀')] :
    tvDist ((approxLaw P' X₀').map fun x =>
        LQGMetric.restrictTo (ballOpen r) (massRoot γ (approxField A x) (boxPoint x.2.1)))
      ((((approxLaw P' X₀').prod uniformDyadicLaw).prod unifSquareLaw).map fun z =>
        LQGMetric.restrictTo (ballOpen r) (massRoot γ (approxField A z.1.1)
          (cellPoint (cellAt (areaMap γ (approxField A z.1.1)) z.1.2 m (boxPoint z.1.1.2.1)) z.2))) ≤
      2 * ((approxLaw P' X₀').prod uniformDyadicLaw) {y | ¬ capGood γ m A y} := by
  have hΘ : Measurable fun p : Field × ℂ => LQGMetric.restrictTo (ballOpen r) (massRoot γ p.1 p.2) :=
    (LQGMetric.measurable_restrictTo _).comp (measurable_massRoot γ)
  have h := tvDist_map_cellPoint_le γ m A (wpLaw P' X₀') hΘ
  beta_reduce at h
  have e : (((wpLaw P' X₀').prod (unifSquareLaw.prod (unifIco 1))).prod uniformDyadicLaw).map (fun y =>
        LQGMetric.restrictTo (ballOpen r) (massRoot γ (approxField A y.1) (boxPoint y.1.2.1))) =
      ((wpLaw P' X₀').prod (unifSquareLaw.prod (unifIco 1))).map fun x =>
        LQGMetric.restrictTo (ballOpen r) (massRoot γ (approxField A x) (boxPoint x.2.1)) := by
    rw [show (fun y : (Field × (ℝ × ℝ) × ℝ) × DyCoord =>
        LQGMetric.restrictTo (ballOpen r) (massRoot γ (approxField A y.1) (boxPoint y.1.2.1))) =
        (fun x : Field × (ℝ × ℝ) × ℝ =>
          LQGMetric.restrictTo (ballOpen r) (massRoot γ (approxField A x) (boxPoint x.2.1))) ∘ Prod.fst from rfl,
      ← Measure.map_map (measurable_restrictTo_massRoot_approxField γ A r) measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul]
  rw [e] at h
  unfold approxLaw
  exact h

/-- Four steps of the triangle inequality for the total variation distance. -/
theorem tvDist_le_four {α : Type*} [MeasurableSpace α] {μ₁ μ₂ μ₃ μ₄ μ₅ : Measure α} [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] [IsFiniteMeasure μ₃] [IsFiniteMeasure μ₄] [IsFiniteMeasure μ₅] {a b c d : ℝ≥0∞}
    (h1 : tvDist μ₂ μ₁ ≤ a) (h2 : tvDist μ₂ μ₃ ≤ b) (h3 : tvDist μ₃ μ₄ ≤ c) (h4 : tvDist μ₄ μ₅ ≤ d) :
    tvDist μ₁ μ₅ ≤ a + b + c + d := by
  calc tvDist μ₁ μ₅ ≤ tvDist μ₁ μ₂ + (tvDist μ₂ μ₃ + (tvDist μ₃ μ₄ + tvDist μ₄ μ₅)) :=
        QuantumZipper.TV.tvDist_triangle.trans (add_le_add le_rfl (QuantumZipper.TV.tvDist_triangle.trans
          (add_le_add le_rfl QuantumZipper.TV.tvDist_triangle)))
    _ ≤ a + (b + (c + d)) := by
        rw [QuantumZipper.TV.tvDist_comm (μ := μ₁)]
        exact add_le_add h1 (add_le_add h2 (add_le_add h3 h4))
    _ = a + b + c + d := by rw [add_assoc, add_assoc]

/-- The mass rooting at the base point of the approximating field is measurable. -/
theorem measurable_massRoot_approxField (γ A : ℝ) :
    Measurable fun x : Field × (ℝ × ℝ) × ℝ => massRoot γ (approxField A x) (boxPoint x.2.1) :=
  measurable_massRoot_comp γ (measurable_approxField A) (measurable_boxPoint.comp measurable_snd.fst)

/-- **The transported rooting has the law of the rooting of the rerooted field with a fresh system**
(`map_simCoord_eq`). -/
theorem map_transport_eq (γ : ℝ) (m : ℝ≥0∞) (A r : ℝ) {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω')
    (X₀' : Ω' → Field) [IsFiniteMeasure P'] :
    (((approxLaw P' X₀').prod uniformDyadicLaw).prod unifSquareLaw).map (fun z =>
        LQGMetric.restrictTo (ballOpen r) (massRoot γ (massRoot γ (approxField A z.1.1) (boxPoint z.1.1.2.1))
          (cellPoint (cellAt (areaMap γ (massRoot γ (approxField A z.1.1) (boxPoint z.1.1.2.1)))
            (simCoord (massScale γ (approxField A z.1.1) (boxPoint z.1.1.2.1)) (boxPoint z.1.1.2.1) z.1.2) m 0)
            z.2))) =
      (((approxLaw P' X₀').map fun x => massRoot γ (approxField A x) (boxPoint x.2.1)).prod
        (uniformDyadicLaw.prod unifSquareLaw)).map (sampleObs γ r m) := by
  have hw : Measurable fun x : Field × (ℝ × ℝ) × ℝ => boxPoint x.2.1 := measurable_boxPoint.comp measurable_snd.fst
  have hF := measurable_massRoot_approxField γ A
  have hcs : Measurable fun x : Field × (ℝ × ℝ) × ℝ => massScale γ (approxField A x) (boxPoint x.2.1) := by
    have h := (measurable_massScale γ).comp ((measurable_approxField A).prodMk hw)
    simp only [Function.comp_def] at h
    exact h
  have hS : Measurable (sampleObs γ r m) := measurable_sampleObs γ r m
  have hG : Measurable fun x : (Field × (ℝ × ℝ) × ℝ) × DyCoord × (ℝ × ℝ) =>
      sampleObs γ r m (massRoot γ (approxField A x.1) (boxPoint x.1.2.1), x.2) :=
    hS.comp ((hF.comp measurable_fst).prodMk measurable_snd)
  have h1 := map_simCoord_eq (approxLaw P' X₀') hcs hw hG
  have hmp : ((approxLaw P' X₀').map fun x => massRoot γ (approxField A x) (boxPoint x.2.1)).prod
      (uniformDyadicLaw.prod unifSquareLaw) = ((approxLaw P' X₀').prod (uniformDyadicLaw.prod unifSquareLaw)).map
        (Prod.map (fun x => massRoot γ (approxField A x) (boxPoint x.2.1)) id) := by
    rw [← Measure.map_prod_map _ _ hF measurable_id, Measure.map_id]
  rw [hmp, Measure.map_map hS (hF.prodMap measurable_id)]
  exact h1

/-- The rooting at the uniform point of the capped square of the base point and the rooting of the rerooted field
at the uniform point of its capped square at the origin, with a fresh system, give laws within the probability of
the bad event. -/
theorem tvDist_transport_le {γ : ℝ} (hγ : γ ≠ 0) (m : ℝ≥0∞) (A r : ℝ) {Ω' : Type} [MeasurableSpace Ω']
    (P' : Measure Ω') (X₀' : Ω' → Field) [IsFiniteMeasure P'] :
    tvDist ((((approxLaw P' X₀').prod uniformDyadicLaw).prod unifSquareLaw).map fun z =>
        LQGMetric.restrictTo (ballOpen r) (massRoot γ (approxField A z.1.1)
          (cellPoint (cellAt (areaMap γ (approxField A z.1.1)) z.1.2 m (boxPoint z.1.1.2.1)) z.2)))
      ((((approxLaw P' X₀').map fun x => massRoot γ (approxField A x) (boxPoint x.2.1)).prod
        (uniformDyadicLaw.prod unifSquareLaw)).map (sampleObs γ r m)) ≤
      (((approxLaw P' X₀').prod uniformDyadicLaw).prod unifSquareLaw) {z | transportGood γ m A z}ᶜ := by
  have h4 := tvDist_cellPoint_simCoord_le hγ m A r (approxLaw P' X₀')
  rw [map_transport_eq γ m A r P' X₀'] at h4
  exact h4

/-- **The rooting of the rerooted field at the uniform point of its capped square converges** in total variation,
as `A → ∞` (`tendsto_tvDist_map_sampleObs` with the convergence of the rerooted fields on every ball). -/
theorem tendsto_tvDist_transport (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) {Ω' : Type} [MeasurableSpace Ω']
    (P' : Measure Ω') (X₀' : Ω' → Field) (b b' : ℝ≥0 → Ω' → ℝ) (hP : IsProbabilityMeasure P')
    (hX : LQGMetric.IsWholePlaneGFF X₀' P') (hb : IsBrownianReal b P') (hb' : IsBrownianReal b' P')
    (hXbb : IndepFun X₀' (fun ω => ((fun t => b t ω), (fun t => b' t ω))) P')
    (hbb' : IndepFun (fun ω t => b t ω) (fun ω t => b' t ω) P') {m : ℝ≥0∞} (hm0 : m ≠ 0)
    (hmT : m ≠ ⊤) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun A : ℝ => tvDist
      ((((approxLaw P' X₀').map fun x => massRoot γ (approxField A x) (boxPoint x.2.1)).prod
        (uniformDyadicLaw.prod unifSquareLaw)).map (sampleObs γ r m))
      ((((P'.map (zeroConeFieldOf γ X₀' b b')).map fun f => massRoot γ f 0).prod
        (uniformDyadicLaw.prod unifSquareLaw)).map (sampleObs γ r m))) atTop (𝓝 0) := by
  have hγ0 : γ ≠ 0 := hγ.1.ne'
  have : IsProbabilityMeasure P' := hP
  have : IsProbabilityMeasure (wpLaw P' X₀') := isProbabilityMeasure_wpLaw
  have : IsProbabilityMeasure (approxLaw P' X₀') := by
    unfold approxLaw
    infer_instance
  have hgoodA := ae_approxField_mem_goodSet γ hγ P' X₀' hP hX
  have hgood0 : ∀ᵐ f ∂P'.map (zeroConeFieldOf γ X₀' b b'), f ∈ goodSet γ :=
    (ae_zeroCone_areaData γ hγ P' X₀' b b' hP hX hb hb' hXbb hbb').mono fun f hf => hf.1
  have hgoodF : ∀ A : ℝ, ∀ᵐ g ∂(approxLaw P' X₀').map (fun x => massRoot γ (approxField A x) (boxPoint x.2.1)),
      g ∈ goodSet γ := by
    intro A
    refine (ae_map_iff (measurable_massRoot_approxField γ A).aemeasurable
      (ConeAreaCovariance.measurableSet_goodSet γ)).2 ?_
    filter_upwards [hgoodA A] with x hx
    exact massRoot_mem_goodSet hγ0 hx _
  have hTk : ∀ k : ℕ, Tendsto (fun A : ℝ => tvDist
      (((approxLaw P' X₀').map fun x => massRoot γ (approxField A x) (boxPoint x.2.1)).map
        (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3))))
      (((P'.map (zeroConeFieldOf γ X₀' b b')).map fun f => massRoot γ f 0).map
        (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3))))) atTop (𝓝 0) := by
    intro k
    refine (tendsto_tvDist_massRoot_boxPoint γ hγ P' X₀' b b' hP hX hb hb' hXbb hbb' hgoodA
      (tendsto_measure_not_massScale_pos_boxPoint γ hγ P' X₀' hP hX) hgood0
      (ae_zeroCone_massScale_pos γ hγ P' X₀' b b' hP hX hb hb' hXbb hbb')
      (r := (k : ℝ) + 3) (by positivity)).congr fun A => ?_
    rw [Measure.map_map (LQGMetric.measurable_restrictTo _) (measurable_massRoot_approxField γ A)]
    rfl
  exact tendsto_tvDist_map_sampleObs hγ0 hr (μ := fun A : ℝ =>
      (approxLaw P' X₀').map fun x => massRoot γ (approxField A x) (boxPoint x.2.1)) hgoodF
    (ae_massRootZero_mem_goodSet γ hγ P' X₀' b b' hP hX hb hb' hXbb hbb')
    (ae_massRootZero_cap γ hγ P' X₀' b b' hP hX hb hb' hXbb hbb' hm0 hmT) hTk

/-- **The two laws seen in a ball agree**: the cone normalized by the mass at the origin, and the same field rooted
at the uniform point of its capped square at the origin and normalized by the mass at the root, restricted to
`B_r(0)`. -/
theorem map_restrictTo_massRootZero_eq (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) {Ω' : Type} [MeasurableSpace Ω']
    (P' : Measure Ω') (X₀' : Ω' → Field) (b b' : ℝ≥0 → Ω' → ℝ) (hP : IsProbabilityMeasure P')
    (hX : LQGMetric.IsWholePlaneGFF X₀' P') (hb : IsBrownianReal b P') (hb' : IsBrownianReal b' P')
    (hXbb : IndepFun X₀' (fun ω => ((fun t => b t ω), (fun t => b' t ω))) P')
    (hbb' : IndepFun (fun ω t => b t ω) (fun ω t => b' t ω) P') {m : ℝ≥0∞} (hm0 : m ≠ 0)
    (hmT : m ≠ ⊤) {r : ℝ} (hr : 0 ≤ r) :
    ((P'.map (zeroConeFieldOf γ X₀' b b')).map fun f => massRoot γ f 0).map (LQGMetric.restrictTo (ballOpen r)) =
      (((P'.map (zeroConeFieldOf γ X₀' b b')).map fun f => massRoot γ f 0).prod
        (uniformDyadicLaw.prod unifSquareLaw)).map (sampleObs γ r m) := by
  have hγ0 : γ ≠ 0 := hγ.1.ne'
  have : IsProbabilityMeasure P' := hP
  have : IsProbabilityMeasure (wpLaw P' X₀') := isProbabilityMeasure_wpLaw
  have hT1 := tendsto_tvDist_massRoot_boxPoint γ hγ P' X₀' b b' hP hX hb hb' hXbb hbb'
    (ae_approxField_mem_goodSet γ hγ P' X₀' hP hX) (tendsto_measure_not_massScale_pos_boxPoint γ hγ P' X₀' hP hX)
    ((ae_zeroCone_areaData γ hγ P' X₀' b b' hP hX hb hb' hXbb hbb').mono fun f hf => hf.1)
    (ae_zeroCone_massScale_pos γ hγ P' X₀' b b' hP hX hb hb' hXbb hbb') hr
  have hsum := ((hT1.add (ENNReal.Tendsto.const_mul (a := 2)
    (tendsto_measure_not_capGood γ hγ P' X₀' hP hX hm0 hmT) (Or.inr ENNReal.ofNat_ne_top))).add
      (tendsto_measure_not_transportGood γ hγ P' X₀' hP hX hm0 hmT)).add
        (tendsto_tvDist_transport γ hγ P' X₀' b b' hP hX hb hb' hXbb hbb' hm0 hmT hr)
  simp only [mul_zero, add_zero] at hsum
  refine eq_of_tvDist_eq_zero (nonpos_iff_eq_zero.1 (ge_of_tendsto' hsum fun A => ?_))
  exact tvDist_le_four le_rfl (tvDist_massRoot_cellPoint_le γ m A r P' X₀') (tvDist_transport_le hγ0 m A r P' X₀')
    le_rfl

/-- **The rooting law for the mass normalization**: rooting the `0`-quantum cone at the uniform point of its capped
square and normalizing the mass at the root gives the law of the cone normalized by the mass at the origin. -/
theorem massRootRootingLaw_holds (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) : MassRootRootingLaw γ := by
  intro Ω' _ P' X₀' b b' hP hX hb hb' hXbb hbb' m hm0 hmT
  have : IsProbabilityMeasure P' := hP
  rw [map_massRoot_rootSample_eq γ hγ P' X₀' b b' hP hX hb hb' hXbb hbb' hm0 hmT]
  have hΞ : Measurable fun x : Field × DyCoord × (ℝ × ℝ) =>
      massRoot γ x.1 (ZeroConeRoot.rootSample (areaMap γ x.1) x.2.1 m x.2.2) := by
    have e : (fun x : Field × DyCoord × (ℝ × ℝ) =>
        massRoot γ x.1 (ZeroConeRoot.rootSample (areaMap γ x.1) x.2.1 m x.2.2)) =
        fun x => massRoot γ x.1 (cellPoint (cellAt (areaMap γ x.1) x.2.1 m 0) x.2.2) := by
      funext x
      rw [rootSample_eq_cellPoint_cellAt]
    rw [e]
    exact measurable_sampleRoot γ m
  refine (measure_eq_of_map_restrictTo_ballOpen_eq fun n => ?_).symm
  rw [Measure.map_map (LQGMetric.measurable_restrictTo _) hΞ,
    map_restrictTo_massRootZero_eq γ hγ P' X₀' b b' hP hX hb hb' hXbb hbb' hm0 hmT (Nat.cast_nonneg n)]
  congr 1

end MatedCRT.ZeroConeLaw

namespace MatedCRT

/-- **The law clause of Lemma A.4 of Gwynne–Miller–Sheffield** (arXiv:1705.11161, Lemma A.4, p. 38). -/
theorem zeroConeUniformRootLemmaA4Law_holds (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) : ZeroConeUniformRootLemmaA4Law γ hγ :=
  ZeroConeLaw.zeroConeUniformRootLemmaA4Law_of_massRootRootingLaw γ hγ (ZeroConeLaw.massRootRootingLaw_holds γ hγ)

end MatedCRT
