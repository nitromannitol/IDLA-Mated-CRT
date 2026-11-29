import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawDefs
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawArea
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawHelpers
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4Existence
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4Holds

/-!
# The law clause of Lemma A.4 from the rooting law for the mass normalization

Reduction of the law clause of Gwynne–Miller–Sheffield (arXiv:1705.11161v5, Lemma A.4, p. 38) to the rooting law for
the mass normalization. The route departs from the printed proof of Lemma A.4: it uses one global field and a local
total variation estimate, which is not part of this file.

## Main definitions

* `ZeroConeLaw.MassRootRootingLaw`: rooting the `0`-quantum cone at the uniform point of its capped square `Ŝ_m` and
  normalizing the mass at the root gives the law of the mass normalization at the origin.
* `ZeroConeLaw.normConst`: the constant `C = c · e`, `c` the mass radius at `z` and `e` the circle-average embedding
  scale of the mass rooting, for which `h(C · + z) + Q log C` is the rooting of the mass rooting at `0`.

## Main statements

* `ZeroConeLaw.reroot_massRoot_eq`: for a scale regular field whose radial path at `0` is good and whose mass radius
  at `0` is positive, the mass rooting at `0` followed by the circle-average rooting at `0` is the identity.
* `ZeroConeLaw.map_reroot_massRoot_zeroCone`: the law of the `0`-quantum cone is invariant under this composite
  (the circle-average embedding of the `0`-quantum cone has embedding scale `1` at the origin, Duplantier–Miller–Sheffield,
  arXiv:1409.7055, Proposition 4.13 (i), `b₀ = 1`).
* `ZeroConeLaw.zeroConeUniformRootLemmaA4Law_of_massRootRootingLaw`: the law clause of Lemma A.4 follows from the
  rooting law for the mass normalization.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace MatedCRT.ZeroConeLaw

open MatedCRTHarmonic MatedCRTHarmonic.MatedCRT
open ZeroConeRoot (DyCoord uniformDyadicLaw unifSquareLaw)
open LatticeProb.DyadicOffset (unifIco)

/-! ### The statement -/

/-- **The rooting law for the mass normalization**: rooting the zero-cone field at the uniform point of its capped
square `Ŝ_m` and normalizing the mass at the root gives the law of the mass normalization at the origin. -/
def MassRootRootingLaw (γ : ℝ) : Prop :=
  ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') (X₀' : Ω' → Field) (b b' : ℝ≥0 → Ω' → ℝ),
    IsProbabilityMeasure P' → LQGMetric.IsWholePlaneGFF X₀' P' → IsBrownianReal b P' → IsBrownianReal b' P' →
    IndepFun X₀' (fun ω => ((fun t => b t ω), (fun t => b' t ω))) P' →
    IndepFun (fun ω t => b t ω) (fun ω t => b' t ω) P' →
    ∀ m : ℝ≥0∞, m ≠ 0 → m ≠ ∞ →
      ((P'.map (zeroConeFieldOf γ X₀' b b')).prod (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)).map
          (fun x => massRoot γ x.1
            (ZeroConeRoot.rootSample (ConeAreaCovariance.areaMap γ x.1) x.2.1 m x.2.2)) =
        (P'.map (zeroConeFieldOf γ X₀' b b')).map fun f => massRoot γ f 0

/-! ### Squares, the uniform square and affine parametrizations -/

theorem affinePt_re (a c ℓ : ℝ) (u : ℝ × ℝ) :
    (((a + ℓ * u.1 : ℝ) : ℂ) + ((c + ℓ * u.2 : ℝ) : ℂ) * Complex.I).re = a + ℓ * u.1 := by
  simp

theorem affinePt_im (a c ℓ : ℝ) (u : ℝ × ℝ) :
    (((a + ℓ * u.1 : ℝ) : ℂ) + ((c + ℓ * u.2 : ℝ) : ℂ) * Complex.I).im = c + ℓ * u.2 := by
  simp

/-- The affine parametrization `u ↦ (a + ℓ u₁) + i (c + ℓ u₂)` of a square is injective. -/
theorem injective_affinePt {a c ℓ : ℝ} (hℓ : 0 < ℓ) :
    Function.Injective fun u : ℝ × ℝ => ((a + ℓ * u.1 : ℝ) : ℂ) + ((c + ℓ * u.2 : ℝ) : ℂ) * Complex.I := by
  intro u v huv
  have h1 := congrArg Complex.re huv
  have h2 := congrArg Complex.im huv
  simp only [affinePt_re, affinePt_im] at h1 h2
  exact Prod.ext (mul_left_cancel₀ hℓ.ne' (add_left_cancel h1)) (mul_left_cancel₀ hℓ.ne' (add_left_cancel h2))

theorem unifIco_singleton (x : ℝ) : unifIco 1 {x} = 0 := by
  have h0 : volume ({x} ∩ Ico (0 : ℝ) 1) = 0 :=
    measure_mono_null Set.inter_subset_left Real.volume_singleton
  rw [unifIco, Measure.smul_apply, Measure.restrict_apply (measurableSet_singleton x), h0, smul_zero]

/-- A countable set has measure zero for the uniform law on the unit square. -/
theorem unifSquareLaw_eq_zero_of_countable {T : Set (ℝ × ℝ)} (hT : T.Countable) : unifSquareLaw T = 0 := by
  have hs : ∀ t : ℝ × ℝ, unifSquareLaw {t} = 0 := fun t => by
    have e : ({t} : Set (ℝ × ℝ)) = {t.1} ×ˢ {t.2} := by
      ext p
      simp only [mem_singleton_iff, mem_prod, Prod.ext_iff]
    rw [e]
    show ((unifIco 1).prod (unifIco 1)) ({t.1} ×ˢ {t.2}) = 0
    rw [Measure.prod_prod, unifIco_singleton, zero_mul]
  have : NullSingletonClass unifSquareLaw := ⟨hs⟩
  exact hT.measure_zero _

/-! ### Positivity of the mass radius at a point of a square -/

/-- For a field of the good set whose area measure has total mass more than `1`, the mass radius is positive off a
countable set (the atoms of the area measure). -/
theorem countable_setOf_not_massScale_pos {γ : ℝ} {h : Field} (hh : h ∈ ConeAreaCovariance.goodSet γ)
    (h1 : (1 : ℝ≥0∞) < ConeAreaCovariance.areaMap γ h Set.univ) :
    {z : ℂ | ¬ 0 < massScale γ h z}.Countable := by
  have hloc := areaMap_lt_top_of_mem_goodSet hh
  refine (countable_setOf_measure_singleton_pos hloc).mono fun z hz => ?_
  have hz' : ¬ 0 < massScale γ h z := hz
  show 0 < ConeAreaCovariance.areaMap γ h {z}
  by_contra hz0
  exact hz' (massRadius_pos_of_one_lt hloc (nonpos_iff_eq_zero.1 (not_lt.1 hz0)) h1)

/-- **The mass radius is almost surely positive at a uniform point of a square** (at an injective affine image of
the uniform law on the unit square). -/
theorem ae_massScale_pos_affine {γ : ℝ} {h : Field} (hh : h ∈ ConeAreaCovariance.goodSet γ)
    (h1 : (1 : ℝ≥0∞) < ConeAreaCovariance.areaMap γ h Set.univ) {Zq : ℝ × ℝ → ℂ} {a c ℓ : ℝ}
    (hℓ : 0 < ℓ)
    (hZ : ∀ u, Zq u = ((a + ℓ * u.1 : ℝ) : ℂ) + ((c + ℓ * u.2 : ℝ) : ℂ) * Complex.I) :
    ∀ᵐ u ∂unifSquareLaw, 0 < massScale γ h (Zq u) := by
  have hinj : Function.Injective Zq := by
    have e : Zq = fun u : ℝ × ℝ => ((a + ℓ * u.1 : ℝ) : ℂ) + ((c + ℓ * u.2 : ℝ) : ℂ) * Complex.I :=
      funext hZ
    rw [e]
    exact injective_affinePt hℓ
  refine ae_iff.2 ?_
  exact unifSquareLaw_eq_zero_of_countable ((countable_setOf_not_massScale_pos hh h1).preimage hinj)

/-! ### Forgetting independent factors of a product -/

/-- Forgetting the last factor of a product with a probability measure. -/
theorem map_forget_last₁ {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ρ : Measure β) (σ : Measure γ) [SFinite μ] [SFinite ρ] [SFinite σ]
    [IsProbabilityMeasure σ] :
    (μ.prod (ρ.prod σ)).map (fun x => (x.1, x.2.1)) = μ.prod ρ := by
  have h1 : (ρ.prod σ).map Prod.fst = ρ := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  have h2 := Measure.map_prod_map μ (ρ.prod σ) (f := id) (g := Prod.fst) measurable_id measurable_fst
  rw [Measure.map_id, h1] at h2
  exact h2.symm

/-- Forgetting the last factor of a nested product with a probability measure. -/
theorem map_forget_last₂ {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace δ] (μ : Measure α) (ρ : Measure β) (σ : Measure γ) (ι : Measure δ) [SFinite μ]
    [SFinite ρ] [SFinite σ] [SFinite ι] [IsProbabilityMeasure ι] :
    (μ.prod (ρ.prod (σ.prod ι))).map (fun x => (x.1, x.2.1, x.2.2.1)) = μ.prod (ρ.prod σ) := by
  have h2 : (ρ.prod (σ.prod ι)).map (Prod.map id Prod.fst) = ρ.prod σ := by
    have h1 : (σ.prod ι).map Prod.fst = σ := by rw [Measure.map_fst_prod, measure_univ, one_smul]
    have h := Measure.map_prod_map ρ (σ.prod ι) (f := id) (g := Prod.fst) measurable_id measurable_fst
    rw [Measure.map_id, h1] at h
    exact h.symm
  have h3 := Measure.map_prod_map μ (ρ.prod (σ.prod ι)) (f := id) (g := Prod.map id Prod.fst) measurable_id
    (measurable_id.prodMap measurable_fst)
  rw [Measure.map_id, h2] at h3
  exact h3.symm

/-! ### Measurable compositions -/

theorem measurable_massScale_comp (γ : ℝ) {β : Type*} [MeasurableSpace β] {f : β → Field} {z : β → ℂ}
    (hf : Measurable f) (hz : Measurable z) : Measurable fun x => massScale γ (f x) (z x) := by
  have h := (measurable_massScale γ).comp (hf.prodMk hz)
  simp only [Function.comp_def] at h
  exact h

theorem measurable_massRoot_comp (γ : ℝ) {β : Type*} [MeasurableSpace β] {f : β → Field} {z : β → ℂ}
    (hf : Measurable f) (hz : Measurable z) : Measurable fun x => massRoot γ (f x) (z x) := by
  have h := (measurable_massRoot γ).comp (hf.prodMk hz)
  simp only [Function.comp_def] at h
  exact h

theorem measurable_reroot_comp (γ : ℝ) {β : Type*} [MeasurableSpace β] {f : β → Field} {z : β → ℂ}
    (hf : Measurable f) (hz : Measurable z) : Measurable fun x => reroot γ (f x) (z x) := by
  have h := (measurable_reroot γ).comp (hf.prodMk hz)
  simp only [Function.comp_def] at h
  exact h

/-! ### The normalizing constant of the mass rooting -/

open Classical in
/-- **The normalizing constant**: `C = c · e`, where `c` is the mass radius of `h` at `z` and `e` the
circle-average embedding scale at `0` of the mass rooting of `h` at `z` (`1` when `c` is not positive). -/
def normConst (γ : ℝ) (h : Field) (z : ℂ) : ℝ :=
  if 0 < massScale γ h z then massScale γ h z * embScale γ (massRoot γ h z) 0 else 1

theorem normConst_pos (γ : ℝ) (h : Field) (z : ℂ) : 0 < normConst γ h z := by
  unfold normConst
  split_ifs with hc
  · exact mul_pos hc (embScale_pos γ _ 0)
  · exact one_pos

theorem measurable_normConst (γ : ℝ) : Measurable fun p : Field × ℂ => normConst γ p.1 p.2 := by
  unfold normConst
  have hE : Measurable fun p : Field × ℂ => embScale γ (massRoot γ p.1 p.2) 0 := by
    have h := (measurable_embScale γ).comp (f := fun p : Field × ℂ => ((massRoot γ p.1 p.2, (0 : ℂ)) : Field × ℂ))
      ((measurable_massRoot γ).prodMk measurable_const)
    simp only [Function.comp_def] at h
    exact h
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_massScale γ))
    ((measurable_massScale γ).mul hE) measurable_const

/-- **The coordinate change by the normalizing constant is the rooting of the mass rooting**: where the mass radius
at `z` is positive, `h(C · + z) + Q log C` is `h(c · + z) + Q log c` rerooted at `0` in the circle-average
embedding. -/
theorem lqgSimilarityField_normConst (γ : ℝ) {h : Field} {z : ℂ} (hc : 0 < massScale γ h z) :
    lqgSimilarityField γ (normConst γ h z) z h = reroot γ (massRoot γ h z) 0 := by
  have hC : normConst γ h z = massScale γ h z * embScale γ (massRoot γ h z) 0 := by
    unfold normConst
    simp only [hc, ↓reduceIte]
  rw [hC, massRoot_of_pos hc, reroot, lqgSimilarityField_comp_center γ hc (embScale_pos γ _ 0) z 0 h]
  simp only [mul_zero, zero_add]

/-! ### The mass rooting at the origin followed by the rooting at `0` -/

theorem scaleRegular_of_mem_goodSet {γ : ℝ} {h : Field} (hh : h ∈ ConeAreaCovariance.goodSet γ) :
    ConeAreaCovariance.ScaleRegular h := by
  obtain ⟨hsr, -⟩ := hh
  exact hsr

theorem lqgSimilarityField_one_zero (γ : ℝ) (h : Field) : lqgSimilarityField γ 1 0 h = h := by
  unfold lqgSimilarityField
  rw [affineComp_one_zero, Real.log_one, mul_zero]
  exact LQGMetric.GFFLaw.addConst_zero' h

/-- Rooting at `0` undoes a dilation by `c` for a scale regular field whose radial path at `0` is good. -/
theorem reroot_lqgSimilarityField_zero (γ : ℝ) {f : Field} (hf : ConeAreaCovariance.ScaleRegular f)
    (hg : ConeScaling.IsGoodRadial (MatedCRTHarmonic.MatedCRT.lqgQ γ) (circPath f 0)) {c : ℝ} (hc : 0 < c) :
    reroot γ (lqgSimilarityField γ c 0 f) 0 = f := by
  have hsr : ConeAreaCovariance.ScaleRegular (lqgSimilarityField γ c 0 f) :=
    ConeAreaCovariance.scaleRegular_simField hf hc 0 _
  have key : ∀ s : ℝ, circPath (lqgSimilarityField γ c 0 f) 0 (-s) + MatedCRTHarmonic.MatedCRT.lqgQ γ * s =
      circPath f 0 (-(s + Real.log c)) + MatedCRTHarmonic.MatedCRT.lqgQ γ * (s + Real.log c) := by
    intro s
    rw [circPath_apply hsr, circPath_apply hf, neg_neg, neg_neg,
      circleAvg_lqgSimilarityField γ hf hc 0 (Real.exp_pos s) 0]
    have e : c * Real.exp s = Real.exp (s + Real.log c) := by
      rw [Real.exp_add, Real.exp_log hc, mul_comm]
    rw [e]
    simp only [mul_zero, add_zero]
    ring
  have h0 := ConeScaling.isGreatest_zeroLevel hg
  have hgreat : IsGreatest {s : ℝ | circPath (lqgSimilarityField γ c 0 f) 0 (-s) +
      MatedCRTHarmonic.MatedCRT.lqgQ γ * s = 0} (-Real.log c) := by
    refine ⟨?_, fun s hs => ?_⟩
    · have hm : circPath (lqgSimilarityField γ c 0 f) 0 (-(-Real.log c)) +
          MatedCRTHarmonic.MatedCRT.lqgQ γ * (-Real.log c) = 0 := by
        rw [key, neg_add_cancel]
        simpa using h0.1
      exact hm
    · have hs0 : circPath (lqgSimilarityField γ c 0 f) 0 (-s) + MatedCRTHarmonic.MatedCRT.lqgQ γ * s = 0 := hs
      rw [key] at hs0
      have := h0.2 hs0
      linarith
  have hlast : ConeScaling.lastLevel (MatedCRTHarmonic.MatedCRT.lqgQ γ) 0
      (circPath (lqgSimilarityField γ c 0 f) 0) = -Real.log c := hgreat.csSup_eq
  have hemb : embScale γ (lqgSimilarityField γ c 0 f) 0 = c⁻¹ := by
    unfold embScale
    rw [hlast, Real.exp_neg, Real.exp_log hc]
  rw [reroot, hemb, lqgSimilarityField_comp_center γ hc (inv_pos.2 hc) 0 0 f]
  simp only [mul_inv_cancel₀ hc.ne', mul_zero, add_zero]
  exact lqgSimilarityField_one_zero γ f

/-- **The mass rooting at `0` followed by the circle-average rooting at `0` is the identity** for a scale regular
field with a good radial path at `0` and a positive mass radius at `0`. -/
theorem reroot_massRoot_eq (γ : ℝ) {f : Field} (hf : ConeAreaCovariance.ScaleRegular f)
    (hg : ConeScaling.IsGoodRadial (MatedCRTHarmonic.MatedCRT.lqgQ γ) (circPath f 0))
    (hc : 0 < massScale γ f 0) : reroot γ (massRoot γ f 0) 0 = f := by
  rw [massRoot_of_pos hc]
  exact reroot_lqgSimilarityField_zero γ hf hg hc

/-! ### The `0`-quantum cone -/

/-- **Area data of the `0`-quantum cone**: almost surely the field lies in the good set, its area measure has infinite
total mass and no atom at the origin. -/
theorem ae_zeroCone_areaData (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) {Ω' : Type} [MeasurableSpace Ω']
    (P' : Measure Ω') (X₀' : Ω' → Field) (b b' : ℝ≥0 → Ω' → ℝ) (hP : IsProbabilityMeasure P')
    (hX : LQGMetric.IsWholePlaneGFF X₀' P') (hb : IsBrownianReal b P') (hb' : IsBrownianReal b' P')
    (hXbb : IndepFun X₀' (fun ω => ((fun t => b t ω), (fun t => b' t ω))) P')
    (hbb' : IndepFun (fun ω t => b t ω) (fun ω t => b' t ω) P') :
    ∀ᵐ f ∂P'.map (zeroConeFieldOf γ X₀' b b'), f ∈ ConeAreaCovariance.goodSet γ ∧
      ConeAreaCovariance.areaMap γ f Set.univ = ⊤ ∧ ConeAreaCovariance.areaMap γ f {0} = 0 := by
  have hHm : AEMeasurable (zeroConeFieldOf γ X₀' b b') P' :=
    ZeroConeRoot.aemeasurable_zeroConeFieldOf γ hX hb hb' hbb'
  have hQ : (0 : ℝ) < MatedCRTHarmonic.CellScaling.lqgQ γ := MatedCRTHarmonic.LQGCoord.lqgQ_pos hγ.1
  have hgoodω : ∀ᵐ ω ∂P', zeroConeFieldOf γ X₀' b b' ω ∈ ConeAreaCovariance.goodSet γ :=
    ConeAreaCovariance.ae_coneField_mem_goodSet hγ.1 hγ.2 hQ hX hb hb'
  have hgoodμ : ∀ᵐ f ∂P'.map (zeroConeFieldOf γ X₀' b b'), f ∈ ConeAreaCovariance.goodSet γ :=
    (ae_map_iff hHm (ConeAreaCovariance.measurableSet_goodSet γ)).2 hgoodω
  have hMv0 := hgoodμ.mono fun f hf => (ConeAreaCovariance.areaMap_spec hγ.1.ne' hf).1
  have hinfA := zeroConeInfiniteMass_holds γ hγ P' X₀' b b' hP hX hb hb' hXbb hbb'
    (ConeAreaCovariance.areaMap γ) (ConeAreaCovariance.measurable_areaMap γ) hMv0
  have hnoA := zeroConeNoAtomAtOrigin_holds γ hγ P' X₀' b b' hP hX hb hb' hXbb hbb'
    (ConeAreaCovariance.areaMap γ) (ConeAreaCovariance.measurable_areaMap γ) hMv0
  filter_upwards [hgoodμ, hinfA, hnoA] with f h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- **The radial path of the `0`-quantum cone at `0` is good**, almost surely: it starts at `0` and `s ↦ h_{e^s}(0) + Q s`
is positive for `s > 0`. -/
theorem ae_isGoodRadial_zeroCone (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) {Ω' : Type} [MeasurableSpace Ω']
    (P' : Measure Ω') (X₀' : Ω' → Field) (b b' : ℝ≥0 → Ω' → ℝ) (hP : IsProbabilityMeasure P')
    (hX : LQGMetric.IsWholePlaneGFF X₀' P') (hb : IsBrownianReal b P') (hb' : IsBrownianReal b' P')
    (hbb' : IndepFun (fun ω t => b t ω) (fun ω t => b' t ω) P') :
    ∀ᵐ ω ∂P', ConeScaling.IsGoodRadial (MatedCRTHarmonic.MatedCRT.lqgQ γ)
      (circPath (zeroConeFieldOf γ X₀' b b' ω) 0) := by
  have hQ : (0 : ℝ) < MatedCRTHarmonic.CellScaling.lqgQ γ := MatedCRTHarmonic.LQGCoord.lqgQ_pos hγ.1
  have hQ0 : (0 : ℝ) < MatedCRTHarmonic.CellScaling.lqgQ γ - 0 := by rw [sub_zero]; exact hQ
  have hgoodω : ∀ᵐ ω ∂P', zeroConeFieldOf γ X₀' b b' ω ∈ ConeAreaCovariance.goodSet γ :=
    ConeAreaCovariance.ae_coneField_mem_goodSet hγ.1 hγ.2 hQ hX hb hb'
  have hall : ∀ᵐ ω ∂P', ∀ q : ℚ, LQGMetric.circleAvg (zeroConeFieldOf γ X₀' b b' ω) (Real.exp (-(q : ℝ))) 0 =
      MatedCRTHarmonic.CellScaling.coneRadial γ 0 (fun s => b s ω) (fun s => b' s ω) (q : ℝ) :=
    ae_all_iff.2 fun q => MatedCRTHarmonic.LQGCone.ae_circleAvg_coneField_exp (γ := γ) (α := 0) hX hb hb' hbb'
      (q : ℝ)
  filter_upwards [hgoodω, hall, hb.cont, hb'.cont, hb.eval_zero_ae_eq_zero, hb'.eval_zero_ae_eq_zero,
    MatedCRTHarmonic.CellScaling.ae_goodDrift (γ := γ) (α := 0) hb' hQ0] with ω hg hq hc hc' h0 h0' hdrift
  have hcr : Continuous (MatedCRTHarmonic.CellScaling.coneRadial γ 0 (fun s => b s ω) (fun s => b' s ω)) :=
    MatedCRTHarmonic.ConeScaling.continuous_coneRadial_of hc h0 hc' h0' hdrift.bddAbove_zeroSet
  have heq : (fun t : ℝ => LQGMetric.circleAvg (zeroConeFieldOf γ X₀' b b' ω) (Real.exp (-t)) 0) =
      MatedCRTHarmonic.CellScaling.coneRadial γ 0 (fun s => b s ω) (fun s => b' s ω) :=
    DenseRange.equalizer (Rat.denseRange_cast : DenseRange ((↑) : ℚ → ℝ))
      (continuous_circleAvg_exp_neg (scaleRegular_of_mem_goodSet hg) 0) hcr (funext hq)
  have hcp : ∀ t : ℝ, circPath (zeroConeFieldOf γ X₀' b b' ω) 0 t =
      MatedCRTHarmonic.CellScaling.coneRadial γ 0 (fun s => b s ω) (fun s => b' s ω) t := fun t => by
    rw [circPath_apply (scaleRegular_of_mem_goodSet hg)]
    exact congrFun heq t
  refine ⟨?_, fun s hs => ?_⟩
  · rw [hcp]
    simp [MatedCRTHarmonic.CellScaling.coneRadial, h0]
  · rw [hcp]
    have e : MatedCRTHarmonic.CellScaling.coneRadial γ 0 (fun s => b s ω) (fun s => b' s ω) (-s) +
        MatedCRTHarmonic.MatedCRT.lqgQ γ * s =
        MatedCRTHarmonic.CellScaling.coneLogRadial γ 0 (fun s => b s ω) (fun s => b' s ω) s := rfl
    rw [e, MatedCRTHarmonic.CellScaling.coneLogRadial_of_pos _ _ _ _ hs]
    exact hdrift.pos_of_lastZeroR_lt (by linarith [hdrift.lastZeroR_nonneg])

/-- **The `0`-quantum cone is invariant under the mass rooting at `0` followed by the circle-average rooting at
`0`**: the circle-average embedding of the `0`-quantum cone has embedding scale `1` at the origin
(Duplantier–Miller–Sheffield, arXiv:1409.7055, Proposition 4.13 (i), `b₀ = 1`), so rooting the mass rooting at `0`
returns the field. -/
theorem map_reroot_massRoot_zeroCone (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) {Ω' : Type} [MeasurableSpace Ω']
    (P' : Measure Ω') (X₀' : Ω' → Field) (b b' : ℝ≥0 → Ω' → ℝ) (hP : IsProbabilityMeasure P')
    (hX : LQGMetric.IsWholePlaneGFF X₀' P') (hb : IsBrownianReal b P') (hb' : IsBrownianReal b' P')
    (hXbb : IndepFun X₀' (fun ω => ((fun t => b t ω), (fun t => b' t ω))) P')
    (hbb' : IndepFun (fun ω t => b t ω) (fun ω t => b' t ω) P') :
    ((P'.map (zeroConeFieldOf γ X₀' b b')).map fun f => massRoot γ f 0).map (fun g => reroot γ g 0) =
      P'.map (zeroConeFieldOf γ X₀' b b') := by
  have hHm : AEMeasurable (zeroConeFieldOf γ X₀' b b') P' :=
    ZeroConeRoot.aemeasurable_zeroConeFieldOf γ hX hb hb' hbb'
  have hdata := ae_zeroCone_areaData γ hγ P' X₀' b b' hP hX hb hb' hXbb hbb'
  have hdataω := ae_of_ae_map hHm hdata
  have hrad := ae_isGoodRadial_zeroCone γ hγ P' X₀' b b' hP hX hb hb' hbb'
  have hR : Measurable fun g : Field => reroot γ g 0 :=
    measurable_reroot_comp γ measurable_id measurable_const
  have hF : Measurable fun f : Field => massRoot γ f 0 :=
    measurable_massRoot_comp γ measurable_id measurable_const
  rw [Measure.map_map hR hF, AEMeasurable.map_map_of_aemeasurable (hR.comp hF).aemeasurable hHm]
  refine Measure.map_congr ?_
  filter_upwards [hdataω, hrad] with ω hω hg
  obtain ⟨hgood, hinf, hno⟩ := hω
  have hpos : 0 < massScale γ (zeroConeFieldOf γ X₀' b b' ω) 0 :=
    massRadius_pos_of_one_lt (areaMap_lt_top_of_mem_goodSet hgood) hno (by rw [hinf]; exact ENNReal.one_lt_top)
  exact reroot_massRoot_eq γ (scaleRegular_of_mem_goodSet hgood) hg hpos

/-! ### The law clause of Lemma A.4 -/

/-- **The law clause of Lemma A.4 of Gwynne–Miller–Sheffield from the rooting law for the mass normalization**
(arXiv:1705.11161v5, Lemma A.4, p. 38). Almost surely the area measure `M h` is the vague limit `areaMap γ h` of the
dyadic area approximations, so the sampler `Z` is the uniform root `rootSample (areaMap γ h)` of the capped square.
With the constant `C` of `normConst`, the field `h(C · + Z) + Q log C` is the rooting at `0` of the mass rooting of `h`
at `Z`, whose law is that of the rooting at `0` of the mass rooting at the origin (`MassRootRootingLaw`) and hence that
of `h` (`map_reroot_massRoot_zeroCone`). The route departs from the printed proof of Lemma A.4: it uses one global
field and a local total variation estimate. -/
theorem zeroConeUniformRootLemmaA4Law_of_massRootRootingLaw (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2)
    (h : MassRootRootingLaw γ) : ZeroConeUniformRootLemmaA4Law γ hγ := by
  intro Ω' mΩ' P' X₀' b b' hP hX hb hb' hXbb hbb' M _hM hMv m hm0 hmT Z hZm hZ
  have hHm : AEMeasurable (zeroConeFieldOf γ X₀' b b') P' :=
    ZeroConeRoot.aemeasurable_zeroConeFieldOf γ hX hb hb' hbb'
  have hprob : IsProbabilityMeasure (P'.map (zeroConeFieldOf γ X₀' b b')) :=
    (Measure.isProbabilityMeasure_map_iff hHm).2 hP
  have hdata := ae_zeroCone_areaData γ hγ P' X₀' b b' hP hX hb hb' hXbb hbb'
  have hgoodμ : ∀ᵐ f ∂P'.map (zeroConeFieldOf γ X₀' b b'), f ∈ ConeAreaCovariance.goodSet γ :=
    hdata.mono fun f hf => hf.1
  have hinfA : ∀ᵐ f ∂P'.map (zeroConeFieldOf γ X₀' b b'), ConeAreaCovariance.areaMap γ f Set.univ = ⊤ :=
    hdata.mono fun f hf => hf.2.1
  have hMv0 := hgoodμ.mono fun f hf => (ConeAreaCovariance.areaMap_spec hγ.1.ne' hf).1
  have hMA : ∀ᵐ f ∂P'.map (zeroConeFieldOf γ X₀' b b'), M f = ConeAreaCovariance.areaMap γ f := by
    filter_upwards [hMv, hMv0] with f h1 h2
    exact MatedCRTHarmonic.LQGCoord.isVagueLimitC_unique h1 h2
  -- the capped squares of the area map
  have hA2 := ae_exists_isCappedSquare_zeroCone γ hγ P' X₀' b b' hP hX hb hb' hXbb hbb'
    (ConeAreaCovariance.areaMap γ) (ConeAreaCovariance.measurable_areaMap γ) hMv0
  have hlocA : ∀ᵐ f ∂P'.map (zeroConeFieldOf γ X₀' b b'),
      ∀ K : Set ℂ, IsCompact K → ConeAreaCovariance.areaMap γ f K < ⊤ := hMv0.mono fun _ hh => hh.1
  have hgoodPair := ZeroConeRoot.ae_goodPair (M := ConeAreaCovariance.areaMap γ) hlocA hA2
  have haff := ZeroConeRoot.ae_rootSample_affine hgoodPair hm0 hmT
  have hMp : ∀ᵐ p ∂(P'.map (zeroConeFieldOf γ X₀' b b')).prod uniformDyadicLaw,
      M p.1 = ConeAreaCovariance.areaMap γ p.1 := ZeroConeRoot.ae_prod_fst_of_ae hMA
  -- the sampler is the uniform root of the capped square
  have hZR : ∀ᵐ p ∂(P'.map (zeroConeFieldOf γ X₀' b b')).prod uniformDyadicLaw, ∀ u : ℝ × ℝ,
      Z (p.1, p.2, u) = ZeroConeRoot.rootSample (ConeAreaCovariance.areaMap γ p.1) p.2 m u := by
    filter_upwards [haff, hZ, hMp] with p h1 h2 h3
    obtain ⟨a, c, ℓ, hℓ, hc, hr⟩ := h1
    obtain ⟨a', c', ℓ', hℓ', hc', hz⟩ := h2
    rw [h3] at hc'
    obtain ⟨rfl, rfl, rfl⟩ := MatedCRT.cornerSquare_inj hℓ hℓ' (hc.symm.trans hc')
    intro u
    rw [hz u, hr u]
  -- the product laws and the maps forgetting factors
  have hmap2 := map_forget_last₁ (P'.map (zeroConeFieldOf γ X₀' b b')) uniformDyadicLaw unifSquareLaw
  have hmap3 := map_forget_last₂ (P'.map (zeroConeFieldOf γ X₀' b b')) uniformDyadicLaw unifSquareLaw (unifIco 1)
  have hπ2 : Measurable fun y : Field × DyCoord × (ℝ × ℝ) => ((y.1, y.2.1) : Field × DyCoord) :=
    measurable_fst.prodMk measurable_snd.fst
  have hπ3 : Measurable fun x : Field × DyCoord × (ℝ × ℝ) × ℝ =>
      ((x.1, x.2.1, x.2.2.1) : Field × DyCoord × (ℝ × ℝ)) :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst)
  have hZR3 : ∀ᵐ y ∂(P'.map (zeroConeFieldOf γ X₀' b b')).prod (uniformDyadicLaw.prod unifSquareLaw),
      ∀ u : ℝ × ℝ, Z (y.1, y.2.1, u) = ZeroConeRoot.rootSample (ConeAreaCovariance.areaMap γ y.1) y.2.1 m u := by
    have h0 : ∀ᵐ p ∂((P'.map (zeroConeFieldOf γ X₀' b b')).prod
        (uniformDyadicLaw.prod unifSquareLaw)).map (fun y => ((y.1, y.2.1) : Field × DyCoord)),
        ∀ u : ℝ × ℝ, Z (p.1, p.2, u) = ZeroConeRoot.rootSample (ConeAreaCovariance.areaMap γ p.1) p.2 m u := by
      rw [hmap2]
      exact hZR
    have h1 := ae_of_ae_map hπ2.aemeasurable h0
    exact h1
  have hZR4 : ∀ᵐ x ∂(P'.map (zeroConeFieldOf γ X₀' b b')).prod
      (uniformDyadicLaw.prod (unifSquareLaw.prod (unifIco 1))),
      Z (x.1, x.2.1, x.2.2.1) =
        ZeroConeRoot.rootSample (ConeAreaCovariance.areaMap γ x.1) x.2.1 m x.2.2.1 := by
    have h0 : ∀ᵐ y ∂((P'.map (zeroConeFieldOf γ X₀' b b')).prod
        (uniformDyadicLaw.prod (unifSquareLaw.prod (unifIco 1)))).map
          (fun x => ((x.1, x.2.1, x.2.2.1) : Field × DyCoord × (ℝ × ℝ))),
        Z (y.1, y.2.1, y.2.2) =
          ZeroConeRoot.rootSample (ConeAreaCovariance.areaMap γ y.1) y.2.1 m y.2.2 := by
      rw [hmap3]
      filter_upwards [hZR3] with y hy
      exact hy y.2.2
    have h1 := ae_of_ae_map hπ3.aemeasurable h0
    exact h1
  -- positivity of the mass radius at the sampler
  have hZm3 : Measurable fun y : Field × DyCoord × (ℝ × ℝ) => Z (y.1, y.2.1, y.2.2) := hZm
  have hmeas3 : MeasurableSet {y : Field × DyCoord × (ℝ × ℝ) | 0 < massScale γ y.1 (Z (y.1, y.2.1, y.2.2))} :=
    measurableSet_lt measurable_const (measurable_massScale_comp γ measurable_fst hZm3)
  have hpos3 : ∀ᵐ y ∂(P'.map (zeroConeFieldOf γ X₀' b b')).prod (uniformDyadicLaw.prod unifSquareLaw),
      0 < massScale γ y.1 (Z (y.1, y.2.1, y.2.2)) := by
    refine (Measure.ae_prod_iff_ae_ae hmeas3).2 ?_
    filter_upwards [hgoodμ, hinfA, Measure.ae_ae_of_ae_prod hZ] with f hf hi hq
    have hmeas' : MeasurableSet {e : DyCoord × (ℝ × ℝ) | 0 < massScale γ f (Z (f, e.1, e.2))} :=
      measurable_prodMk_left hmeas3
    refine (Measure.ae_prod_iff_ae_ae hmeas').2 ?_
    filter_upwards [hq] with q hq'
    obtain ⟨a, c, ℓ, hℓ, -, hz⟩ := hq'
    exact ae_massScale_pos_affine hf (by rw [hi]; exact ENNReal.one_lt_top) (Zq := fun u => Z (f, q, u)) hℓ hz
  have hpos4 : ∀ᵐ x ∂(P'.map (zeroConeFieldOf γ X₀' b b')).prod
      (uniformDyadicLaw.prod (unifSquareLaw.prod (unifIco 1))),
      0 < massScale γ x.1 (Z (x.1, x.2.1, x.2.2.1)) := by
    have h0 : ∀ᵐ y ∂((P'.map (zeroConeFieldOf γ X₀' b b')).prod
        (uniformDyadicLaw.prod (unifSquareLaw.prod (unifIco 1)))).map
          (fun x => ((x.1, x.2.1, x.2.2.1) : Field × DyCoord × (ℝ × ℝ))),
        0 < massScale γ y.1 (Z (y.1, y.2.1, y.2.2)) := by
      rw [hmap3]
      exact hpos3
    have h1 := ae_of_ae_map hπ3.aemeasurable h0
    exact h1
  -- the constant and the law
  have hZx : Measurable fun x : Field × DyCoord × (ℝ × ℝ) × ℝ => Z (x.1, x.2.1, x.2.2.1) := by
    have h := hZm.comp hπ3
    simp only [Function.comp_def] at h
    exact h
  refine ⟨fun x => normConst γ x.1 (Z (x.1, x.2.1, x.2.2.1)), ?_, fun x => normConst_pos γ _ _, ?_⟩
  · have h := (measurable_normConst γ).comp (measurable_fst.prodMk hZx)
    simp only [Function.comp_def] at h
    exact h
  have hF : ∀ᵐ x ∂(P'.map (zeroConeFieldOf γ X₀' b b')).prod
      (uniformDyadicLaw.prod (unifSquareLaw.prod (unifIco 1))),
      lqgSimilarityField γ (normConst γ x.1 (Z (x.1, x.2.1, x.2.2.1))) (Z (x.1, x.2.1, x.2.2.1)) x.1 =
        reroot γ (massRoot γ x.1 (Z (x.1, x.2.1, x.2.2.1))) 0 := by
    filter_upwards [hpos4] with x hx
    exact lqgSimilarityField_normConst γ hx
  have hF3 : ∀ᵐ x ∂(P'.map (zeroConeFieldOf γ X₀' b b')).prod
      (uniformDyadicLaw.prod (unifSquareLaw.prod (unifIco 1))),
      massRoot γ x.1 (Z (x.1, x.2.1, x.2.2.1)) =
        massRoot γ x.1 (ZeroConeRoot.rootSample (ConeAreaCovariance.areaMap γ x.1) x.2.1 m x.2.2.1) := by
    filter_upwards [hZR4] with x hx
    exact congrArg (fun z => massRoot γ x.1 z) hx
  have hRm : Measurable fun g : Field => reroot γ g 0 :=
    measurable_reroot_comp γ measurable_id measurable_const
  have hF3m : Measurable fun x : Field × DyCoord × (ℝ × ℝ) × ℝ => massRoot γ x.1 (Z (x.1, x.2.1, x.2.2.1)) :=
    measurable_massRoot_comp γ measurable_fst hZx
  have hRS : Measurable fun y : Field × DyCoord × (ℝ × ℝ) =>
      ZeroConeRoot.rootSample (ConeAreaCovariance.areaMap γ y.1) y.2.1 m y.2.2 :=
    ZeroConeRoot.measurable_rootSample_comp ((ConeAreaCovariance.measurable_areaMap γ).comp measurable_fst)
      measurable_snd.fst measurable_snd.snd m
  have hGm : Measurable fun y : Field × DyCoord × (ℝ × ℝ) =>
      massRoot γ y.1 (ZeroConeRoot.rootSample (ConeAreaCovariance.areaMap γ y.1) y.2.1 m y.2.2) :=
    measurable_massRoot_comp γ measurable_fst hRS
  have hlaw := h P' X₀' b b' hP hX hb hb' hXbb hbb' m hm0 hmT
  have hrr := map_reroot_massRoot_zeroCone γ hγ P' X₀' b b' hP hX hb hb' hXbb hbb'
  have hstep : ((P'.map (zeroConeFieldOf γ X₀' b b')).prod
        (uniformDyadicLaw.prod (unifSquareLaw.prod (unifIco 1)))).map
        (fun x => massRoot γ x.1
          (ZeroConeRoot.rootSample (ConeAreaCovariance.areaMap γ x.1) x.2.1 m x.2.2.1)) =
      (P'.map (zeroConeFieldOf γ X₀' b b')).map fun f => massRoot γ f 0 :=
    calc ((P'.map (zeroConeFieldOf γ X₀' b b')).prod
          (uniformDyadicLaw.prod (unifSquareLaw.prod (unifIco 1)))).map
          (fun x => massRoot γ x.1
            (ZeroConeRoot.rootSample (ConeAreaCovariance.areaMap γ x.1) x.2.1 m x.2.2.1))
        = (((P'.map (zeroConeFieldOf γ X₀' b b')).prod
          (uniformDyadicLaw.prod (unifSquareLaw.prod (unifIco 1)))).map
          (fun x => ((x.1, x.2.1, x.2.2.1) : Field × DyCoord × (ℝ × ℝ)))).map
          (fun y => massRoot γ y.1
            (ZeroConeRoot.rootSample (ConeAreaCovariance.areaMap γ y.1) y.2.1 m y.2.2)) :=
          (Measure.map_map hGm hπ3).symm
      _ = ((P'.map (zeroConeFieldOf γ X₀' b b')).prod (uniformDyadicLaw.prod unifSquareLaw)).map
          (fun y => massRoot γ y.1
            (ZeroConeRoot.rootSample (ConeAreaCovariance.areaMap γ y.1) y.2.1 m y.2.2)) :=
          congrArg (fun μ => Measure.map (fun y : Field × DyCoord × (ℝ × ℝ) => massRoot γ y.1
            (ZeroConeRoot.rootSample (ConeAreaCovariance.areaMap γ y.1) y.2.1 m y.2.2)) μ) hmap3
      _ = (P'.map (zeroConeFieldOf γ X₀' b b')).map fun f => massRoot γ f 0 := hlaw
  calc ((P'.map (zeroConeFieldOf γ X₀' b b')).prod
        (uniformDyadicLaw.prod (unifSquareLaw.prod (unifIco 1)))).map
        (fun x => lqgSimilarityField γ (normConst γ x.1 (Z (x.1, x.2.1, x.2.2.1)))
          (Z (x.1, x.2.1, x.2.2.1)) x.1)
      = ((P'.map (zeroConeFieldOf γ X₀' b b')).prod
        (uniformDyadicLaw.prod (unifSquareLaw.prod (unifIco 1)))).map
        (fun x => reroot γ (massRoot γ x.1 (Z (x.1, x.2.1, x.2.2.1))) 0) := Measure.map_congr hF
    _ = (((P'.map (zeroConeFieldOf γ X₀' b b')).prod
        (uniformDyadicLaw.prod (unifSquareLaw.prod (unifIco 1)))).map
        (fun x => massRoot γ x.1 (Z (x.1, x.2.1, x.2.2.1)))).map (fun g => reroot γ g 0) :=
        (Measure.map_map hRm hF3m).symm
    _ = (((P'.map (zeroConeFieldOf γ X₀' b b')).prod
        (uniformDyadicLaw.prod (unifSquareLaw.prod (unifIco 1)))).map
        (fun x => massRoot γ x.1
          (ZeroConeRoot.rootSample (ConeAreaCovariance.areaMap γ x.1) x.2.1 m x.2.2.1))).map
        (fun g => reroot γ g 0) :=
        congrArg (fun μ => Measure.map (fun g => reroot γ g 0) μ) (Measure.map_congr hF3)
    _ = ((P'.map (zeroConeFieldOf γ X₀' b b')).map fun f => massRoot γ f 0).map (fun g => reroot γ g 0) :=
        congrArg (fun μ => Measure.map (fun g => reroot γ g 0) μ) hstep
    _ = P'.map (zeroConeFieldOf γ X₀' b b') := hrr

end MatedCRT.ZeroConeLaw
