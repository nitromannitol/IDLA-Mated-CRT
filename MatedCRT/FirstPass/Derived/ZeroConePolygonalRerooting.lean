import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4Proof
import MatedCRT.FirstPass.Derived.ZeroConeAreaCoordinateChangeProof
import MatedCRT.FirstPass.Derived.ZeroConeTailOfLemmaA1

/-!
# Exact rerooting of the zero-cone curve at uniform points of capped squares

For the mating-of-trees coupling `D`, write `h` for the zero-cone field, `e` for the Lebesgue-parametrized curve
`ηL`, `η₀ = qc(h, e)` for the curve parametrized by quantum area and `θ` for the uniform phase. This file proves
a rerooting identity for the curve and the phase at the uniform root `Z` of the capped square `Ŝ_m` of an
independent uniform dyadic system (Gwynne–Miller–Sheffield, arXiv:1705.11161v5, (A.2) and Lemma A.4, p. 38): the
curve `η₀` recentred at its first visit to `Z` and the phase `(θ − τ_Z) mod 1` have the law of `(η₀, θ)`, for test
functions invariant under dilations of the curve. Lemma A.4 is used there for the translation invariance modulo
scaling in the proof of Proposition 3.1 (p. 22); this pair form with the first visit time is not in the printed
proof. With `T(w) = Z + C w` for the scale `C` of Lemma A.4:

1. the field and curve rerooted by `T` have the joint law of `(h, e)`: Lemma A.4 for the field and the scale and
   translation invariance of the law of whole-plane space-filling SLE (`SpaceFillingSLESimilarityLaw`) at the fixed
   similarity, with the independence of `h` and `e` (`map_prod_skew_eq`);
2. the new quantum-time curve is `C⁻¹ (η₀(· + τ_Z) − Z)` with `τ_Z` the first visit time of `Z`
   (`exists_quantumCurve_firstHit`), and the phase `(θ − τ_Z) mod 1` is again uniform given everything
   (`lintegral_zeroConePhase_toIcoMod`).

Main declarations:

* `recenterAt z q`: the curve `t ↦ q(τ_z + t) − z`, `τ_z = firstHit q z`.
* `exists_quantumCurve_firstHit`: the covariance of the quantum-time curve under the LQG coordinate change, with
  the new root at the first visit time.
* `ZeroConePairSquareIdentity`, `zeroConePairSquareIdentity`: the pair form of the rerooting identity.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace MatedCRT.ZeroConePolygonal

open ReflectedGMS.GMS MatedCRTHarmonic MatedCRTHarmonic.MatedCRT MatedCRTHarmonic.GMS4b
open LatticeProb.DyadicOffset (unifIco)

/-! ## The uniform phase -/

/-- **The uniform phase is invariant under `θ ↦ (θ + c) mod 1`**, in integral form. -/
theorem lintegral_zeroConePhase_toIcoMod {g : ℝ → ℝ≥0∞} (hg : Measurable g) (c : ℝ) :
    ∫⁻ θ, g (toIcoMod (zero_lt_one' ℝ) 0 (θ + c)) ∂zeroConePhase = ∫⁻ θ, g θ ∂zeroConePhase := by
  have hφ : Measurable fun θ : ℝ => toIcoMod (zero_lt_one' ℝ) 0 (θ + c) :=
    (LatticeProb.DyadicOffset.measurable_toIcoMod (zero_lt_one' ℝ)).comp (measurable_id.add_const c)
  have hmap : zeroConePhase.map (fun θ : ℝ => toIcoMod (zero_lt_one' ℝ) 0 (θ + c)) = zeroConePhase := by
    ext S hS
    rw [Measure.map_apply hφ hS]
    exact zeroConePhase_toIcoMod_preimage c hS
  calc ∫⁻ θ, g (toIcoMod (zero_lt_one' ℝ) 0 (θ + c)) ∂zeroConePhase
      = ∫⁻ θ, g θ ∂(zeroConePhase.map fun θ : ℝ => toIcoMod (zero_lt_one' ℝ) 0 (θ + c)) :=
        (lintegral_map hg hφ).symm
    _ = ∫⁻ θ, g θ ∂zeroConePhase := by rw [hmap]

/-! ## Products of measures -/

/-- **A skew product with measure-preserving sections**: if for every `x` the map `y ↦ g (x, y)` preserves `ν`,
then `(x, y) ↦ (f x, g (x, y))` carries `μ ⊗ ν` to `f_* μ ⊗ ν`. -/
theorem map_prod_skew_eq {α β δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace δ]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : α → δ} (hf : Measurable f)
    {g : α × β → β} (hg : Measurable g) (hsec : ∀ x, ν.map (fun y => g (x, y)) = ν) :
    (μ.prod ν).map (fun p => (f p.1, g p)) = (μ.map f).prod ν := by
  have hm : Measurable fun p : α × β => (f p.1, g p) := (hf.comp measurable_fst).prodMk hg
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [Measure.map_apply hm (hs.prod ht), Measure.prod_apply (hm (hs.prod ht)), Measure.map_apply hf hs]
  have key : ∀ x, ν (Prod.mk x ⁻¹' ((fun p : α × β => (f p.1, g p)) ⁻¹' (s ×ˢ t))) =
      (f ⁻¹' s).indicator (fun _ => ν t) x := by
    intro x
    by_cases hx : f x ∈ s
    · rw [indicator_of_mem (show x ∈ f ⁻¹' s from hx)]
      have hset : Prod.mk x ⁻¹' ((fun p : α × β => (f p.1, g p)) ⁻¹' (s ×ˢ t)) =
          (fun y => g (x, y)) ⁻¹' t := by
        ext y
        simp [hx]
      have hgx : Measurable fun y => g (x, y) := hg.comp measurable_prodMk_left
      rw [hset, ← Measure.map_apply hgx ht, hsec x]
    · rw [indicator_of_notMem (show x ∉ f ⁻¹' s from hx)]
      have hset : Prod.mk x ⁻¹' ((fun p : α × β => (f p.1, g p)) ⁻¹' (s ×ˢ t)) = ∅ := by
        ext y
        simp [hx]
      rw [hset, measure_empty]
  simp_rw [key]
  rw [lintegral_indicator_const (hf hs), mul_comm]

/-- Reordering an iterated integral: `∫ (∫ f((a, x), b) dx) d(a, b) = ∫ f d((μa ⊗ μc) ⊗ μb)`. -/
theorem lintegral_prod_reorder {α β δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace δ]
    {μa : Measure α} {μb : Measure β} {μc : Measure δ} [SFinite μa] [SFinite μb] [SFinite μc]
    {f : (α × δ) × β → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, ∫⁻ x, f ((p.1, x), p.2) ∂μc ∂(μa.prod μb) = ∫⁻ y, f y ∂((μa.prod μc).prod μb) := by
  have h2 : Measurable fun p : (α × β) × δ => f ((p.1.1, p.2), p.1.2) :=
    hf.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)
  have h1 : Measurable fun p : α × β => ∫⁻ x, f ((p.1, x), p.2) ∂μc := h2.lintegral_prod_right'
  have h5 : Measurable fun ax : α × δ => ∫⁻ b, f (ax, b) ∂μb := hf.lintegral_prod_right'
  rw [lintegral_prod _ h1.aemeasurable, lintegral_prod _ hf.aemeasurable, lintegral_prod _ h5.aemeasurable]
  refine lintegral_congr fun a => ?_
  have h4 : Measurable (Function.uncurry fun (b : β) (x : δ) => f ((a, x), b)) :=
    hf.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
  exact lintegral_lintegral_swap h4.aemeasurable

/-! ## The first visit and the quantum-time curve -/

/-- The curve `t ↦ C⁻¹ (q(t) − z)` is jointly measurable in `(C, z)` and the curve. -/
theorem measurable_curveSimilarityPullback_joint :
    Measurable fun p : (ℝ × ℂ) × C(ℝ, ℂ) => curveSimilarityPullback p.1.1 p.1.2 p.2 := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  show Measurable fun p : (ℝ × ℂ) × C(ℝ, ℂ) => ((p.1.1⁻¹ : ℝ) : ℂ) * (p.2 t - p.1.2)
  have hev : Measurable fun p : (ℝ × ℂ) × C(ℝ, ℂ) => p.2 t :=
    (continuous_eval_const t).measurable.comp measurable_snd
  exact (Complex.measurable_ofReal.comp (measurable_fst.fst.inv)).mul (hev.sub measurable_fst.snd)

/-- **The curve recentred at its first visit to `z`**: `t ↦ q(τ_z + t) − z`, `τ_z = firstHit q z`. -/
def recenterAt (z : ℂ) (q : C(ℝ, ℂ)) : C(ℝ, ℂ) :=
  curveSimilarityPullback 1 z (curveTimeTranslate (firstHit q z) q)

theorem measurable_firstHit : Measurable fun p : C(ℝ, ℂ) × ℂ => firstHit p.1 p.2 :=
  GMS4b.measurable_hitTime

theorem measurable_recenterAt : Measurable fun p : ℂ × C(ℝ, ℂ) => recenterAt p.1 p.2 :=
  measurable_curveSimilarityPullback_joint.comp ((measurable_const.prodMk measurable_fst).prodMk
    (measurable_curveTimeTranslate.comp (measurable_snd.prodMk (measurable_firstHit.comp
      (measurable_snd.prodMk measurable_fst)))))

/-- The dilation of a recentred curve is the pullback by the similarity `w ↦ z + C w`. -/
theorem smul_curveSimilarityPullback_one (C : ℝ) (z : ℂ) (x : C(ℝ, ℂ)) :
    C⁻¹ • curveSimilarityPullback 1 z x = curveSimilarityPullback C z x := by
  ext t
  rw [ContinuousMap.smul_apply, Complex.real_smul, curveSimilarityPullback_apply,
    curveSimilarityPullback_apply, inv_one, Complex.ofReal_one, one_mul]

/-- **The first visit time is carried by an increasing homeomorphism of the time axis fixing `0`.** -/
theorem firstHit_comp_orderIso (e : C(ℝ, ℂ)) (v : ℝ ≃o ℝ) (hv : v 0 = 0) (z : ℂ) {q : C(ℝ, ℂ)}
    (hq : ∀ t, q t = e (v t)) : firstHit q z = v.symm (firstHit e z) := by
  have hv' : v.symm 0 = 0 := v.injective (by rw [OrderIso.apply_symm_apply, hv])
  have hset : {t : ℝ | q t = z} = v.symm '' {s : ℝ | e s = z} := by
    ext t
    simp only [mem_ofPred_eq, mem_image, hq]
    constructor
    · intro h
      exact ⟨v t, h, v.symm_apply_apply t⟩
    · rintro ⟨s, hs, rfl⟩
      rwa [OrderIso.apply_symm_apply]
  show sInf {t : ℝ | q t = z} = v.symm (sInf {s : ℝ | e s = z})
  rw [hset]
  rcases eq_empty_or_nonempty {s : ℝ | e s = z} with hS | hS
  · rw [hS, image_empty, Real.sInf_empty, hv']
  by_cases hb : BddBelow {s : ℝ | e s = z}
  · exact ((OrderIso.isGLB_image' v.symm).2 (isGLB_csInf hS hb)).csInf_eq (hS.image _)
  · have hb' : ¬ BddBelow (v.symm '' {s : ℝ | e s = z}) := by
      rintro ⟨c, hc⟩
      refine hb ⟨v c, fun s hs => ?_⟩
      have h1 := hc (mem_image_of_mem v.symm hs)
      have h2 := v.monotone h1
      rwa [OrderIso.apply_symm_apply] at h2
    rw [Real.sInf_of_not_bddBelow hb', Real.sInf_of_not_bddBelow hb, hv']

section Similarity

open LatticeProb.LQG (massClockInv massReparam_eq_of_massParam)

/-- **The covariance of the area clock with the first visit time** (`massReparamCurve_similarity`, with the
quantum time of the new root identified as the first visit time `firstHit q z` of the reparametrized curve `q`). -/
theorem massReparamCurve_similarity_firstHit {μ : Measure ℂ} {e : C(ℝ, ℂ)} (hG : IsGoodMassClock μ e)
    (harea : ∀ s t : ℚ, s ≤ t →
      μ (massReparamCurve μ e '' Icc (s : ℝ) t) = ENNReal.ofReal ((t : ℝ) - s))
    {C : ℝ} (hC : 0 < C) (z : ℂ) :
    massReparamCurve (μ.map (similarityInvHomeomorph C z hC.ne')) (affineReroot z C 0 e) =
      curveSimilarityPullback C z (curveTimeTranslate (firstHit (massReparamCurve μ e) z)
        (massReparamCurve μ e)) := by
  obtain ⟨v, hv0, hv⟩ := exists_orderIso_massClockInv hG
  have hwv : ∀ t, massReparamCurve μ e t = e (v t) := by
    intro t
    rw [massReparamCurve_apply_of_good hG]
    show e (massClockInv μ e t) = e (v t)
    rw [hv]
  rw [firstHit_comp_orderIso e v hv0 z hwv]
  have hreal : ∀ s t : ℝ, s ≤ t → μ (massReparamCurve μ e '' Icc s t) = ENNReal.ofReal (t - s) :=
    fun s t hst => LatticeProb.VagueLimit.measure_image_Icc_eq_ofReal_of_rat harea hst
  obtain ⟨tz, htz⟩ : ∃ tz : ℝ, tz = firstHit e z := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = v.symm tz := ⟨_, rfl⟩
  rw [← htz, ← hτ]
  have hvτ : v τ = tz := by rw [hτ, OrderIso.apply_symm_apply]
  have hC2 : 0 < C ^ 2 := pow_pos hC 2
  -- the time change of the transformed pair
  let v' : ℝ ≃o ℝ := ((OrderIso.addRight τ).trans v).trans
    ((OrderIso.addRight (-tz)).trans (OrderIso.mulLeft₀ (C ^ 2)⁻¹ (inv_pos.2 hC2)))
  have hv'_apply : ∀ s, v' s = (C ^ 2)⁻¹ * (v (s + τ) + -tz) := fun s => rfl
  have hv'0 : v' 0 = 0 := by rw [hv'_apply, zero_add, hvτ, add_neg_cancel, mul_zero]
  have hrr : ∀ s, tz + C ^ 2 * v' s = v (s + τ) := by
    intro s
    rw [hv'_apply, ← mul_assoc, mul_inv_cancel₀ hC2.ne', one_mul]
    ring
  have hη : ∀ s, curveSimilarityPullback C z (curveTimeTranslate τ (massReparamCurve μ e)) s =
      affineReroot z C 0 e (v' s) := by
    intro s
    show ((C⁻¹ : ℝ) : ℂ) * (massReparamCurve μ e (s + τ) - z) =
      (((C : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I))⁻¹) * (e (firstHit e z + C ^ 2 * v' s) - z)
    rw [← htz, hrr, hwv, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, Complex.ofReal_inv]
  have harea' : ∀ s t : ℝ, s ≤ t → (μ.map (similarityInvHomeomorph C z hC.ne'))
      (curveSimilarityPullback C z (curveTimeTranslate τ (massReparamCurve μ e)) '' Icc s t) =
        ENNReal.ofReal (t - s) := by
    intro s t hst
    have himg : ⇑(curveSimilarityPullback C z (curveTimeTranslate τ (massReparamCurve μ e))) '' Icc s t =
        similarityInvHomeomorph C z hC.ne' '' (massReparamCurve μ e '' Icc (s + τ) (t + τ)) := by
      rw [← Set.image_add_const_Icc, Set.image_image, Set.image_image]
      rfl
    have hK : IsCompact (massReparamCurve μ e '' Icc (s + τ) (t + τ)) :=
      isCompact_Icc.image (massReparamCurve μ e).continuous
    rw [himg, Measure.map_apply (similarityInvHomeomorph C z hC.ne').measurable
      (hK.image (similarityInvHomeomorph C z hC.ne').continuous).isClosed.measurableSet,
      Homeomorph.preimage_image, hreal _ _ (by linarith)]
    congr 1
    ring
  have hmp := massReparam_eq_of_massParam (μ.map (similarityInvHomeomorph C z hC.ne'))
    (affineReroot z C 0 e) (curveSimilarityPullback C z (curveTimeTranslate τ (massReparamCurve μ e)))
    v' hv'0 hη harea'
  have hG' := isGoodMassClock_of_massParam v' hv'0 hη harea'
  ext s
  rw [massReparamCurve_apply_of_good hG', hmp]

/-- **The covariance of the area clock curve with the first visit time** on a good pair. -/
theorem areaClockCurve_similarity_firstHit {M : Field → Measure ℂ} {h : Field} {e : C(ℝ, ℂ)} {γ C : ℝ}
    {z : ℂ} (hgood : AreaClockGood M (h, e))
    (hcov : M (lqgSimilarityField γ C z h) = (M h).map fun w => ((C⁻¹ : ℝ) : ℂ) * (w - z)) (hC : 0 < C) :
    areaClockCurve M (lqgSimilarityField γ C z h, affineReroot z C 0 e) =
      curveSimilarityPullback C z (curveTimeTranslate (firstHit (areaClockCurve M (h, e)) z)
        (areaClockCurve M (h, e))) := by
  obtain ⟨hfin, hG, harea⟩ := hgood
  replace hfin : ∀ n : ℕ, M h (Metric.closedBall 0 n) < ⊤ := hfin
  replace hG : IsGoodMassClock (LatticeProb.finiteOnCompactsPart (M h)) e := hG
  replace harea : ∀ s t : ℚ, s ≤ t → LatticeProb.finiteOnCompactsPart (M h)
      (massReparamCurve (LatticeProb.finiteOnCompactsPart (M h)) e '' Icc (s : ℝ) t) =
        ENNReal.ofReal ((t : ℝ) - s) := harea
  have hfoc : IsFiniteMeasureOnCompacts (M h) := isFiniteMeasureOnCompacts_of_forall_closedBall hfin
  have hF : LatticeProb.finiteOnCompactsPart (M h) = M h := LatticeProb.finiteOnCompactsPart_eq_self (M h)
  have hmap : ((M h).map fun w => ((C⁻¹ : ℝ) : ℂ) * (w - z)) =
      (M h).map (similarityInvHomeomorph C z hC.ne') := rfl
  have hfoc' : IsFiniteMeasureOnCompacts ((M h).map (similarityInvHomeomorph C z hC.ne')) :=
    isFiniteMeasureOnCompacts_map_homeomorph _
  have hF' : LatticeProb.finiteOnCompactsPart (M (lqgSimilarityField γ C z h)) =
      (M h).map (similarityInvHomeomorph C z hC.ne') := by
    rw [hcov, hmap]
    exact LatticeProb.finiteOnCompactsPart_eq_self _
  rw [hF] at hG harea
  have hτ := massReparamCurve_similarity_firstHit hG harea hC z
  show massReparamCurve (LatticeProb.finiteOnCompactsPart (M (lqgSimilarityField γ C z h)))
      (affineReroot z C 0 e) =
    curveSimilarityPullback C z (curveTimeTranslate
      (firstHit (massReparamCurve (LatticeProb.finiteOnCompactsPart (M h)) e) z)
      (massReparamCurve (LatticeProb.finiteOnCompactsPart (M h)) e))
  rw [hF', hF]
  exact hτ

end Similarity

/-- Moving the last factor inside: `∫ (∫ f(a, b, v) dv) d(a, b) = ∫ f d(μa ⊗ (μb ⊗ μc))`. -/
theorem lintegral_prod_assoc_right {α β δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace δ] {μa : Measure α} {μb : Measure β} {μc : Measure δ} [SFinite μa] [SFinite μb]
    [SFinite μc] {f : α × β × δ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, ∫⁻ v, f (y.1, (y.2, v)) ∂μc ∂(μa.prod μb) = ∫⁻ x, f x ∂(μa.prod (μb.prod μc)) := by
  have h2 : Measurable fun p : (α × β) × δ => f (p.1.1, (p.1.2, p.2)) :=
    hf.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have h1 : Measurable fun y : α × β => ∫⁻ v, f (y.1, (y.2, v)) ∂μc := h2.lintegral_prod_right'
  rw [lintegral_prod _ h1.aemeasurable, lintegral_prod _ hf.aemeasurable]
  refine lintegral_congr fun a => ?_
  have h3 : Measurable fun y : β × δ => f (a, y) := hf.comp measurable_prodMk_left
  rw [lintegral_prod _ h3.aemeasurable]

/-- **Rerooting in the phase**: if the curve `Q x` is `C⁻¹ (q(· + τ) − Z)` with `τ` the first visit time of `Z`
for every `x = (a, b, v)`, `Z = Z (a, b)`, then for a test function `Ψ` invariant under positive dilations of the
curve, the mean over `(a, b)` and the uniform phase `θ` of `Ψ` at the curve `q` recentred at `Z` and the phase
`(θ − τ) mod 1` is the mean of `Ψ (Q x, θ)`. -/
theorem lintegral_reroot_phase {A B V : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace V]
    {μa : Measure A} {μb : Measure B} {μc : Measure V} [SFinite μa] [SFinite μb] [IsProbabilityMeasure μc]
    {Ψ : C(ℝ, ℂ) × ℝ → ℝ≥0∞} (hΨ : Measurable Ψ) (hscale : ∀ c : ℝ, 0 < c → ∀ x t, Ψ (c • x, t) = Ψ (x, t))
    (q : C(ℝ, ℂ)) {Z : A × B → ℂ} (hZ : Measurable Z) {C : A × B × V → ℝ} (hC : ∀ x, 0 < C x)
    {Q : A × B × V → C(ℝ, ℂ)} (hQm : Measurable Q)
    (hQ : ∀ x, Q x = curveSimilarityPullback (C x) (Z (x.1, x.2.1))
      (curveTimeTranslate (firstHit q (Z (x.1, x.2.1))) q)) :
    ∫⁻ θ, ∫⁻ y, Ψ (recenterAt (Z y) q, toIcoMod (zero_lt_one' ℝ) 0 (θ - firstHit q (Z y))) ∂(μa.prod μb)
        ∂zeroConePhase =
      ∫⁻ x, ∫⁻ θ, Ψ (Q x, θ) ∂zeroConePhase ∂(μa.prod (μb.prod μc)) := by
  have hZy : Measurable fun p : ℝ × (A × B) => Z p.2 := hZ.comp measurable_snd
  have hsw : AEMeasurable (Function.uncurry fun (θ : ℝ) (y : A × B) =>
      Ψ (recenterAt (Z y) q, toIcoMod (zero_lt_one' ℝ) 0 (θ - firstHit q (Z y))))
      (zeroConePhase.prod (μa.prod μb)) :=
    (hΨ.comp ((measurable_recenterAt.comp (hZy.prodMk measurable_const)).prodMk
      ((LatticeProb.DyadicOffset.measurable_toIcoMod (zero_lt_one' ℝ)).comp
        (measurable_fst.sub (measurable_firstHit.comp (measurable_const.prodMk hZy)))))).aemeasurable
  have hfx : Measurable fun x : A × B × V => ∫⁻ θ, Ψ (Q x, θ) ∂zeroConePhase :=
    (hΨ.comp ((hQm.comp measurable_fst).prodMk measurable_snd)).lintegral_prod_right'
  rw [lintegral_lintegral_swap hsw, ← lintegral_prod_assoc_right hfx]
  refine lintegral_congr fun y => ?_
  have hkey : ∀ v : V, ∫⁻ θ, Ψ (recenterAt (Z y) q, toIcoMod (zero_lt_one' ℝ) 0 (θ - firstHit q (Z y)))
      ∂zeroConePhase = ∫⁻ θ, Ψ (Q (y.1, (y.2, v)), θ) ∂zeroConePhase := by
    intro v
    have hpt : ∀ θ, Ψ (recenterAt (Z y) q, toIcoMod (zero_lt_one' ℝ) 0 (θ - firstHit q (Z y))) =
        Ψ (Q (y.1, (y.2, v)), toIcoMod (zero_lt_one' ℝ) 0 (θ + -firstHit q (Z y))) := by
      intro θ
      rw [hQ (y.1, (y.2, v)), ← smul_curveSimilarityPullback_one, ← sub_eq_add_neg]
      exact (hscale (C (y.1, (y.2, v)))⁻¹ (inv_pos.2 (hC _)) (recenterAt (Z y) q)
        (toIcoMod (zero_lt_one' ℝ) 0 (θ - firstHit q (Z y)))).symm
    have hg : Measurable fun θ : ℝ => Ψ (Q (y.1, (y.2, v)), θ) := hΨ.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_congr hpt]
    exact lintegral_zeroConePhase_toIcoMod hg _
  rw [lintegral_congr fun v => (hkey v).symm, lintegral_const, measure_univ, mul_one]

/-- **Rerooting in law**: if `fT` carries `μ ⊗ ν` to `μ` and every section of `gT` preserves `λ`, then the mean of
`Ξ (fT (h, x), gT ((h, x), e))` over `x ∼ ν` and `(h, e) ∼ μ ⊗ λ` is the mean of `Ξ` under `μ ⊗ λ`
(`map_prod_skew_eq`). -/
theorem lintegral_reroot_law {F E W : Type*} [MeasurableSpace F] [MeasurableSpace E] [MeasurableSpace W]
    {μ : Measure F} {lam : Measure E} {ν : Measure W} [IsProbabilityMeasure μ] [IsProbabilityMeasure lam]
    [IsProbabilityMeasure ν] {fT : F × W → F} (hfT : Measurable fT) {gT : (F × W) × E → E} (hgT : Measurable gT)
    (hmap : (μ.prod ν).map fT = μ) (hsec : ∀ x, lam.map (fun y => gT (x, y)) = lam) {Ξ : F × E → ℝ≥0∞}
    (hΞ : Measurable Ξ) :
    ∫⁻ p, ∫⁻ x, Ξ (fT (p.1, x), gT ((p.1, x), p.2)) ∂ν ∂(μ.prod lam) = ∫⁻ p, Ξ p ∂(μ.prod lam) := by
  have hTm : Measurable fun y : (F × W) × E => (fT y.1, gT y) := (hfT.comp measurable_fst).prodMk hgT
  have hm : Measurable fun y : (F × W) × E => Ξ (fT y.1, gT y) := hΞ.comp hTm
  have hR2 : ((μ.prod ν).prod lam).map (fun y => (fT y.1, gT y)) = μ.prod lam := by
    rw [map_prod_skew_eq hfT hgT hsec, hmap]
  calc ∫⁻ p, ∫⁻ x, Ξ (fT (p.1, x), gT ((p.1, x), p.2)) ∂ν ∂(μ.prod lam)
      = ∫⁻ y, Ξ (fT y.1, gT y) ∂((μ.prod ν).prod lam) := lintegral_prod_reorder hm
    _ = ∫⁻ p, Ξ p ∂(((μ.prod ν).prod lam).map fun y => (fT y.1, gT y)) := (lintegral_map hΞ hTm).symm
    _ = ∫⁻ p, Ξ p ∂(μ.prod lam) := by rw [hR2]

/-! ## The uniform root and the rerooted field and curve -/

/-- **The uniform root** `corner + side · (u₁ + i u₂)` of the capped square `Ŝ_m` of the dyadic system `q` for the
area measure of the field `h`, at `x = (h, q, u)`. -/
def rootPoint (γ : ℝ) (m : ℝ≥0∞) (x : Field × ZeroConeRoot.DyCoord × (ℝ × ℝ)) : ℂ :=
  ZeroConeRoot.rootSample (ZeroConeRoot.fieldArea γ x.1) x.2.1 m x.2.2

theorem measurable_rootPoint (γ : ℝ) (m : ℝ≥0∞) : Measurable (rootPoint γ m) :=
  ZeroConeRoot.measurable_rootSample_comp ((ZeroConeRoot.measurable_fieldArea γ).comp measurable_fst)
    measurable_snd.fst measurable_snd.snd m

/-- **The rerooted field** `h(C · + Z) + Q log C` at the uniform root `Z` with the scale `C x`, at
`x = (h, q, u, v)`. -/
def rerootField (γ : ℝ) (m : ℝ≥0∞) (C : Field × ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ → ℝ)
    (x : Field × ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ) : Field :=
  lqgSimilarityField γ (C x) (rootPoint γ m (x.1, x.2.1, x.2.2.1)) x.1

/-- **The rerooted curve**: the curve `e` re-rooted at the uniform root `Z` with the scale `C x`. -/
def rerootCurve (γ : ℝ) (m : ℝ≥0∞) (C : Field × ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ → ℝ)
    (y : (Field × ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ) × C(ℝ, ℂ)) : C(ℝ, ℂ) :=
  affineReroot (rootPoint γ m (y.1.1, y.1.2.1, y.1.2.2.1)) (C y.1) 0 y.2

/-- The integrand of the pair identity: `Ψ` at the curve `qc (h, e)` recentred at the uniform root `Z` and the
phase `(θ − τ_Z) mod 1`. -/
def pairIntegrand (γ : ℝ) (m : ℝ≥0∞) (Ψ : C(ℝ, ℂ) × ℝ → ℝ≥0∞) (qc : Field × C(ℝ, ℂ) → C(ℝ, ℂ))
    (he : Field × C(ℝ, ℂ)) (y : ZeroConeRoot.DyCoord × (ℝ × ℝ)) (θ : ℝ) : ℝ≥0∞ :=
  Ψ (recenterAt (rootPoint γ m (he.1, y.1, y.2)) (qc he),
    toIcoMod (zero_lt_one' ℝ) 0 (θ - firstHit (qc he) (rootPoint γ m (he.1, y.1, y.2))))

theorem measurable_rerootField (γ : ℝ) (m : ℝ≥0∞) {C : Field × ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ → ℝ}
    (hC : Measurable C) (hpos : ∀ x, 0 < C x) : Measurable (rerootField γ m C) := by
  have hZ : Measurable fun x : Field × ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ =>
      rootPoint γ m (x.1, x.2.1, x.2.2.1) :=
    (measurable_rootPoint γ m).comp (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst))
  have h := (measurable_lqgSimilarityAction γ).comp ((hC.prodMk hZ).prodMk measurable_fst)
  have e : rerootField γ m C = fun x => lqgSimilarityAction γ (C x, rootPoint γ m (x.1, x.2.1, x.2.2.1)) x.1 :=
    funext fun x =>
      (lqgSimilarityAction_of_pos γ (t := (C x, rootPoint γ m (x.1, x.2.1, x.2.2.1))) (hpos x) x.1).symm
  rw [e]
  exact h

theorem measurable_rerootCurve (γ : ℝ) (m : ℝ≥0∞) {C : Field × ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ → ℝ}
    (hC : Measurable C) : Measurable (rerootCurve γ m C) := by
  have hZ : Measurable fun y : (Field × ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ) × C(ℝ, ℂ) =>
      rootPoint γ m (y.1.1, y.1.2.1, y.1.2.2.1) := by
    have h := (measurable_rootPoint γ m).comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_fst.snd.snd.fst) :
        Measurable fun y : (Field × ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ) × C(ℝ, ℂ) =>
          (y.1.1, y.1.2.1, y.1.2.2.1))
    simp only [Function.comp_def] at h
    exact h
  have hC1 : Measurable fun y : (Field × ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ) × C(ℝ, ℂ) => C y.1 :=
    hC.comp measurable_fst
  have h := measurable_affineReroot_joint.comp ((hC1.prodMk hZ).prodMk measurable_snd)
  simp only [Function.comp_def] at h
  exact h

section ZeroCone

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {X X₀ hIG₀ : Ω → Field} {B B' B₀ B₀' : ℝ≥0 → Ω → ℝ} {U : Ω → ℝ}
  {ηL η η₀ : Ω → C(ℝ, ℂ)} {bm : Ω → Path2}

/-- **The quantum-time curve with the LQG coordinate change, the new root at the first visit time**
(`zeroConeQuantumCurveCovariance` with `τ = firstHit q z`): the area clock curve `qc` of the Borel area map of
`zeroConeAreaCoordinateChange` returns `η₀` almost surely, and for almost every field `h` and curve `e`, for all
`C > 0` and `z`, `qc(h(C · + z) + Q log C, ψ⁻¹ ∘ e re-rooted at z) = ψ⁻¹ ∘ qc(h, e)(· + firstHit (qc (h, e)) z)`. -/
theorem exists_quantumCurve_firstHit (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm)
    (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    ∃ qc : Field × C(ℝ, ℂ) → C(ℝ, ℂ), Measurable qc ∧
      (∀ᵐ ω ∂P, qc (zeroConeFieldOf γ X₀ B₀ B₀' ω, ηL ω) = η₀ ω) ∧
      ∀ᵐ h ∂P.map (zeroConeFieldOf γ X₀ B₀ B₀'), ∀ᵐ e ∂P.map ηL, ∀ C : ℝ, 0 < C → ∀ z : ℂ,
        qc (lqgSimilarityField γ C z h, affineReroot z C 0 e) =
          curveSimilarityPullback C z (curveTimeTranslate (firstHit (qc (h, e)) z) (qc (h, e))) := by
  obtain ⟨M, hM, hMlaw⟩ := zeroConeAreaCoordinateChange γ hγ
  have hP : IsProbabilityMeasure P := D.isProbabilityMeasure
  have hcov := hMlaw P X₀ B₀ B₀' D.isProbabilityMeasure D.gff₀ D.bm_B₀ D.bm_B₀' D.indep_cone₀.1
    D.indep_cone₀.2
  obtain ⟨H', hH'm, hH'ind, hH'eq⟩ := exists_zeroConeField_version_indepFun_igCurve D hγ
  have hh₀ : AEMeasurable (zeroConeFieldOf γ X₀ B₀ B₀') P := hH'm.aemeasurable.congr hH'eq
  have hηm : Measurable ηL := D.measurable_curves.1
  have hgoodω : ∀ᵐ ω ∂P, AreaClockGood M (zeroConeFieldOf γ X₀ B₀ B₀' ω, ηL ω) ∧
      areaClockCurve M (zeroConeFieldOf γ X₀ B₀ B₀' ω, ηL ω) = η₀ ω := by
    filter_upwards [ae_of_ae_map hh₀ hcov, D.areaParam₀] with ω hω hap
    obtain ⟨⟨φ, hφ0, hφ⟩, harea⟩ := hap
    exact areaClockGood_of_areaParam hω.1.1 φ hφ0 hφ (harea (M (zeroConeFieldOf γ X₀ B₀ B₀' ω)) hω.1)
  have hA : ∀ᵐ a ∂P.map (zeroConeFieldOf γ X₀ B₀ B₀'), ∀ᵐ e ∂P.map ηL, AreaClockGood M (a, e) :=
    ae_ae_mem_of_indepFun_version hH'm hηm hH'ind hH'eq (measurableSet_areaClockGood hM)
      (hgoodω.mono fun _ h => h.1)
  refine ⟨areaClockCurve M, measurable_areaClockCurve hM, hgoodω.mono fun _ h => h.2, ?_⟩
  filter_upwards [hA, hcov] with a ha hca
  filter_upwards [ha] with e he C hC z
  exact areaClockCurve_similarity_firstHit he (hca.2 C hC z) hC

/-- **The scales of Lemma A.4 at the uniform root of the capped square** `Ŝ_m` (`ZeroConeUniformRootLemmaA4`, with
the area map `fieldArea γ` and the sampler `rootSample`): a measurable `C > 0` of `(h, q, u, v)` such that the
field `h(C · + Z) + Q log C` has the law of the zero-cone field. -/
theorem exists_rerootScales (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm)
    (hγ : γ ∈ Ioo (0 : ℝ) 2) (hA4 : ZeroConeUniformRootLemmaA4 γ hγ) {m : ℝ≥0∞} (hm0 : m ≠ 0) (hmtop : m ≠ ∞) :
    ∃ Cn : Field × ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ → ℝ, Measurable Cn ∧ (∀ x, 0 < Cn x) ∧
      ((P.map (zeroConeFieldOf γ X₀ B₀ B₀')).prod (ZeroConeRoot.uniformDyadicLaw.prod
          (ZeroConeRoot.unifSquareLaw.prod (unifIco 1)))).map (rerootField γ m Cn) =
        P.map (zeroConeFieldOf γ X₀ B₀ B₀') := by
  have hP : IsProbabilityMeasure P := D.isProbabilityMeasure
  have hMv := ZeroConeRoot.ae_isVagueLimitC_fieldArea hγ D.gff₀ D.bm_B₀ D.bm_B₀' D.indep_cone₀.1
    D.indep_cone₀.2
  obtain ⟨hA2, hlaw⟩ := hA4 P X₀ B₀ B₀' hP D.gff₀ D.bm_B₀ D.bm_B₀' D.indep_cone₀.1 D.indep_cone₀.2
    (ZeroConeRoot.fieldArea γ) (ZeroConeRoot.measurable_fieldArea γ) hMv
  have hgood := ZeroConeRoot.ae_goodPair (M := ZeroConeRoot.fieldArea γ) (hMv.mono fun _ hh => hh.1) hA2
  obtain ⟨C, hCm, hCpos, hClaw⟩ := hlaw m hm0 hmtop (rootPoint γ m) (measurable_rootPoint γ m)
    (ZeroConeRoot.ae_rootSample_affine hgood hm0 hmtop)
  exact ⟨C, hCm, hCpos, hClaw⟩

/-- **The pair form of the exact rerooting identity** at the uniform root `Z` of the capped square `Ŝ_m` of an
independent uniform dyadic system (Gwynne–Miller–Sheffield, arXiv:1705.11161v5, (A.2) and Lemma A.4, p. 38; this
pair form is not in the printed proof): for every measurable test function `Ψ` of a curve and a phase which is
invariant under positive dilations of the curve, the zero-cone curve recentred at its first visit to `Z` and the
phase `(θ − τ_Z) mod 1` have the law of the curve `η₀` and the phase `θ`. -/
def ZeroConePairSquareIdentity (_D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm)
    (_hγ : γ ∈ Ioo (0 : ℝ) 2) : Prop :=
  ∀ m : ℝ≥0∞, m ≠ 0 → m ≠ ∞ → ∀ Ψ : C(ℝ, ℂ) × ℝ → ℝ≥0∞, Measurable Ψ →
    (∀ c : ℝ, 0 < c → ∀ x t, Ψ (c • x, t) = Ψ (x, t)) →
    ∫⁻ x, Ψ (recenterAt (ZeroConeRoot.rootSample (ZeroConeRoot.fieldArea γ (zeroConeFieldOf γ X₀ B₀ B₀' x.1.1))
          x.2.1 m x.2.2) (η₀ x.1.1),
        toIcoMod (zero_lt_one' ℝ) 0 (x.1.2 - firstHit (η₀ x.1.1)
          (ZeroConeRoot.rootSample (ZeroConeRoot.fieldArea γ (zeroConeFieldOf γ X₀ B₀ B₀' x.1.1)) x.2.1 m x.2.2)))
      ∂((P.prod zeroConePhase).prod (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)) =
    ∫⁻ p, Ψ (η₀ p.1, p.2) ∂(P.prod zeroConePhase)

set_option maxHeartbeats 400000 in
/-- **The pair form of the exact rerooting identity holds**, from Lemma A.4 at the uniform roots of the capped
squares (`ZeroConeUniformRootLemmaA4`) and the scale and translation invariance of the law of whole-plane
space-filling SLE (`SpaceFillingSLESimilarityLaw`): the field and curve rerooted at `T(w) = Z + C w` have the joint
law of the field and curve (`map_prod_skew_eq`), the new quantum-time curve is `C⁻¹` times the old one recentred at
its first visit to `Z` (`exists_quantumCurve_firstHit`), and the phase `(θ − τ_Z) mod 1` is uniform given everything
(`lintegral_zeroConePhase_toIcoMod`); the scale `C` disappears since `Ψ` is invariant under dilations. -/
theorem zeroConePairSquareIdentity (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm)
    (hγ : γ ∈ Ioo (0 : ℝ) 2) (hA4 : ZeroConeUniformRootLemmaA4 γ hγ) (hS : SpaceFillingSLESimilarityLaw D hγ) :
    ZeroConePairSquareIdentity D hγ := by
  unfold ZeroConePairSquareIdentity
  intro m hm0 hmtop Ψ hΨ hscale
  have hP : IsProbabilityMeasure P := D.isProbabilityMeasure
  obtain ⟨H', hH'm, hH'ind, hH'eq⟩ := exists_zeroConeField_version_indepFun_igCurve D hγ
  obtain ⟨qc, hqcm, hqca, hqcov⟩ := exists_quantumCurve_firstHit D hγ
  obtain ⟨Cn, hCnm, hCnpos, hCnlaw⟩ := exists_rerootScales D hγ hA4 hm0 hmtop
  have hηm : Measurable ηL := D.measurable_curves.1
  have hμH' : P.map H' = P.map (zeroConeFieldOf γ X₀ B₀ B₀') := Measure.map_congr hH'eq
  have hpair : P.map (fun ω => (H' ω, ηL ω)) = (P.map (zeroConeFieldOf γ X₀ B₀ B₀')).prod (P.map ηL) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hH'm.aemeasurable hηm.aemeasurable).1 hH'ind, hμH']
  have hpm : Measurable fun ω => (H' ω, ηL ω) := hH'm.prodMk hηm
  -- the rerooting maps and their laws
  have hfT : Measurable (rerootField γ m Cn) := measurable_rerootField γ m hCnm hCnpos
  have hgT : Measurable (rerootCurve γ m Cn) := measurable_rerootCurve γ m hCnm
  have hsec : ∀ x, (P.map ηL).map (fun y => rerootCurve γ m Cn (x, y)) = P.map ηL := by
    intro x
    have hg : Measurable fun y => rerootCurve γ m Cn (x, y) := by
      have h : Measurable (rerootCurve γ m Cn ∘ Prod.mk x) := hgT.comp measurable_prodMk_left
      simp only [Function.comp_def] at h
      exact h
    have hS' : P.map (fun ω => rerootCurve γ m Cn (x, ηL ω)) = P.map ηL :=
      (hS (Cn x) (hCnpos x) (rootPoint γ m (x.1, x.2.1, x.2.2.1))).map_eq
    rw [Measure.map_map hg hηm]
    simp only [Function.comp_def]
    exact hS'
  -- measurability of the integrands
  have hR : Measurable fun p : ((Field × C(ℝ, ℂ)) × ℝ) × (ZeroConeRoot.DyCoord × (ℝ × ℝ)) =>
      pairIntegrand γ m Ψ qc p.1.1 p.2 p.1.2 := by
    have hZp : Measurable fun p : ((Field × C(ℝ, ℂ)) × ℝ) × (ZeroConeRoot.DyCoord × (ℝ × ℝ)) =>
        rootPoint γ m (p.1.1.1, p.2.1, p.2.2) := by
      have h := (measurable_rootPoint γ m).comp
        (measurable_fst.fst.fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd) :
          Measurable fun p : ((Field × C(ℝ, ℂ)) × ℝ) × (ZeroConeRoot.DyCoord × (ℝ × ℝ)) => (p.1.1.1, p.2.1, p.2.2))
      simp only [Function.comp_def] at h
      exact h
    have hqp : Measurable fun p : ((Field × C(ℝ, ℂ)) × ℝ) × (ZeroConeRoot.DyCoord × (ℝ × ℝ)) => qc p.1.1 := by
      have h := hqcm.comp (measurable_fst.fst :
        Measurable fun p : ((Field × C(ℝ, ℂ)) × ℝ) × (ZeroConeRoot.DyCoord × (ℝ × ℝ)) => p.1.1)
      simp only [Function.comp_def] at h
      exact h
    have h := hΨ.comp ((measurable_recenterAt.comp (hZp.prodMk hqp)).prodMk
      ((LatticeProb.DyadicOffset.measurable_toIcoMod (zero_lt_one' ℝ)).comp
        (measurable_fst.snd.sub (measurable_firstHit.comp (hqp.prodMk hZp)))))
    simp only [Function.comp_def] at h
    exact h
  have hRx : Measurable fun x : (Ω × ℝ) × (ZeroConeRoot.DyCoord × (ℝ × ℝ)) =>
      pairIntegrand γ m Ψ qc (H' x.1.1, ηL x.1.1) x.2 x.1.2 := by
    have h := hR.comp (((hpm.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd :
      Measurable fun x : (Ω × ℝ) × (ZeroConeRoot.DyCoord × (ℝ × ℝ)) =>
        (((H' x.1.1, ηL x.1.1), x.1.2), x.2))
    simp only [Function.comp_def] at h
    exact h
  have hΨm : Measurable fun z : (Field × C(ℝ, ℂ)) × ℝ =>
      ∫⁻ y, pairIntegrand γ m Ψ qc z.1 y z.2 ∂(ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw) :=
    hR.lintegral_prod_right'
  have hm4 : Measurable fun p : Ω × ℝ =>
      ∫⁻ y, pairIntegrand γ m Ψ qc (H' p.1, ηL p.1) y p.2
        ∂(ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw) := by
    have h := hΨm.comp ((hpm.comp measurable_fst).prodMk measurable_snd)
    simp only [Function.comp_def] at h
    exact h
  have hΘm : Measurable fun he : Field × C(ℝ, ℂ) =>
      ∫⁻ θ, ∫⁻ y, pairIntegrand γ m Ψ qc he y θ ∂(ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)
        ∂zeroConePhase :=
    hΨm.lintegral_prod_right'
  have hΞm : Measurable fun he : Field × C(ℝ, ℂ) => ∫⁻ θ, Ψ (qc he, θ) ∂zeroConePhase := by
    have h := hΨ.comp ((hqcm.comp measurable_fst).prodMk measurable_snd :
      Measurable fun p : (Field × C(ℝ, ℂ)) × ℝ => (qc p.1, p.2))
    simp only [Function.comp_def] at h
    exact h.lintegral_prod_right'
  have hfT1 : Measurable fun y : (Field × ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ) × C(ℝ, ℂ) =>
      rerootField γ m Cn y.1 := by
    have h : Measurable (rerootField γ m Cn ∘
        (Prod.fst : (Field × ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ) × C(ℝ, ℂ) → _)) :=
      hfT.comp measurable_fst
    simp only [Function.comp_def] at h
    exact h
  have hTm : Measurable fun y : (Field × ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ) × C(ℝ, ℂ) =>
      (rerootField γ m Cn y.1, rerootCurve γ m Cn y) := hfT1.prodMk hgT
  have hm7 : Measurable fun p : Field × C(ℝ, ℂ) =>
      ∫⁻ x, ∫⁻ θ, Ψ (qc (rerootField γ m Cn (p.1, x), rerootCurve γ m Cn ((p.1, x), p.2)), θ) ∂zeroConePhase
        ∂(ZeroConeRoot.uniformDyadicLaw.prod (ZeroConeRoot.unifSquareLaw.prod (unifIco 1))) := by
    have h := (hΞm.comp hTm).comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd :
      Measurable fun p : (Field × C(ℝ, ℂ)) × (ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ) => ((p.1.1, p.2), p.1.2))
    simp only [Function.comp_def] at h
    exact h.lintegral_prod_right'
  have hm10 : Measurable fun p : Ω × ℝ => Ψ (qc (H' p.1, ηL p.1), p.2) := by
    have h := hΨ.comp ((hqcm.comp (hpm.comp measurable_fst)).prodMk measurable_snd :
      Measurable fun p : Ω × ℝ => (qc (H' p.1, ηL p.1), p.2))
    simp only [Function.comp_def] at h
    exact h
  have hqa' : ∀ᵐ ω ∂P, qc (H' ω, ηL ω) = η₀ ω := by
    filter_upwards [hqca, hH'eq] with ω h1 h2
    rw [h2, h1]
  have hlift : ∀ᵐ x ∂((P.prod zeroConePhase).prod (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)),
      H' x.1.1 = zeroConeFieldOf γ X₀ B₀ B₀' x.1.1 ∧ qc (H' x.1.1, ηL x.1.1) = η₀ x.1.1 := by
    have h1 : ∀ᵐ ω ∂P, H' ω = zeroConeFieldOf γ X₀ B₀ B₀' ω ∧ qc (H' ω, ηL ω) = η₀ ω := by
      filter_upwards [hH'eq, hqa'] with ω h1 h2
      exact ⟨h1, h2⟩
    exact Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae h1)
  -- at good pairs, the rerooting in the phase
  have hstep : ∀ᵐ h ∂(P.map (zeroConeFieldOf γ X₀ B₀ B₀')), ∀ᵐ e ∂(P.map ηL),
      ∫⁻ θ, ∫⁻ y, pairIntegrand γ m Ψ qc (h, e) y θ
          ∂(ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw) ∂zeroConePhase =
        ∫⁻ x, ∫⁻ θ, Ψ (qc (rerootField γ m Cn (h, x), rerootCurve γ m Cn ((h, x), e)), θ) ∂zeroConePhase
          ∂(ZeroConeRoot.uniformDyadicLaw.prod (ZeroConeRoot.unifSquareLaw.prod (unifIco 1))) := by
    filter_upwards [hqcov] with h hh
    filter_upwards [hh] with e he
    have hZ : Measurable fun y : ZeroConeRoot.DyCoord × (ℝ × ℝ) => rootPoint γ m (h, y.1, y.2) := by
      have h' := (measurable_rootPoint γ m).comp
        (measurable_const.prodMk (measurable_fst.prodMk measurable_snd) :
          Measurable fun y : ZeroConeRoot.DyCoord × (ℝ × ℝ) => (h, y.1, y.2))
      simp only [Function.comp_def] at h'
      exact h'
    have hQm : Measurable fun x : ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ =>
        qc (rerootField γ m Cn (h, x), rerootCurve γ m Cn ((h, x), e)) := by
      have h' := (hqcm.comp hTm).comp ((measurable_const.prodMk measurable_id).prodMk measurable_const :
        Measurable fun x : ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ => ((h, x), e))
      simp only [Function.comp_def] at h'
      exact h'
    exact lintegral_reroot_phase hΨ hscale (qc (h, e)) hZ (C := fun x => Cn (h, x)) (fun x => hCnpos _) hQm
      (fun x => he (Cn (h, x)) (hCnpos _) (rootPoint γ m (h, x.1, x.2.1)))
  calc _ = ∫⁻ x, pairIntegrand γ m Ψ qc (H' x.1.1, ηL x.1.1) x.2 x.1.2
        ∂((P.prod zeroConePhase).prod (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hlift] with x hx
        rw [pairIntegrand, hx.2, rootPoint, hx.1]
    _ = ∫⁻ p, ∫⁻ y, pairIntegrand γ m Ψ qc (H' p.1, ηL p.1) y p.2
          ∂(ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw) ∂(P.prod zeroConePhase) :=
        lintegral_prod _ hRx.aemeasurable
    _ = ∫⁻ ω, ∫⁻ θ, ∫⁻ y, pairIntegrand γ m Ψ qc (H' ω, ηL ω) y θ
          ∂(ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw) ∂zeroConePhase ∂P :=
        lintegral_prod _ hm4.aemeasurable
    _ = ∫⁻ he, ∫⁻ θ, ∫⁻ y, pairIntegrand γ m Ψ qc he y θ
          ∂(ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw) ∂zeroConePhase
          ∂((P.map (zeroConeFieldOf γ X₀ B₀ B₀')).prod (P.map ηL)) := by
        rw [← hpair, lintegral_map hΘm hpm]
    _ = ∫⁻ h, ∫⁻ e, ∫⁻ θ, ∫⁻ y, pairIntegrand γ m Ψ qc (h, e) y θ
          ∂(ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw) ∂zeroConePhase ∂(P.map ηL)
          ∂(P.map (zeroConeFieldOf γ X₀ B₀ B₀')) :=
        lintegral_prod _ hΘm.aemeasurable
    _ = ∫⁻ h, ∫⁻ e, ∫⁻ x, ∫⁻ θ, Ψ (qc (rerootField γ m Cn (h, x), rerootCurve γ m Cn ((h, x), e)), θ)
          ∂zeroConePhase ∂(ZeroConeRoot.uniformDyadicLaw.prod (ZeroConeRoot.unifSquareLaw.prod (unifIco 1)))
          ∂(P.map ηL) ∂(P.map (zeroConeFieldOf γ X₀ B₀ B₀')) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hstep] with h hh
        exact lintegral_congr_ae hh
    _ = ∫⁻ p, ∫⁻ x, ∫⁻ θ, Ψ (qc (rerootField γ m Cn (p.1, x), rerootCurve γ m Cn ((p.1, x), p.2)), θ)
          ∂zeroConePhase ∂(ZeroConeRoot.uniformDyadicLaw.prod (ZeroConeRoot.unifSquareLaw.prod (unifIco 1)))
          ∂((P.map (zeroConeFieldOf γ X₀ B₀ B₀')).prod (P.map ηL)) :=
        (lintegral_prod _ hm7.aemeasurable).symm
    _ = ∫⁻ he, ∫⁻ θ, Ψ (qc he, θ) ∂zeroConePhase ∂((P.map (zeroConeFieldOf γ X₀ B₀ B₀')).prod (P.map ηL)) :=
        lintegral_reroot_law hfT hgT hCnlaw hsec hΞm
    _ = ∫⁻ ω, ∫⁻ θ, Ψ (qc (H' ω, ηL ω), θ) ∂zeroConePhase ∂P := by rw [← hpair, lintegral_map hΞm hpm]
    _ = ∫⁻ p, Ψ (qc (H' p.1, ηL p.1), p.2) ∂(P.prod zeroConePhase) := (lintegral_prod _ hm10.aemeasurable).symm
    _ = ∫⁻ p, Ψ (η₀ p.1, p.2) ∂(P.prod zeroConePhase) := by
        refine lintegral_congr_ae ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hqa'] with p hp
        rw [hp]

end ZeroCone

end MatedCRT.ZeroConePolygonal
