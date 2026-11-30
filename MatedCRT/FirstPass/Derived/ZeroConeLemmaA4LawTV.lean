import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawArea
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawRadial
import LatticeProb.LQG.MatedCRT.ConeScaling.FieldLaw
import LatticeProb.LQG.RadialSplicesAndMarkedRooting.RadialSpliceLateralIndep
import LatticeProb.LQG.MatedCRT.GMCFacts.RadialProcess
import LatticeProb.LQG.MatedCRT.GMSCase.ConeLaw
import LatticeProb.LQG.MatedCRT.MoTPort.Foundations.ConeArea4F
import LatticeProb.LQG.Metric.Papers.GM.S1.FieldAux
import LatticeProb.LQG.Metric.Papers.DFGPS.L2_17Core2H
import LatticeProb.LQG.Metric.Field.CircleAvgAffine
import LatticeProb.LQG.Metric.Field.Measurable
import LatticeProb.Prob.CellConfigurations.DyadicExhaustion
import LatticeProb.LQG.MatedCRT.MoTPort.Foundations.GFFMod

/-!
# Local total variation of the field rerooted at a uniform point

Let `X` be a whole-plane GFF normalized by `X_1(0) = 0`, `w` a uniform point of `[−1/4, 1/4)²`
and `v` uniform on `[0, 1)`, all independent, and `h = X + A (1 + v)`. For every `r > 0`, the
field `h(e · + w) + Q log e` rerooted at `w` in the circle-average embedding (`reroot`), restricted
to `B_r(0)`, converges in total variation to the restriction of the circle-average embedding of the
`0`-quantum cone as `A → ∞`.

This is the local total-variation convergence of the proof of Gwynne–Miller–Sheffield
(arXiv:1705.11161, Lemma A.4 and its proof, pp. 38–39), which refers to the proof of
Duplantier–Miller–Sheffield (arXiv:1409.7055, Proposition 4.13 (ii), p. 80) for it; that proposition states
a weak limit. The statement proved here, `ZeroConeLaw.tendsto_tvDist_restrict_reroot`, is a separate result:
it uses the whole-plane field with a random level and local total variation, and it departs from the
printed proof, which uses a zero-boundary GFF on a domain.

* Translation and level. Seen from `w`, `h = X^w + ℓ` with `X^w = X(· + w) − X_1(w)`
  (`transField`) and `ℓ = A (1 + v) + X_1(w)`. For each fixed `w`, `X^w` has the law of `X`
  (`LQGMetric.CircleAvg.map_affine_sub_circleAvg`), and replacing `ℓ` by `A (1 + v)` costs at
  most `E min (1, |X_1(w)| / A)` in total variation (`tvDist_map_prod_shift_le`).
* Radial-lateral split. For a level `a` independent of `X`, the rerooted field of `X + a` has the
  dilated lateral part of `X` and the radial path `radShift Q 0 (ρ + a)`, `ρ` the radial path of
  `X` (`reroot_addConst_zero_eq_fieldOf`, from `ConeScaling.coneRescaleField_fieldOf`). The lateral
  part is independent of `(ρ, a)` and its law is invariant under dilations (for the radial-lateral
  decomposition see DMS, Lemma 4.9 and Definition 4.10, p. 79), so the pair has a product law with the
  lateral factor of the cone
  (`map_restrict_reroot_eq`, `map_restrict_zeroCone_eq`).
* Locality. On `B_r(0)` the field only reads the radial path on `[−T, ∞)` for `T ≥ max 0 (log r)`
  (`restrictTo_fieldOf_freezePath`), and the frozen radial paths converge in total variation
  (`tendsto_tvDist_freezePath_radShift`).

## Main statement

* `ZeroConeLaw.tendsto_tvDist_restrict_reroot`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MatedCRT.ZeroConeLaw

open MatedCRTHarmonic MatedCRTHarmonic.MatedCRT
open ZeroConeRoot (unifSquareLaw)
open LatticeProb.DyadicOffset (unifIco)

/-! ### Shifted uniform laws -/

theorem unifIco_one_eq : unifIco 1 = volume.restrict (Ico (0 : ℝ) 1) := by
  rw [LatticeProb.DyadicOffset.unifIco, ENNReal.ofReal_one, inv_one, one_smul]

theorem measure_inter_le_add_sdiff (ν : Measure ℝ) (S I J : Set ℝ) :
    ν (S ∩ I) ≤ ν (S ∩ J) + ν (I \ J) := by
  refine (measure_mono fun x hx => ?_).trans (measure_union_le (S ∩ J) (I \ J))
  by_cases hJ : x ∈ J
  · exact Or.inl ⟨hx.1, hJ⟩
  · exact Or.inr ⟨hx.2, hJ⟩

theorem ofReal_add_ofReal_neg (s : ℝ) :
    ENNReal.ofReal s + ENNReal.ofReal (-s) = ENNReal.ofReal |s| := by
  rcases le_total 0 s with h | h
  · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.2 h), add_zero, abs_of_nonneg h]
  · rw [ENNReal.ofReal_of_nonpos h, zero_add, abs_of_nonpos h]

theorem volume_Ico_sdiff_Ico_le (s : ℝ) :
    volume (Ico s (1 + s) \ Ico (0 : ℝ) 1) ≤ ENNReal.ofReal |s| := by
  have hsub : Ico s (1 + s) \ Ico (0 : ℝ) 1 ⊆ Ico s 0 ∪ Ico 1 (1 + s) := by
    rintro x ⟨⟨h1, h2⟩, h3⟩
    rw [mem_Ico, not_and_or, not_le, not_lt] at h3
    rcases h3 with h3 | h3
    · exact Or.inl ⟨h1, h3⟩
    · exact Or.inr ⟨h3, h2⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (le_of_eq ?_))
  have e : (1 : ℝ) + s - 1 = s := by ring
  rw [Real.volume_Ico, Real.volume_Ico, zero_sub, e, add_comm, ofReal_add_ofReal_neg]

theorem volume_Ico_sdiff_Ico_le' (s : ℝ) :
    volume (Ico (0 : ℝ) 1 \ Ico s (1 + s)) ≤ ENNReal.ofReal |s| := by
  have hsub : Ico (0 : ℝ) 1 \ Ico s (1 + s) ⊆ Ico 0 s ∪ Ico (1 + s) 1 := by
    rintro x ⟨⟨h1, h2⟩, h3⟩
    rw [mem_Ico, not_and_or, not_le, not_lt] at h3
    rcases h3 with h3 | h3
    · exact Or.inl ⟨h1, h3⟩
    · exact Or.inr ⟨h3, h2⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (le_of_eq ?_))
  have e : (1 : ℝ) - (1 + s) = -s := by ring
  rw [Real.volume_Ico, Real.volume_Ico, sub_zero, e, ofReal_add_ofReal_neg]

/-- The total variation distance between the uniform law on `[0, 1)` and its shift by `s` is at
most `|s|`. -/
theorem tvDist_map_add_unifIco_le (s : ℝ) :
    QuantumZipper.TV.tvDist ((unifIco 1).map fun v => v + s) (unifIco 1) ≤ ENNReal.ofReal |s| := by
  have hm : Measurable fun v : ℝ => v + s := measurable_add_const s
  have hshift : ∀ S : Set ℝ, MeasurableSet S →
      ((unifIco 1).map fun v => v + s) S = volume (S ∩ Ico s (1 + s)) := by
    intro S hS
    rw [Measure.map_apply hm hS, unifIco_one_eq, Measure.restrict_apply (hm hS)]
    have e : (fun v : ℝ => v + s) ⁻¹' S ∩ Ico 0 1 =
        (fun v : ℝ => v + s) ⁻¹' (S ∩ Ico s (1 + s)) := by
      ext v
      simp only [mem_inter_iff, mem_preimage, mem_Ico]
      constructor
      · rintro ⟨h, h1, h2⟩
        exact ⟨h, by linarith, by linarith⟩
      · rintro ⟨h, h1, h2⟩
        exact ⟨h, by linarith, by linarith⟩
    rw [e, measure_preimage_add_right]
  have hU : ∀ S : Set ℝ, MeasurableSet S → unifIco 1 S = volume (S ∩ Ico 0 1) := fun S hS => by
    rw [unifIco_one_eq, Measure.restrict_apply hS]
  refine iSup_le fun S => iSup_le fun hS => sup_le ?_ ?_
  · rw [hshift S hS, hU S hS, tsub_le_iff_left]
    exact (measure_inter_le_add_sdiff volume S _ _).trans
      (add_le_add le_rfl (volume_Ico_sdiff_Ico_le s))
  · rw [hshift S hS, hU S hS, tsub_le_iff_left]
    exact (measure_inter_le_add_sdiff volume S _ _).trans
      (add_le_add le_rfl (volume_Ico_sdiff_Ico_le' s))

/-- The uniform laws on `[A + c, 2A + c)` and `[A, 2A)` are at total variation distance at most
`min (1, |c| / A)`. -/
theorem tvDist_map_affine_unifIco_le {A : ℝ} (hA : 0 < A) (c : ℝ) :
    QuantumZipper.TV.tvDist ((unifIco 1).map fun v => A * (1 + v) + c)
      ((unifIco 1).map fun v => A * (1 + v)) ≤ min 1 (ENNReal.ofReal (|c| / A)) := by
  refine le_min QuantumZipper.TV.tvDist_le_one ?_
  have hf : Measurable fun x : ℝ => A * (1 + x) := by fun_prop
  have e : (unifIco 1).map (fun v => A * (1 + v) + c) =
      ((unifIco 1).map fun v => v + c / A).map fun x => A * (1 + x) := by
    rw [Measure.map_map hf (measurable_add_const _)]
    congr 1
    funext v
    have h : A * (c / A) = c := mul_div_cancel₀ c hA.ne'
    show A * (1 + v) + c = A * (1 + (v + c / A))
    linear_combination -h
  rw [e]
  refine (QuantumZipper.TV.tvDist_map_le hf).trans
    ((tvDist_map_add_unifIco_le (c / A)).trans_eq ?_)
  rw [abs_div, abs_of_pos hA]

/-! ### Mixtures over a uniform level -/

/-- **Decoupling a level.** Shifting the uniform level `A (1 + v)` by `g x` changes the law of
`F (x, A (1 + v) + g x)` by at most `E min (1, |g| / A)` in total variation. -/
theorem tvDist_map_prod_shift_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SFinite μ] {F : α × ℝ → β} (hF : Measurable F) {g : α → ℝ}
    (hg : Measurable g) {A : ℝ} (hA : 0 < A) :
    QuantumZipper.TV.tvDist ((μ.prod (unifIco 1)).map fun p => F (p.1, A * (1 + p.2) + g p.1))
        ((μ.prod (unifIco 1)).map fun p => F (p.1, A * (1 + p.2))) ≤
      ∫⁻ x, min 1 (ENNReal.ofReal (|g x| / A)) ∂μ := by
  have hG₁ : Measurable fun p : α × ℝ => F (p.1, A * (1 + p.2) + g p.1) :=
    hF.comp (f := fun p : α × ℝ => (p.1, A * (1 + p.2) + g p.1))
      (measurable_fst.prodMk ((measurable_const.mul (measurable_const.add measurable_snd)).add
        (hg.comp measurable_fst)))
  have hG₂ : Measurable fun p : α × ℝ => F (p.1, A * (1 + p.2)) :=
    hF.comp (f := fun p : α × ℝ => (p.1, A * (1 + p.2)))
      (measurable_fst.prodMk (measurable_const.mul (measurable_const.add measurable_snd)))
  have hsec₁ : ∀ (x : α) (S : Set β), MeasurableSet S →
      unifIco 1 (Prod.mk x ⁻¹' ((fun p : α × ℝ => F (p.1, A * (1 + p.2) + g p.1)) ⁻¹' S)) =
        ((unifIco 1).map fun v => F (x, A * (1 + v) + g x)) S := fun x S hS =>
    (Measure.map_apply (hG₁.comp measurable_prodMk_left :
      Measurable fun v => F (x, A * (1 + v) + g x)) hS).symm
  have hsec₂ : ∀ (x : α) (S : Set β), MeasurableSet S →
      unifIco 1 (Prod.mk x ⁻¹' ((fun p : α × ℝ => F (p.1, A * (1 + p.2))) ⁻¹' S)) =
        ((unifIco 1).map fun v => F (x, A * (1 + v))) S := fun x S hS =>
    (Measure.map_apply (hG₂.comp measurable_prodMk_left :
      Measurable fun v => F (x, A * (1 + v))) hS).symm
  have hpt : ∀ x, QuantumZipper.TV.tvDist ((unifIco 1).map fun v => F (x, A * (1 + v) + g x))
      ((unifIco 1).map fun v => F (x, A * (1 + v))) ≤ min 1 (ENNReal.ofReal (|g x| / A)) := by
    intro x
    have hFx : Measurable fun ℓ => F (x, ℓ) := hF.comp measurable_prodMk_left
    have e₁ : ((unifIco 1).map fun v => F (x, A * (1 + v) + g x)) =
        ((unifIco 1).map fun v => A * (1 + v) + g x).map fun ℓ => F (x, ℓ) :=
      (Measure.map_map hFx (by fun_prop)).symm
    have e₂ : ((unifIco 1).map fun v => F (x, A * (1 + v))) =
        ((unifIco 1).map fun v => A * (1 + v)).map fun ℓ => F (x, ℓ) :=
      (Measure.map_map hFx (by fun_prop)).symm
    rw [e₁, e₂]
    exact (QuantumZipper.TV.tvDist_map_le hFx).trans (tvDist_map_affine_unifIco_le hA (g x))
  refine iSup_le fun S => iSup_le fun hS => sup_le ?_ ?_
  · rw [tsub_le_iff_left, Measure.map_apply hG₁ hS, Measure.map_apply hG₂ hS,
      Measure.prod_apply (hG₁ hS), Measure.prod_apply (hG₂ hS)]
    refine le_trans (lintegral_mono fun x => ?_)
      (le_of_eq (lintegral_add_left (measurable_measure_prodMk_left (hG₂ hS)) _))
    have key := tsub_le_iff_left.1 ((QuantumZipper.TV.le_tvDist hS).trans (hpt x))
    rw [← hsec₁ x S hS, ← hsec₂ x S hS] at key
    exact key
  · rw [tsub_le_iff_left, Measure.map_apply hG₁ hS, Measure.map_apply hG₂ hS,
      Measure.prod_apply (hG₁ hS), Measure.prod_apply (hG₂ hS)]
    refine le_trans (lintegral_mono fun x => ?_)
      (le_of_eq (lintegral_add_left (measurable_measure_prodMk_left (hG₁ hS)) _))
    have key := tsub_le_iff_left.1 ((QuantumZipper.TV.le_tvDist' hS).trans (hpt x))
    rw [← hsec₁ x S hS, ← hsec₂ x S hS] at key
    exact key

/-- **Mixtures.** If almost every section `μ.map (H (·, v))` is within `c` of `κ` in total
variation, so is the mixture `(μ ⊗ ν).map H`. -/
theorem tvDist_map_prod_le_of_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {H : α × ℝ → β} (hH : Measurable H) (κ : Measure β) {c : ℝ≥0∞}
    (hc : ∀ᵐ v ∂ν, QuantumZipper.TV.tvDist (μ.map fun a => H (a, v)) κ ≤ c) :
    QuantumZipper.TV.tvDist ((μ.prod ν).map H) κ ≤ c := by
  have hsec : ∀ (v : ℝ) (S : Set β), MeasurableSet S →
      μ ((fun a => (a, v)) ⁻¹' (H ⁻¹' S)) = (μ.map fun a => H (a, v)) S := fun v S hS =>
    (Measure.map_apply (hH.comp measurable_prodMk_right : Measurable fun a => H (a, v)) hS).symm
  refine iSup_le fun S => iSup_le fun hS => sup_le ?_ ?_
  · rw [tsub_le_iff_left, Measure.map_apply hH hS, Measure.prod_apply_symm (hH hS)]
    calc ∫⁻ v, μ ((fun a => (a, v)) ⁻¹' (H ⁻¹' S)) ∂ν ≤ ∫⁻ _, (κ S + c) ∂ν := by
          refine lintegral_mono_ae (hc.mono fun v hv => ?_)
          have key := tsub_le_iff_left.1 ((QuantumZipper.TV.le_tvDist hS).trans hv)
          rw [← hsec v S hS] at key
          exact key
      _ = κ S + c := by rw [lintegral_const, measure_univ, mul_one]
  · rw [tsub_le_iff_left, Measure.map_apply hH hS, Measure.prod_apply_symm (hH hS)]
    calc κ S = ∫⁻ _, κ S ∂ν := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ v, (μ ((fun a => (a, v)) ⁻¹' (H ⁻¹' S)) + c) ∂ν := by
          refine lintegral_mono_ae (hc.mono fun v hv => ?_)
          have key := tsub_le_iff_left.1 ((QuantumZipper.TV.le_tvDist' hS).trans hv)
          rw [← hsec v S hS] at key
          exact key
      _ = ∫⁻ v, μ ((fun a => (a, v)) ⁻¹' (H ⁻¹' S)) ∂ν + c := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

/-- `E min (1, |g| / A) → 0` as `A → ∞` (dominated convergence). -/
theorem tendsto_lintegral_min_one_div {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {g : α → ℝ} (hg : Measurable g) :
    Tendsto (fun A : ℝ => ∫⁻ x, min 1 (ENNReal.ofReal (|g x| / A)) ∂μ) atTop (𝓝 0) := by
  have hlim : ∀ x, Tendsto (fun A : ℝ => min 1 (ENNReal.ofReal (|g x| / A))) atTop (𝓝 0) := by
    intro x
    have h1 : Tendsto (fun A : ℝ => |g x| / A) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 := ENNReal.tendsto_ofReal h1
    rw [ENNReal.ofReal_zero] at h2
    have h3 := (tendsto_const_nhds (x := (1 : ℝ≥0∞))).min h2
    rwa [min_eq_right zero_le_one] at h3
  have h := tendsto_lintegral_filter_of_dominated_convergence (μ := μ) (l := atTop)
    (F := fun (A : ℝ) (x : α) => min 1 (ENNReal.ofReal (|g x| / A))) (f := fun _ => 0)
    (fun _ => 1)
    (Eventually.of_forall fun A => measurable_const.min
      (ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp hg).div_const A)))
    (Eventually.of_forall fun A => Eventually.of_forall fun x => min_le_left _ _)
    (by simp only [lintegral_const, one_mul]; exact measure_ne_top μ univ)
    (Eventually.of_forall hlim)
  simpa using h

/-! ### Deterministic identities of fields -/

theorem ae_ne_zero_complex : ∀ᵐ z ∂(volume : Measure ℂ), z ≠ 0 :=
  compl_mem_ae_iff.2 (measure_singleton 0)

theorem ofFunC_congr_ae' {f f' : ℂ → ℝ} (h : f =ᵐ[volume] f') :
    CellScaling.ofFunC f = CellScaling.ofFunC f' :=
  MoTPort.ConeArea3.ofFunC_congr_ae h

theorem ofFunC_eq_zero {f : ℂ → ℝ} (hf : ¬ LocallyIntegrable f volume) :
    CellScaling.ofFunC f = 0 := by
  unfold CellScaling.ofFunC
  refine Distribution.ofFun_eq_zero fun h => hf ?_
  rwa [TopologicalSpace.Opens.coe_top, locallyIntegrableOn_univ] at h

/-- `(h + c)_ρ(w) = h_ρ(w) + c` for scale regular fields. -/
theorem circleAvg_addConst_of_scaleRegular {h : Field} (hh : ConeAreaCovariance.ScaleRegular h)
    {ρ : ℝ} (hρ : 0 < ρ) (w : ℂ) (c : ℝ) :
    LQGMetric.circleAvg (LQGMetric.addConst h c) ρ w = LQGMetric.circleAvg h ρ w + c := by
  have ht := ConeAreaCovariance.tendsto_mollAvgS_circleAvg_of_scaleRegular hh (mul_pos one_pos hρ)
    (((1 : ℝ) : ℂ) * w + 0)
  have e := LQGCoord.circleAvg_addConst_affineComp_of_tendsto (h := h) (ρ := ρ) (z := 0) (w := w)
    one_pos c ht
  rw [affineComp_one_zero] at e
  simpa using e

theorem scaleRegular_addConst {h : Field} (hh : ConeAreaCovariance.ScaleRegular h) (c : ℝ) :
    ConeAreaCovariance.ScaleRegular (LQGMetric.addConst h c) := by
  have := ConeAreaCovariance.scaleRegular_simField hh one_pos 0 c
  rwa [affineComp_one_zero] at this

theorem circPath_addConst {h : Field} (hh : ConeAreaCovariance.ScaleRegular h) (z : ℂ) (c : ℝ) :
    circPath (LQGMetric.addConst h c) z = circPath h z + ContinuousMap.const ℝ c := by
  ext t
  rw [circPath_apply (scaleRegular_addConst hh c), ContinuousMap.add_apply, circPath_apply hh,
    ContinuousMap.const_apply, circleAvg_addConst_of_scaleRegular hh (Real.exp_pos _)]

theorem measurable_circPath_zero : Measurable fun Y : Field => circPath Y 0 :=
  measurable_circPath.comp (f := fun Y : Field => (Y, (0 : ℂ)))
    (measurable_id.prodMk measurable_const)

theorem radialOf_circPath_ae {h : Field} (hh : ConeAreaCovariance.ScaleRegular h) :
    ConeScaling.radialOf (circPath h 0) =ᵐ[volume] CellScaling.radialAvg h := by
  filter_upwards [ae_ne_zero_complex] with z hz
  show ConeScaling.radialOf (circPath h 0) z = LQGMetric.circleAvg h ‖z‖ 0
  rw [ConeScaling.radialOf, circPath_apply hh, neg_neg, Real.exp_log (norm_pos_iff.2 hz)]

/-- A scale regular field is the field with its lateral part and its radial path at `0`. -/
theorem fieldOf_lateralPart_circPath {h : Field} (hh : ConeAreaCovariance.ScaleRegular h) :
    ConeScaling.fieldOf (CellScaling.lateralPart h) (circPath h 0) = h := by
  rw [ConeScaling.fieldOf, ofFunC_congr_ae' (radialOf_circPath_ae hh), CellScaling.lateralPart,
    sub_add_cancel]

/-- The lateral part does not see an additive constant. -/
theorem lateralPart_addConst {h : Field} (hh : ConeAreaCovariance.ScaleRegular h)
    (hli : LocallyIntegrable (CellScaling.radialAvg h) volume) (c : ℝ) :
    CellScaling.lateralPart (LQGMetric.addConst h c) = CellScaling.lateralPart h := by
  have hae : CellScaling.radialAvg (LQGMetric.addConst h c) =ᵐ[volume]
      fun z => CellScaling.radialAvg h z + c := by
    filter_upwards [ae_ne_zero_complex] with z hz
    exact circleAvg_addConst_of_scaleRegular hh (norm_pos_iff.2 hz) 0 c
  unfold CellScaling.lateralPart
  rw [ofFunC_congr_ae' hae, ← ConeScaling.addConst_ofFunC hli c]
  simp only [LQGMetric.addConst, LQGMetric.addFun, add_sub_add_right_eq_sub]

/-- Rerooting at `w` is rerooting at `0` the field translated by `w`. -/
theorem reroot_eq_reroot_lqgSimilarityField_one (γ : ℝ) {h : Field}
    (hh : ConeAreaCovariance.ScaleRegular h) (w : ℂ) :
    reroot γ h w = reroot γ (lqgSimilarityField γ 1 w h) 0 := by
  have hh' : ConeAreaCovariance.ScaleRegular (lqgSimilarityField γ 1 w h) :=
    ConeAreaCovariance.scaleRegular_simField hh one_pos w _
  have e : circPath (lqgSimilarityField γ 1 w h) 0 = circPath h w := by
    ext t
    rw [circPath_apply hh', circPath_apply hh,
      circleAvg_lqgSimilarityField γ hh one_pos w (Real.exp_pos _) 0]
    simp
  have he : embScale γ (lqgSimilarityField γ 1 w h) 0 = embScale γ h w := by
    unfold embScale
    rw [e]
  rw [reroot, reroot, he, lqgSimilarityField_comp_center γ one_pos (embScale_pos γ h w) w 0 h]
  simp

/-- The field `h(· + w) − h_1(w)` seen from `w`, normalized by its circle average on the unit
circle. -/
def transField (h : Field) (w : ℂ) : Field :=
  LQGMetric.addConst (LQGMetric.affineComp 1 w h) (-LQGMetric.circleAvg h 1 w)

theorem measurable_transField : Measurable fun p : Field × ℂ => transField p.1 p.2 :=
  MoTPort.NormMod.measurable_addConst_prod.comp
    (f := fun p : Field × ℂ => (LQGMetric.affineComp 1 p.2 p.1, -LQGMetric.circleAvg p.1 1 p.2))
    ((GMSCase.measurable_affineComp_center 1).prodMk (measurable_circleAvg_fixed_radius 1).neg)

/-- **Translation.** `h + c` rerooted at `w` is `h^w + (c + h_1(w))` rerooted at `0`. -/
theorem reroot_addConst_eq (γ : ℝ) {h : Field} (hh : ConeAreaCovariance.ScaleRegular h) (w : ℂ)
    (c : ℝ) :
    reroot γ (LQGMetric.addConst h c) w =
      reroot γ (LQGMetric.addConst (transField h w) (c + LQGMetric.circleAvg h 1 w)) 0 := by
  rw [reroot_eq_reroot_lqgSimilarityField_one γ (scaleRegular_addConst hh c) w]
  congr 1
  rw [transField, LQGMetric.GFFLaw.addConst_addConst, lqgSimilarityField,
    LQGMetric.GM.affineComp_addConst one_pos, Real.log_one, mul_zero,
    LQGMetric.GFFLaw.addConst_addConst]
  congr 1
  ring

/-- **The rerooted field in lateral/radial coordinates.** For a scale regular `h` with a locally
integrable radial profile, `h + c` rerooted at `0` has the lateral part of `h` dilated by the
embedding scale and the radial path `radShift Q 0 (ρ + c)`, `ρ` the radial path of `h` at `0`
(DMS, arXiv:1409.7055, Proposition 4.13 (i), in the coordinates of
`ConeScaling.coneRescaleField_fieldOf`). -/
theorem reroot_addConst_zero_eq_fieldOf (γ : ℝ) {h : Field}
    (hh : ConeAreaCovariance.ScaleRegular h)
    (hli : LocallyIntegrable (CellScaling.radialAvg h) volume) (c : ℝ) :
    reroot γ (LQGMetric.addConst h c) 0 = ConeScaling.fieldOf
      (LQGMetric.affineComp (Real.exp (ConeScaling.lastLevel (MatedCRTHarmonic.MatedCRT.lqgQ γ) 0
        (circPath h 0 + ContinuousMap.const ℝ c))) 0 (CellScaling.lateralPart h))
      (ConeScaling.radShift (MatedCRTHarmonic.MatedCRT.lqgQ γ) 0
        (circPath h 0 + ContinuousMap.const ℝ c)) := by
  have hg : ConeAreaCovariance.ScaleRegular (LQGMetric.addConst h c) := scaleRegular_addConst hh c
  have hrep := fieldOf_lateralPart_circPath hg
  have hli' : LocallyIntegrable
      (ConeScaling.radialOf (circPath (LQGMetric.addConst h c) 0)) volume := by
    refine (hli.add (locallyIntegrable_const c)).congr ?_
    filter_upwards [radialOf_circPath_ae hg, ae_ne_zero_complex] with z h1 hz
    rw [h1]
    exact (circleAvg_addConst_of_scaleRegular hh (norm_pos_iff.2 hz) 0 c).symm
  have h1 : reroot γ (LQGMetric.addConst h c) 0 = CellScaling.coneRescaleField γ
      (Real.exp (ConeScaling.lastLevel (CellScaling.lqgQ γ) (γ⁻¹ * Real.log 1)
        (circPath (LQGMetric.addConst h c) 0))) 1
      (ConeScaling.fieldOf (CellScaling.lateralPart (LQGMetric.addConst h c))
        (circPath (LQGMetric.addConst h c) 0)) := by
    rw [hrep, CellScaling.coneRescaleField, Real.log_one, mul_zero, sub_zero]
    rfl
  rw [h1, ConeScaling.coneRescaleField_fieldOf γ 1 _ hli', Real.log_one, mul_zero,
    circPath_addConst hh 0 c, lateralPart_addConst hh hli c]
  rfl

/-! ### Locality: the field on `B_r(0)` only reads the radial path on `[−T, ∞)` -/

theorem continuousOn_radialOf (w : C(ℝ, ℝ)) :
    ContinuousOn (ConeScaling.radialOf w) ({0} : Set ℂ)ᶜ := by
  intro z hz
  have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  exact (w.continuous.continuousAt.comp
    ((Real.continuousAt_log hz').comp continuous_norm.continuousAt).neg).continuousWithinAt

/-- Local integrability of a radial function only depends on the path near `+∞`. -/
theorem locallyIntegrable_radialOf_of_eqOn {w w' : C(ℝ, ℝ)} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ z : ℂ, ‖z‖ < ε → ConeScaling.radialOf w z = ConeScaling.radialOf w' z)
    (hw : LocallyIntegrable (ConeScaling.radialOf w) volume) :
    LocallyIntegrable (ConeScaling.radialOf w') volume := by
  intro x
  by_cases hx : ‖x‖ < ε
  · obtain ⟨s, hs, hint⟩ := (hw : ∀ y, IntegrableAtFilter _ (𝓝 y) volume) x
    have hE : MeasurableSet {z : ℂ | ‖z‖ < ε} := measurableSet_lt measurable_norm measurable_const
    refine ⟨s ∩ {z : ℂ | ‖z‖ < ε},
      inter_mem hs ((isOpen_lt continuous_norm continuous_const).mem_nhds hx), ?_⟩
    refine (hint.mono_set inter_subset_left).congr_fun_ae ?_
    exact ae_restrict_of_ae_restrict_of_subset inter_subset_right
      ((ae_restrict_iff' hE).2 (Eventually.of_forall fun z hz => h z hz))
  · have hx0 : x ∈ ({0} : Set ℂ)ᶜ := by
      intro h0
      rw [mem_singleton_iff] at h0
      rw [h0, norm_zero] at hx
      exact hx hε
    have hI := (continuousOn_radialOf w').integrableAt_nhdsWithin (μ := volume)
      (measurableSet_singleton 0).compl hx0
    rwa [isOpen_compl_singleton.nhdsWithin_eq hx0] at hI

theorem radialOf_freezePath_eq {T r : ℝ} (hT : 0 ≤ T) (hrT : Real.log r ≤ T) (w : C(ℝ, ℝ))
    {z : ℂ} (hz : ‖z‖ < r) :
    ConeScaling.radialOf (freezePath T w) z = ConeScaling.radialOf w z := by
  have hle : -T ≤ -Real.log ‖z‖ := by
    rcases eq_or_ne z 0 with rfl | hz0
    · simpa using hT
    · have := Real.log_lt_log (norm_pos_iff.2 hz0) hz
      linarith
  exact freezePath_apply_of_le w hle

/-- **Locality of the radial summand.** For `T ≥ max 0 (log r)`, the field with lateral part `l`
and radial path `w`, restricted to `B_r(0)`, does not change when `w` is frozen below `−T`. -/
theorem restrictTo_fieldOf_freezePath {r T : ℝ} (hr : 0 < r) (hT : 0 ≤ T)
    (hrT : Real.log r ≤ T) (l : Field) (w : C(ℝ, ℝ)) :
    LQGMetric.restrictTo (ballOpen r) (ConeScaling.fieldOf l (freezePath T w)) =
      LQGMetric.restrictTo (ballOpen r) (ConeScaling.fieldOf l w) := by
  have hEq : ∀ z : ℂ, ‖z‖ < r →
      ConeScaling.radialOf (freezePath T w) z = ConeScaling.radialOf w z :=
    fun z hz => radialOf_freezePath_eq hT hrT w hz
  by_cases hli : LocallyIntegrable (ConeScaling.radialOf w) volume
  · have hli' := locallyIntegrable_radialOf_of_eqOn hr (fun z hz => (hEq z hz).symm) hli
    refine GMSCase.restrictTo_add_ofFunC_congr hli' hli (ballOpen r) (fun z hz => ?_) l
    have hz' : z ∈ Metric.ball (0 : ℂ) r := hz
    exact hEq z (mem_ball_zero_iff.1 hz')
  · have hli' : ¬ LocallyIntegrable (ConeScaling.radialOf (freezePath T w)) volume :=
      fun h => hli (locallyIntegrable_radialOf_of_eqOn hr hEq h)
    unfold ConeScaling.fieldOf
    rw [ofFunC_eq_zero hli, ofFunC_eq_zero hli']

/-- The restriction to `B_r(0)` of the field with radial path `q.1` and lateral part `q.2`. -/
def restrictField (r : ℝ) (q : C(ℝ, ℝ) × Field) : LQGMetric.DistOn (ballOpen r) :=
  LQGMetric.restrictTo (ballOpen r) (ConeScaling.fieldOf q.2 q.1)

theorem measurable_restrictField (r : ℝ) : Measurable (restrictField r) :=
  (LQGMetric.measurable_restrictTo _).comp
    (ConeScaling.measurable_fieldOf.comp (f := fun q : C(ℝ, ℝ) × Field => (q.2, q.1))
      (measurable_snd.prodMk measurable_fst))

theorem restrictField_freezePath {r T : ℝ} (hr : 0 < r) (hT : 0 ≤ T) (hrT : Real.log r ≤ T)
    (w : C(ℝ, ℝ)) (l : Field) : restrictField r (freezePath T w, l) = restrictField r (w, l) :=
  restrictTo_fieldOf_freezePath hr hT hrT l w

/-- The path `q.1 + A (1 + q.2)`. -/
def levelPath (A : ℝ) (q : C(ℝ, ℝ) × ℝ) : C(ℝ, ℝ) := q.1 + ContinuousMap.const ℝ (A * (1 + q.2))

theorem measurable_levelPath (A : ℝ) : Measurable (levelPath A) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  show Measurable fun q : C(ℝ, ℝ) × ℝ => q.1 t + A * (1 + q.2)
  exact ((ContinuousMap.measurable_eval t).comp measurable_fst).add
    (measurable_const.mul (measurable_const.add measurable_snd))

theorem measurable_freeze_radShift_levelPath (γ T A : ℝ) :
    Measurable fun p : Field × ℝ => freezePath T (ConeScaling.radShift
      (MatedCRTHarmonic.MatedCRT.lqgQ γ) 0 (levelPath A (circPath p.1 0, p.2))) :=
  (measurable_freezePath T).comp ((ConeScaling.measurable_radShift
    (MatedCRTHarmonic.MatedCRT.lqgQ γ) 0).comp ((measurable_levelPath A).comp
      ((measurable_circPath_zero.comp measurable_fst).prodMk measurable_snd)))

theorem measurable_restrict_reroot_addConst (γ r : ℝ) {α : Type*} [MeasurableSpace α]
    {Y : α → Field} {c : α → ℝ} {z : α → ℂ} (hY : Measurable Y) (hc : Measurable c)
    (hz : Measurable z) :
    Measurable fun a =>
      LQGMetric.restrictTo (ballOpen r) (reroot γ (LQGMetric.addConst (Y a) (c a)) (z a)) :=
  (LQGMetric.measurable_restrictTo _).comp ((measurable_reroot γ).comp
    (f := fun a => (LQGMetric.addConst (Y a) (c a), z a))
    ((MoTPort.NormMod.measurable_addConst_prod.comp (f := fun a => (Y a, c a))
      (hY.prodMk hc)).prodMk hz))

/-! ### The normalized whole-plane GFF -/

section Normalized

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} {X₀' : Ω' → Field}

theorem isWholePlaneGFF_pin (hX : LQGMetric.IsWholePlaneGFF X₀' P') :
    LQGMetric.IsWholePlaneGFF
      (fun ω => LQGMetric.addConst (X₀' ω) (-LQGMetric.circleAvg (X₀' ω) 1 0)) P' :=
  hX.addConst (c := fun ω => -LQGMetric.circleAvg (X₀' ω) 1 0)
    ((LQGMetric.measurable_circleAvg_left 1 0).comp hX.measurable).neg

theorem isWholePlaneGFF_id_wpLaw (hX : LQGMetric.IsWholePlaneGFF X₀' P') :
    LQGMetric.IsWholePlaneGFF id (wpLaw P' X₀') :=
  LQGMetric.GM.isWholePlaneGFF_id_map (isWholePlaneGFF_pin hX)

theorem isProbabilityMeasure_wpLaw [IsProbabilityMeasure P'] :
    IsProbabilityMeasure (wpLaw P' X₀') := by
  unfold wpLaw
  infer_instance

/-- Under `wpLaw`, the field is almost surely scale regular, normalized by `X_1(0) = 0`, and has
a locally integrable radial profile. -/
theorem ae_wpLaw [IsProbabilityMeasure P'] (hX : LQGMetric.IsWholePlaneGFF X₀' P') :
    ∀ᵐ Y ∂(wpLaw P' X₀'), ConeAreaCovariance.ScaleRegular Y ∧ LQGMetric.circleAvg Y 1 0 = 0 ∧
      LocallyIntegrable (CellScaling.radialAvg Y) volume := by
  have := isProbabilityMeasure_wpLaw (P' := P') (X₀' := X₀')
  have hid := isWholePlaneGFF_id_wpLaw hX
  have h0 : ∀ᵐ Y ∂(wpLaw P' X₀'), LQGMetric.circleAvg Y 1 0 = 0 := by
    refine (ae_map_iff (isWholePlaneGFF_pin hX).measurable.aemeasurable ?_).2 ?_
    · exact measurableSet_eq_fun (LQGMetric.measurable_circleAvg_left 1 0) measurable_const
    · filter_upwards [ConeAreaCovariance.ae_scaleRegular_wp hX] with ω hω
      rw [circleAvg_addConst_of_scaleRegular hω one_pos, add_neg_cancel]
  filter_upwards [ConeAreaCovariance.ae_scaleRegular_wp hid, h0,
    MoTPort.ConeArea4.ae_radial_R2 hid] with Y h1 h2 h3
  obtain ⟨R, -, -, hRe, hRl⟩ := h3
  exact ⟨h1, h2, hRl.congr hRe.symm⟩

/-- The lateral part of the normalized field is the lateral part of `X₀'`. -/
theorem map_lateralPart_wpLaw [IsProbabilityMeasure P'] (hX : LQGMetric.IsWholePlaneGFF X₀' P') :
    (wpLaw P' X₀').map CellScaling.lateralPart =
      P'.map fun ω => CellScaling.lateralPart (X₀' ω) := by
  rw [wpLaw, Measure.map_map ConeScaling.measurable_lateralPart (isWholePlaneGFF_pin hX).measurable]
  refine Measure.map_congr ?_
  filter_upwards [ConeAreaCovariance.ae_scaleRegular_wp hX, MoTPort.ConeArea4.ae_radial_R2 hX]
    with ω h1 h2
  obtain ⟨R, -, -, hRe, hRl⟩ := h2
  exact lateralPart_addConst h1 (hRl.congr hRe.symm) _

end Normalized

/-- **Translation invariance** (`LQGMetric.CircleAvg.map_affine_sub_circleAvg` at radius `1`,
integrated over an independent uniform base point): `(X, u) ↦ X(· + w) − X_1(w)`, `w = boxPoint u`,
has the law of `X`. -/
theorem map_transField_eq {μ : Measure Field} [IsProbabilityMeasure μ]
    (hμ : LQGMetric.IsNormalizedWPGFF id μ) :
    (μ.prod unifSquareLaw).map (fun p => transField p.1 (boxPoint p.2)) = μ := by
  have hm : Measurable fun p : Field × (ℝ × ℝ) => transField p.1 (boxPoint p.2) :=
    measurable_transField.comp (f := fun p : Field × (ℝ × ℝ) => (p.1, boxPoint p.2))
      (measurable_fst.prodMk (measurable_boxPoint.comp measurable_snd))
  have hfix : ∀ w : ℂ, μ.map (fun Y => transField Y w) = μ := by
    intro w
    have h := LQGMetric.CircleAvg.map_affine_sub_circleAvg hμ one_pos w
    rw [Measure.map_id] at h
    exact h
  ext S hS
  rw [Measure.map_apply hm hS, Measure.prod_apply_symm (hm hS)]
  calc ∫⁻ u, μ ((fun Y => (Y, u)) ⁻¹'
        ((fun p : Field × (ℝ × ℝ) => transField p.1 (boxPoint p.2)) ⁻¹' S)) ∂unifSquareLaw
      = ∫⁻ _, μ S ∂unifSquareLaw := by
        refine lintegral_congr fun u => ?_
        have hmu : Measurable fun Y : Field => transField Y (boxPoint u) :=
          measurable_transField.comp (f := fun Y : Field => (Y, boxPoint u))
            (measurable_id.prodMk measurable_const)
        show μ ((fun Y : Field => transField Y (boxPoint u)) ⁻¹' S) = μ S
        rw [← Measure.map_apply hmu hS, hfix]
    _ = μ S := by rw [lintegral_const, measure_univ, mul_one]

/-! ### Step 1: translation and decoupling of the level -/

/-- **Decoupling of the level.** Rerooting `X + A (1 + v)` at the uniform point `w` has, up to
`E min (1, |X_1(w)| / A)` in total variation, the law of rerooting `X + A (1 + v)` at `0`. -/
theorem tvDist_approx_le (γ : ℝ) {μ : Measure Field} [IsProbabilityMeasure μ]
    (hsr : ∀ᵐ Y ∂μ, ConeAreaCovariance.ScaleRegular Y)
    (htr : (μ.prod unifSquareLaw).map (fun p => transField p.1 (boxPoint p.2)) = μ)
    {A : ℝ} (hA : 0 < A) (r : ℝ) :
    QuantumZipper.TV.tvDist
        ((μ.prod (unifSquareLaw.prod (unifIco 1))).map fun x =>
          LQGMetric.restrictTo (ballOpen r) (reroot γ (approxField A x) (boxPoint x.2.1)))
        ((μ.prod (unifIco 1)).map fun p =>
          LQGMetric.restrictTo (ballOpen r) (reroot γ (LQGMetric.addConst p.1 (A * (1 + p.2))) 0)) ≤
      ∫⁻ x, min 1 (ENNReal.ofReal (|LQGMetric.circleAvg x.1 1 (boxPoint x.2)| / A))
        ∂(μ.prod unifSquareLaw) := by
  have hF : Measurable fun q : (Field × (ℝ × ℝ)) × ℝ => LQGMetric.restrictTo (ballOpen r)
      (reroot γ (LQGMetric.addConst (transField q.1.1 (boxPoint q.1.2)) q.2) 0) :=
    measurable_restrict_reroot_addConst γ r
      (Y := fun q : (Field × (ℝ × ℝ)) × ℝ => transField q.1.1 (boxPoint q.1.2))
      (c := fun q => q.2) (z := fun _ => 0)
      (measurable_transField.comp (f := fun q : (Field × (ℝ × ℝ)) × ℝ => (q.1.1, boxPoint q.1.2))
        ((measurable_fst.comp measurable_fst).prodMk
          (measurable_boxPoint.comp (measurable_snd.comp measurable_fst))))
      measurable_snd measurable_const
  have hg : Measurable fun x : Field × (ℝ × ℝ) => LQGMetric.circleAvg x.1 1 (boxPoint x.2) :=
    (measurable_circleAvg_fixed_radius 1).comp (f := fun x : Field × (ℝ × ℝ) => (x.1, boxPoint x.2))
      (measurable_fst.prodMk (measurable_boxPoint.comp measurable_snd))
  have hsr2 : ∀ᵐ x ∂(μ.prod unifSquareLaw), ConeAreaCovariance.ScaleRegular x.1 :=
    Measure.quasiMeasurePreserving_fst.ae hsr
  have hsr3 : ∀ᵐ q ∂((μ.prod unifSquareLaw).prod (unifIco 1)),
      ConeAreaCovariance.ScaleRegular q.1.1 :=
    Measure.quasiMeasurePreserving_fst.ae hsr2
  have h1 : ((μ.prod (unifSquareLaw.prod (unifIco 1))).map fun x =>
        LQGMetric.restrictTo (ballOpen r) (reroot γ (approxField A x) (boxPoint x.2.1))) =
      ((μ.prod unifSquareLaw).prod (unifIco 1)).map fun q => LQGMetric.restrictTo (ballOpen r)
        (reroot γ (LQGMetric.addConst (transField q.1.1 (boxPoint q.1.2))
          (A * (1 + q.2) + LQGMetric.circleAvg q.1.1 1 (boxPoint q.1.2))) 0) := by
    have hFA : Measurable fun x : Field × (ℝ × ℝ) × ℝ =>
        LQGMetric.restrictTo (ballOpen r) (reroot γ (approxField A x) (boxPoint x.2.1)) :=
      measurable_restrict_reroot_addConst γ r (Y := fun x : Field × (ℝ × ℝ) × ℝ => x.1)
        (c := fun x => A * (1 + x.2.2)) (z := fun x => boxPoint x.2.1) measurable_fst
        (measurable_const.mul (measurable_const.add (measurable_snd.comp measurable_snd)))
        (measurable_boxPoint.comp (measurable_fst.comp measurable_snd))
    rw [← (measurePreserving_prodAssoc μ unifSquareLaw (unifIco 1)).map_eq,
      Measure.map_map hFA (MeasurableEquiv.measurable _)]
    refine Measure.map_congr ?_
    filter_upwards [hsr3] with q hq
    show LQGMetric.restrictTo (ballOpen r)
        (reroot γ (LQGMetric.addConst q.1.1 (A * (1 + q.2))) (boxPoint q.1.2)) = _
    rw [reroot_addConst_eq γ hq]
  have hΦ : Measurable fun p : Field × ℝ =>
      LQGMetric.restrictTo (ballOpen r) (reroot γ (LQGMetric.addConst p.1 (A * (1 + p.2))) 0) :=
    measurable_restrict_reroot_addConst γ r (Y := fun p : Field × ℝ => p.1)
      (c := fun p => A * (1 + p.2)) (z := fun _ => 0) measurable_fst
      (measurable_const.mul (measurable_const.add measurable_snd)) measurable_const
  have hτ : Measurable fun p : Field × (ℝ × ℝ) => transField p.1 (boxPoint p.2) :=
    measurable_transField.comp (f := fun p : Field × (ℝ × ℝ) => (p.1, boxPoint p.2))
      (measurable_fst.prodMk (measurable_boxPoint.comp measurable_snd))
  have h2 : ((μ.prod (unifIco 1)).map fun p =>
        LQGMetric.restrictTo (ballOpen r) (reroot γ (LQGMetric.addConst p.1 (A * (1 + p.2))) 0)) =
      ((μ.prod unifSquareLaw).prod (unifIco 1)).map fun q => LQGMetric.restrictTo (ballOpen r)
        (reroot γ (LQGMetric.addConst (transField q.1.1 (boxPoint q.1.2)) (A * (1 + q.2))) 0) := by
    have e : μ.prod (unifIco 1) = ((μ.prod unifSquareLaw).prod (unifIco 1)).map
        (Prod.map (fun p : Field × (ℝ × ℝ) => transField p.1 (boxPoint p.2)) id) := by
      rw [← Measure.map_prod_map (μ.prod unifSquareLaw) (unifIco 1) hτ measurable_id, htr,
        Measure.map_id]
    rw [e]
    exact Measure.map_map hΦ (hτ.prodMap measurable_id)
  rw [h1, h2]
  exact tvDist_map_prod_shift_le (μ.prod unifSquareLaw) hF hg hA

/-! ### Step 2: the radial-lateral split -/

/-- **The rerooted field with an independent level.** Rerooting `X + A (1 + v)` at `0`, `v`
uniform and independent of the normalized field `X`, and restricting to `B_r(0)` gives the law of
the field with the frozen radial path `radShift Q 0 (ρ + A (1 + v))` and an independent lateral
part with the law of the lateral part of `X`. Sources: the lateral part is independent of the radial
path jointly with `v` (`LatticeProb.LQG.IsWholePlaneGFF.indepFun_lateralPart_radialPath_prodMk`)
and its law is invariant under dilations (`ConeScaling.map_affineComp_lateralPart`); the radial-lateral
decomposition is DMS, arXiv:1409.7055, Lemma 4.9 and Definition 4.10 (p. 79). -/
theorem map_restrict_reroot_eq (γ : ℝ) {μ : Measure Field} [IsProbabilityMeasure μ]
    (hid : LQGMetric.IsWholePlaneGFF id μ)
    (hgood : ∀ᵐ Y ∂μ, ConeAreaCovariance.ScaleRegular Y ∧ LQGMetric.circleAvg Y 1 0 = 0 ∧
      LocallyIntegrable (CellScaling.radialAvg Y) volume)
    {r T : ℝ} (hr : 0 < r) (hT : 0 ≤ T) (hrT : Real.log r ≤ T) (A : ℝ) :
    ((μ.prod (unifIco 1)).map fun p =>
        LQGMetric.restrictTo (ballOpen r) (reroot γ (LQGMetric.addConst p.1 (A * (1 + p.2))) 0)) =
      ((((μ.prod (unifIco 1)).map fun p => freezePath T (ConeScaling.radShift
          (MatedCRTHarmonic.MatedCRT.lqgQ γ) 0 (levelPath A (circPath p.1 0, p.2)))).prod
        (μ.map CellScaling.lateralPart)).map (restrictField r)) := by
  have hN : Measurable fun p : Field × ℝ => (circPath p.1 0, p.2) :=
    (measurable_circPath_zero.comp measurable_fst).prodMk measurable_snd
  have hLm : Measurable fun p : Field × ℝ => CellScaling.lateralPart p.1 :=
    ConeScaling.measurable_lateralPart.comp measurable_fst
  have hR : Measurable fun q : C(ℝ, ℝ) × ℝ =>
      ConeScaling.radShift (MatedCRTHarmonic.MatedCRT.lqgQ γ) 0 (levelPath A q) :=
    (ConeScaling.measurable_radShift _ 0).comp (measurable_levelPath A)
  have hF : Measurable fun q : C(ℝ, ℝ) × ℝ =>
      freezePath T (ConeScaling.radShift (MatedCRTHarmonic.MatedCRT.lqgQ γ) 0 (levelPath A q)) :=
    (measurable_freezePath T).comp hR
  have hg1 : Measurable fun x : (C(ℝ, ℝ) × ℝ) × Field => LQGMetric.affineComp (Real.exp
      (ConeScaling.lastLevel (MatedCRTHarmonic.MatedCRT.lqgQ γ) 0 (levelPath A x.1))) 0 x.2 :=
    MoTPort.ConeMeas.measurable_affineComp_joint.comp
      (f := fun x : (C(ℝ, ℝ) × ℝ) × Field => (Real.exp (ConeScaling.lastLevel
        (MatedCRTHarmonic.MatedCRT.lqgQ γ) 0 (levelPath A x.1)), x.2))
      (((Real.measurable_exp.comp ((ConeScaling.measurable_lastLevel _ 0).comp
        (measurable_levelPath A))).comp measurable_fst).prodMk measurable_snd)
  have hK : Measurable fun x : (C(ℝ, ℝ) × ℝ) × Field => restrictField r
      (ConeScaling.radShift (MatedCRTHarmonic.MatedCRT.lqgQ γ) 0 (levelPath A x.1), x.2) :=
    (measurable_restrictField r).comp ((hR.comp measurable_fst).prodMk measurable_snd)
  have hW1 : Measurable fun x : (C(ℝ, ℝ) × ℝ) × Field => (x.1, LQGMetric.affineComp (Real.exp
      (ConeScaling.lastLevel (MatedCRTHarmonic.MatedCRT.lqgQ γ) 0 (levelPath A x.1))) 0 x.2) :=
    measurable_fst.prodMk hg1
  -- the rerooted field in lateral/radial coordinates
  have hgood2 : ∀ᵐ p ∂(μ.prod (unifIco 1)), ConeAreaCovariance.ScaleRegular p.1 ∧
      LQGMetric.circleAvg p.1 1 0 = 0 ∧ LocallyIntegrable (CellScaling.radialAvg p.1) volume :=
    Measure.quasiMeasurePreserving_fst.ae hgood
  have hpt : (fun p : Field × ℝ => LQGMetric.restrictTo (ballOpen r)
        (reroot γ (LQGMetric.addConst p.1 (A * (1 + p.2))) 0)) =ᵐ[μ.prod (unifIco 1)]
      fun p => restrictField r (ConeScaling.radShift (MatedCRTHarmonic.MatedCRT.lqgQ γ) 0
        (levelPath A (circPath p.1 0, p.2)), LQGMetric.affineComp (Real.exp (ConeScaling.lastLevel
          (MatedCRTHarmonic.MatedCRT.lqgQ γ) 0 (levelPath A (circPath p.1 0, p.2)))) 0
          (CellScaling.lateralPart p.1)) := by
    filter_upwards [hgood2] with p hp
    exact congrArg (LQGMetric.restrictTo (ballOpen r))
      (reroot_addConst_zero_eq_fieldOf γ hp.1 hp.2.2 _)
  -- the lateral part is independent of the radial path and the level
  have hfst : LQGMetric.IsWholePlaneGFF Prod.fst (μ.prod (unifIco 1)) :=
    LQGMetric.DFGPS.L217.isWholePlaneGFF_of_map_eq measurable_fst hid
      (by rw [Measure.map_fst_prod, measure_univ, one_smul, Measure.map_id])
  have hXZ : IndepFun Prod.fst Prod.snd (μ.prod (unifIco 1)) :=
    indepFun_prod (X := fun Y : Field => Y) (Y := fun v : ℝ => v) measurable_id measurable_id
  have hRad : ∀ t, (fun p : Field × ℝ => circPath p.1 0 t) =ᵐ[μ.prod (unifIco 1)]
      fun p => LQGMetric.circleAvg p.1 (Real.exp (-t)) 0 - LQGMetric.circleAvg p.1 1 0 := by
    intro t
    filter_upwards [hgood2] with p hp
    rw [circPath_apply hp.1, hp.2.1, sub_zero]
  have hind : IndepFun (fun p : Field × ℝ => (circPath p.1 0, p.2))
      (fun p => CellScaling.lateralPart p.1) (μ.prod (unifIco 1)) :=
    (LatticeProb.LQG.IsWholePlaneGFF.indepFun_lateralPart_radialPath_prodMk hfst
      measurable_circPath_zero hRad measurable_snd hXZ).symm
  have hLaw : (μ.prod (unifIco 1)).map (fun p => CellScaling.lateralPart p.1) =
      μ.map CellScaling.lateralPart := by
    rw [show (fun p : Field × ℝ => CellScaling.lateralPart p.1) =
        CellScaling.lateralPart ∘ Prod.fst from rfl,
      ← Measure.map_map ConeScaling.measurable_lateralPart measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hjoint : (μ.prod (unifIco 1)).map
        (fun p => ((circPath p.1 0, p.2), CellScaling.lateralPart p.1)) =
      ((μ.prod (unifIco 1)).map fun p => (circPath p.1 0, p.2)).prod
        (μ.map CellScaling.lateralPart) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hN.aemeasurable hLm.aemeasurable).1 hind, hLaw]
  -- the dilation of the lateral part does not change the joint law
  have hdep : (((μ.prod (unifIco 1)).map fun p => (circPath p.1 0, p.2)).prod
        (μ.map CellScaling.lateralPart)).map (fun x : (C(ℝ, ℝ) × ℝ) × Field => (x.1,
          LQGMetric.affineComp (Real.exp (ConeScaling.lastLevel
            (MatedCRTHarmonic.MatedCRT.lqgQ γ) 0 (levelPath A x.1))) 0 x.2)) =
      ((μ.prod (unifIco 1)).map fun p => (circPath p.1 0, p.2)).prod
        (μ.map CellScaling.lateralPart) := by
    refine QuantumZipper.F1.map_prod_mk_dep _ _ hg1 _ fun q => ?_
    exact (Measure.map_map (hg1.comp measurable_prodMk_left)
      ConeScaling.measurable_lateralPart).trans (ConeScaling.map_affineComp_lateralPart hid
        (r := Real.exp (ConeScaling.lastLevel (MatedCRTHarmonic.MatedCRT.lqgQ γ) 0 (levelPath A q)))
        (Real.exp_pos _))
  -- assembly, freezing the radial path below `−T`
  rw [Measure.map_congr hpt]
  calc _ = ((((μ.prod (unifIco 1)).map
          fun p => ((circPath p.1 0, p.2), CellScaling.lateralPart p.1)).map
          (fun x : (C(ℝ, ℝ) × ℝ) × Field => (x.1, LQGMetric.affineComp (Real.exp
            (ConeScaling.lastLevel (MatedCRTHarmonic.MatedCRT.lqgQ γ) 0 (levelPath A x.1))) 0
              x.2))).map
          fun x => restrictField r
            (ConeScaling.radShift (MatedCRTHarmonic.MatedCRT.lqgQ γ) 0 (levelPath A x.1), x.2)) :=
        (Measure.map_map (hK.comp hW1) (hN.prodMk hLm)).symm.trans
          (Measure.map_map hK hW1).symm
    _ = (((μ.prod (unifIco 1)).map fun p => (circPath p.1 0, p.2)).prod
          (μ.map CellScaling.lateralPart)).map fun x => restrictField r
            (ConeScaling.radShift (MatedCRTHarmonic.MatedCRT.lqgQ γ) 0 (levelPath A x.1), x.2) := by
        rw [hjoint, hdep]
    _ = ((((μ.prod (unifIco 1)).map fun p => (circPath p.1 0, p.2)).prod
          (μ.map CellScaling.lateralPart)).map (Prod.map (fun q => freezePath T
            (ConeScaling.radShift (MatedCRTHarmonic.MatedCRT.lqgQ γ) 0 (levelPath A q))) id)).map
          (restrictField r) := by
        rw [Measure.map_map (measurable_restrictField r) (hF.prodMap measurable_id)]
        congr 1
        funext x
        exact (restrictField_freezePath hr hT hrT _ _).symm
    _ = ((((μ.prod (unifIco 1)).map ((fun q => freezePath T
          (ConeScaling.radShift (MatedCRTHarmonic.MatedCRT.lqgQ γ) 0 (levelPath A q))) ∘
            fun p => (circPath p.1 0, p.2))).prod (μ.map CellScaling.lateralPart)).map
          (restrictField r)) := by
        rw [← Measure.map_prod_map ((μ.prod (unifIco 1)).map fun p => (circPath p.1 0, p.2))
          (μ.map CellScaling.lateralPart) hF measurable_id, Measure.map_id, Measure.map_map hF hN]

/-- **The cone on `B_r(0)`.** The circle-average embedding of the `0`-quantum cone restricted to
`B_r(0)` has the law of the field with the frozen cone radial path and an independent lateral part
with the law of the lateral part of `X₀'` (DMS, arXiv:1409.7055, Definition 4.10;
`IGLaw.coneField_eq_fieldOf_alpha`). -/
theorem map_restrict_zeroCone_eq (γ : ℝ) {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X₀' : Ω' → Field} (hX : LQGMetric.IsWholePlaneGFF X₀' P')
    {b b' : ℝ≥0 → Ω' → ℝ} {W : Ω' → C(ℝ, ℝ)} (hWm : Measurable W) (hXW : IndepFun X₀' W P')
    (hW : ∀ᵐ ω ∂P', ∀ t, W ω t = CellScaling.coneRadial γ 0 (fun s => b s ω) (fun s => b' s ω) t)
    {r T : ℝ} (hr : 0 < r) (hT : 0 ≤ T) (hrT : Real.log r ≤ T) :
    (P'.map (zeroConeFieldOf γ X₀' b b')).map (LQGMetric.restrictTo (ballOpen r)) =
      ((P'.map fun ω => freezePath T (W ω)).prod
        (P'.map fun ω => CellScaling.lateralPart (X₀' ω))).map (restrictField r) := by
  have hLm : Measurable fun ω => CellScaling.lateralPart (X₀' ω) :=
    ConeScaling.measurable_lateralPart.comp hX.measurable
  have hFW : Measurable fun ω => freezePath T (W ω) := (measurable_freezePath T).comp hWm
  have hhm : Measurable fun ω => ConeScaling.fieldOf (CellScaling.lateralPart (X₀' ω)) (W ω) :=
    ConeScaling.measurable_fieldOf.comp (hLm.prodMk hWm)
  have ehh : zeroConeFieldOf γ X₀' b b' =ᵐ[P']
      fun ω => ConeScaling.fieldOf (CellScaling.lateralPart (X₀' ω)) (W ω) := by
    filter_upwards [hW] with ω hω
    exact IGLaw.coneField_eq_fieldOf_alpha (b := fun t => b t ω) (b' := fun t => b' t ω) γ 0
      (X₀' ω) hω
  have hind : IndepFun (fun ω => freezePath T (W ω))
      (fun ω => CellScaling.lateralPart (X₀' ω)) P' :=
    hXW.symm.comp (measurable_freezePath T) ConeScaling.measurable_lateralPart
  rw [Measure.map_congr ehh, Measure.map_map (LQGMetric.measurable_restrictTo _) hhm,
    ← (indepFun_iff_map_prod_eq_prod_map_map hFW.aemeasurable hLm.aemeasurable).1 hind,
    Measure.map_map (measurable_restrictField r) (hFW.prodMk hLm)]
  congr 1
  funext ω
  exact (restrictField_freezePath hr hT hrT _ _).symm

/-! ### The local total-variation convergence -/

/-- **Local total variation of the field rerooted at a uniform point**
(the form used by Gwynne–Miller–Sheffield, arXiv:1705.11161, proof of Lemma A.4, pp. 38–39, which refers to the
proof of Duplantier–Miller–Sheffield, arXiv:1409.7055, Proposition 4.13 (ii), p. 80, a weak limit). Let `X`
be the whole-plane GFF `X₀'` normalized by `X_1(0) = 0`, `w` a uniform point of `[−1/4, 1/4)²`
and `v` uniform on `[0, 1)`, independent (`approxLaw`). For every `r > 0`, the law of
`X + A (1 + v)` rerooted at `w` in the circle-average embedding, restricted to `B_r(0)`, converges
in total variation as `A → ∞` to the law of the restriction to `B_r(0)` of the circle-average
embedding of the `0`-quantum cone. This argument uses the whole-plane field with a random level and
local total variation; it departs from the printed proof, which uses a zero-boundary GFF on a
domain.

Sources: translation invariance of the normalized field
(`LQGMetric.CircleAvg.map_affine_sub_circleAvg`); the radial-lateral decomposition and the
dilation invariance of the lateral part (`map_restrict_reroot_eq`; DMS Lemma 4.9 and Definition 4.10); the
radial path of the normalized field is a two-sided Brownian motion
(`GMCFacts.exists_radialProcess`); the convergence of the frozen radial paths, which uses
Williams' path decomposition (`tendsto_tvDist_freezePath_radShift`). -/
theorem tendsto_tvDist_restrict_reroot (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) {Ω' : Type}
    [MeasurableSpace Ω']
    (P' : Measure Ω') (X₀' : Ω' → Field) (b b' : ℝ≥0 → Ω' → ℝ)
    (hP : IsProbabilityMeasure P') (hX : LQGMetric.IsWholePlaneGFF X₀' P')
    (hb : IsBrownianReal b P') (hb' : IsBrownianReal b' P')
    (hXbb : IndepFun X₀' (fun ω => ((fun t => b t ω), (fun t => b' t ω))) P')
    (hbb' : IndepFun (fun ω t => b t ω) (fun ω t => b' t ω) P') {r : ℝ} (hr : 0 < r) :
    Tendsto (fun A : ℝ => QuantumZipper.TV.tvDist
        ((approxLaw P' X₀').map fun x =>
          LQGMetric.restrictTo (ballOpen r) (reroot γ (approxField A x) (boxPoint x.2.1)))
        ((P'.map (zeroConeFieldOf γ X₀' b b')).map (LQGMetric.restrictTo (ballOpen r))))
      atTop (𝓝 0) := by
  obtain ⟨T, hT, hrT⟩ : ∃ T : ℝ, 0 ≤ T ∧ Real.log r ≤ T :=
    ⟨max 0 (Real.log r), le_max_left _ _, le_max_right _ _⟩
  -- the normalized field
  have : IsProbabilityMeasure (wpLaw P' X₀') := isProbabilityMeasure_wpLaw
  have : IsProbabilityMeasure (approxLaw P' X₀') := by
    unfold approxLaw
    infer_instance
  have hid := isWholePlaneGFF_id_wpLaw hX
  have hgood := ae_wpLaw hX
  have htr := map_transField_eq ⟨hid, hgood.mono fun Y hY => hY.2.1⟩
  -- the radial path of the cone
  have hQ0 : (0 : ℝ) < CellScaling.lqgQ γ - 0 := by
    rw [sub_zero]
    exact LQGCoord.lqgQ_pos hγ.1
  have hη : IndepFun (fun _ : Ω' => ())
      (fun ω => (X₀' ω, ((fun t => b t ω), (fun t => b' t ω)))) P' :=
    indepFun_const_left () _
  obtain ⟨W, hWm, hXW, -, hW⟩ := IGLaw.exists_radialPath_alpha (α := 0) hQ0 hb hb' hXbb hη
  -- the radial path of the normalized field is a two-sided Brownian motion
  obtain ⟨ρ₀, -, hρ₀, hρ₀g, hρ₀0, hρ₀c⟩ := GMCFacts.exists_radialProcess hid
  have hρρ₀ : ∀ t, (fun Y : Field => ρ₀ Y t) =ᵐ[wpLaw P' X₀'] fun Y => circPath Y 0 t := by
    intro t
    filter_upwards [hρ₀ t, hgood] with Y h1 h2
    rw [circPath_apply h2.1]
    exact h1.trans (sub_eq_self.2 h2.2.1)
  have hM1a := tendsto_tvDist_freezePath_radShift hγ.1 measurable_circPath_zero
    (hρ₀g.congr hρρ₀) (fun t => (integral_congr_ae (hρρ₀ t)).symm.trans (hρ₀0 t))
    (fun s t => (LQGMetric.CircleAvg.covariance_congr_ae (hρρ₀ s) (hρρ₀ t)).symm.trans
      (hρ₀c s t)) hb hb' hbb' hWm hW T
  -- the level decoupling error
  have hgm : Measurable fun x : Field × (ℝ × ℝ) => LQGMetric.circleAvg x.1 1 (boxPoint x.2) :=
    (measurable_circleAvg_fixed_radius 1).comp (f := fun x : Field × (ℝ × ℝ) => (x.1, boxPoint x.2))
      (measurable_fst.prodMk (measurable_boxPoint.comp measurable_snd))
  have hδ := tendsto_lintegral_min_one_div ((wpLaw P' X₀').prod unifSquareLaw) hgm
  have hL := map_lateralPart_wpLaw hX
  have hlim := hδ.add hM1a
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
  have h1 := tvDist_approx_le γ (hgood.mono fun Y hY => hY.1) htr hA r
  have h2 : QuantumZipper.TV.tvDist (((wpLaw P' X₀').prod (unifIco 1)).map fun p =>
        LQGMetric.restrictTo (ballOpen r) (reroot γ (LQGMetric.addConst p.1 (A * (1 + p.2))) 0))
      ((P'.map (zeroConeFieldOf γ X₀' b b')).map (LQGMetric.restrictTo (ballOpen r))) ≤
      ⨆ ℓ' ∈ Ici A, QuantumZipper.TV.tvDist ((wpLaw P' X₀').map fun Y => freezePath T
          (ConeScaling.radShift (MatedCRTHarmonic.MatedCRT.lqgQ γ) 0
            (circPath Y 0 + ContinuousMap.const ℝ ℓ')))
        (P'.map fun ω => freezePath T (W ω)) := by
    rw [map_restrict_reroot_eq γ hid hgood hr hT hrT A,
      map_restrict_zeroCone_eq γ hX hWm hXW hW hr hT hrT, hL]
    refine (QuantumZipper.TV.tvDist_map_le (measurable_restrictField r)).trans
      (QuantumZipper.TV.tvDist_prod_right_le.trans ?_)
    refine tvDist_map_prod_le_of_ae _ _ (measurable_freeze_radShift_levelPath γ T A) _ ?_
    filter_upwards [LatticeProb.DyadicOffset.ae_mem_Ico_unifIco] with v hv
    exact le_iSup₂_of_le (A * (1 + v)) (le_mul_of_one_le_right hA.le (by linarith [hv.1])) le_rfl
  exact le_trans QuantumZipper.TV.tvDist_triangle (add_le_add h1 h2)

end MatedCRT.ZeroConeLaw
