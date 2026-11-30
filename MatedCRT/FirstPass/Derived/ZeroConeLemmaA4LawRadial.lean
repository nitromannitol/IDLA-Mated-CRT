import MatedCRT.FirstPass.Derived.GMS21Lemma33
import LatticeProb.LQG.MatedCRT.IGLaw.OConeZero
import LatticeProb.LQG.MatedCRT.GMCFacts.ConeRadialPath
import LatticeProb.LQG.MatedCRT.ConeScaling.RadialPath
import LatticeProb.LQG.MatedCRT.Frozen.MatedCRTLqgQ
import LatticeProb.LQG.RadialSplicesAndMarkedRooting.RadialSpliceGaussian

/-!
# The radial part of the field seen from a far level: convergence in total variation

Let `ρ` be a two-sided Brownian motion (a continuous centred Gaussian process with covariance
`radCov`) and let `W` be the radial path `t ↦ h_{e^{-t}}(0)` of the circle-average embedding of the
`0`-quantum cone. For `ℓ' > 0`, `radShift Q 0 (ρ + ℓ')` re-centres `ρ + ℓ'` at the last time `L`
with `ρ(−L) + ℓ' + Q L = 0`. This file proves that, after freezing the paths below `−T`, the law of
`radShift Q 0 (ρ + ℓ')` converges in total variation to the law of `W` as `ℓ' → ∞`, uniformly in
the levels above `ℓ`. Duplantier–Miller–Sheffield (arXiv:1409.7055, Proposition 4.13 (ii), p. 80) state a weak
limit, here with `α = 0`; the total-variation statement proved here is a separate result, used for the radial
paths in `ZeroConeLaw.tendsto_tvDist_restrict_reroot` (`ZeroConeLemmaA4LawTV`).

The proof is a coupling. `radShift Q 0 (w + ℓ') = radShift Q (−ℓ') w` (`radShift_add_const`). On
a space carrying the two Brownian motions `b, b'` of the cone, `ρ` has the law of the two-sided path
`ρ' = twoSided b b'` (`MatedCRTHarmonic.GMCFacts.map_eq_of_radCov`), and `W` has the law of
`radShift Q (−ℓ') W` (the radial part of DMS Proposition 4.13 (i),
`MatedCRTHarmonic.IGLaw.map_radShift_coneRadial_alpha`). The paths `ρ'` and `W` agree on
`[0, ∞)`, where both are `b`. When the path `s ↦ w(−s) + Q s` stays above `−ℓ'` on `[0, ∞)` and
`u ↦ w(u) − Q u` stays above `−ℓ'` on `[0, T]`, the frozen re-centred path only reads `w` on
`[0, ∞)` (`freezePath_radShift_freezePath_zero`). Both conditions hold with probability tending to
one as `ℓ' → ∞`.

## Main statements

* `ZeroConeLaw.freezePath`: the path frozen below `−T`, and its measurability
  `measurable_freezePath`.
* `ZeroConeLaw.tendsto_tvDist_freezePath_radShift`: the convergence in total variation.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MatedCRT.ZeroConeLaw

open MatedCRTHarmonic MatedCRTHarmonic.ConeScaling

/-! ### Frozen paths -/

/-- The path frozen below `−T`: `t ↦ w (max t (−T))`. It records `w` on `[−T, ∞)`. -/
def freezePath (T : ℝ) (w : C(ℝ, ℝ)) : C(ℝ, ℝ) := ⟨fun t => w (max t (-T)), by fun_prop⟩

@[simp] theorem freezePath_apply (T : ℝ) (w : C(ℝ, ℝ)) (t : ℝ) :
    freezePath T w t = w (max t (-T)) := rfl

theorem freezePath_apply_of_le {T t : ℝ} (w : C(ℝ, ℝ)) (ht : -T ≤ t) : freezePath T w t = w t := by
  rw [freezePath_apply, max_eq_left ht]

theorem measurable_freezePath (T : ℝ) : Measurable (freezePath T) :=
  ContinuousMap.measurable_iff_eval.2 fun t => ContinuousMap.measurable_eval (max t (-T))

/-! ### Deterministic identities -/

/-- Adding a constant `ℓ` to the path is re-centring at the level `−ℓ`. -/
theorem radShift_add_const (Q ℓ : ℝ) (w : C(ℝ, ℝ)) :
    radShift Q 0 (w + ContinuousMap.const ℝ ℓ) = radShift Q (-ℓ) w := by
  have hL : lastLevel Q 0 (w + ContinuousMap.const ℝ ℓ) = lastLevel Q (-ℓ) w := by
    unfold lastLevel
    congr 1
    ext s
    show (w + ContinuousMap.const ℝ ℓ) (-s) + Q * s = 0 ↔ w (-s) + Q * s = -ℓ
    rw [ContinuousMap.add_apply, ContinuousMap.const_apply]
    constructor <;> intro h <;> linarith
  ext t
  rw [radShift_apply, radShift_apply, hL, ContinuousMap.add_apply, ContinuousMap.const_apply]
  ring

/-- **Locality of the frozen re-centred path.** If `w(−s) + Q s ≥ −ℓ₀` for `s ≥ 0`,
`w(u) − Q u ≥ −ℓ₀` for `u ∈ [0, T]` and `w(u) − Q u` reaches `−ℓ < −ℓ₀` at some `u ≥ 0`, then the
last level `−ℓ` is attained before `−T`, and the frozen re-centred path only depends on `w` on
`[0, ∞)`. -/
theorem freezePath_radShift_freezePath_zero {Q T ℓ₀ ℓ : ℝ} (hQ : 0 ≤ Q) (hℓ : ℓ₀ < ℓ) {w : C(ℝ, ℝ)}
    (h₁ : ∀ s, 0 ≤ s → -ℓ₀ ≤ w (-s) + Q * s) (h₂ : ∀ u ∈ Icc 0 T, -ℓ₀ ≤ w u - Q * u)
    (h₃ : ∃ u, 0 ≤ u ∧ w u - Q * u ≤ -ℓ) :
    freezePath T (radShift Q (-ℓ) (freezePath 0 w)) = freezePath T (radShift Q (-ℓ) w) := by
  have hw0 : -ℓ₀ ≤ w 0 := by simpa using h₁ 0 le_rfl
  have hset : {s : ℝ | freezePath 0 w (-s) + Q * s = -ℓ} = {s : ℝ | w (-s) + Q * s = -ℓ} := by
    ext s
    show freezePath 0 w (-s) + Q * s = -ℓ ↔ w (-s) + Q * s = -ℓ
    rcases le_or_gt 0 s with hs | hs
    · rw [freezePath_apply, neg_zero, max_eq_right (by linarith : -s ≤ (0 : ℝ))]
      have h1 := h₁ s hs
      have h2 : 0 ≤ Q * s := mul_nonneg hQ hs
      constructor <;> intro h <;> exfalso <;> linarith
    · rw [freezePath_apply_of_le w (by linarith : -(0 : ℝ) ≤ -s)]
  have hL : lastLevel Q (-ℓ) (freezePath 0 w) = lastLevel Q (-ℓ) w := by
    unfold lastLevel
    rw [hset]
  have hLT : lastLevel Q (-ℓ) w ≤ -T := by
    obtain ⟨u₀, hu₀, hwu₀⟩ := h₃
    have hc : ContinuousOn (fun u => w u - Q * u) (Icc 0 u₀) := by fun_prop
    obtain ⟨u, -, hfu⟩ := intermediate_value_Icc' hu₀ hc
      (show -ℓ ∈ Icc (w u₀ - Q * u₀) (w 0 - Q * 0) from
        ⟨hwu₀, by rw [mul_zero, sub_zero]; linarith⟩)
    have hfu' : w u - Q * u = -ℓ := hfu
    unfold lastLevel
    refine csSup_le ⟨-u, ?_⟩ fun s hs => ?_
    · show w (-(-u)) + Q * (-u) = -ℓ
      rw [neg_neg]
      linarith
    · have hs' : w (-s) + Q * s = -ℓ := hs
      by_contra hsT
      rcases le_or_gt 0 s with h0 | h0
      · have := h₁ s h0
        linarith
      · have := h₂ (-s) ⟨by linarith, by linarith⟩
        have e : w (-s) - Q * -s = w (-s) + Q * s := by ring
        linarith
  ext t
  show radShift Q (-ℓ) (freezePath 0 w) (max t (-T)) = radShift Q (-ℓ) w (max t (-T))
  rw [radShift_apply, radShift_apply, hL, freezePath_apply_of_le]
  linarith [le_max_right t (-T)]

/-! ### The good events -/

/-- The paths `w` with `w(−s) + Q s ≥ −ℓ` for `s ≥ 0` and `w(u) − Q u ≥ −ℓ` for `u ∈ [0, T]`. -/
def radialGoodSet (Q T ℓ : ℝ) : Set C(ℝ, ℝ) :=
  {w | (∀ s, 0 ≤ s → -ℓ ≤ w (-s) + Q * s) ∧ ∀ u ∈ Icc 0 T, -ℓ ≤ w u - Q * u}

theorem mem_radialGoodSet {Q T ℓ : ℝ} {w : C(ℝ, ℝ)} :
    w ∈ radialGoodSet Q T ℓ ↔
      (∀ s, 0 ≤ s → -ℓ ≤ w (-s) + Q * s) ∧ ∀ u ∈ Icc 0 T, -ℓ ≤ w u - Q * u :=
  Iff.rfl

theorem radialGoodSet_mono (Q T : ℝ) {ℓ ℓ' : ℝ} (h : ℓ ≤ ℓ') :
    radialGoodSet Q T ℓ ⊆ radialGoodSet Q T ℓ' := by
  intro w hw
  rw [mem_radialGoodSet] at hw ⊢
  exact ⟨fun s hs => (neg_le_neg h).trans (hw.1 s hs), fun u hu => (neg_le_neg h).trans (hw.2 u hu)⟩

theorem isClosed_radialGoodSet (Q T ℓ : ℝ) : IsClosed (radialGoodSet Q T ℓ) := by
  have e : radialGoodSet Q T ℓ = (⋂ s ∈ Ici (0 : ℝ), {w : C(ℝ, ℝ) | -ℓ ≤ w (-s) + Q * s}) ∩
      ⋂ u ∈ Icc 0 T, {w : C(ℝ, ℝ) | -ℓ ≤ w u - Q * u} := by
    ext w
    simp only [mem_radialGoodSet, mem_inter_iff, mem_iInter, mem_Ici, mem_ofPred_eq]
  rw [e]
  exact (isClosed_biInter fun s _ => isClosed_le continuous_const
      ((continuous_eval_const (-s)).add continuous_const)).inter
    (isClosed_biInter fun u _ => isClosed_le continuous_const
      ((continuous_eval_const u).sub continuous_const))

/-- A continuous path with `w(−s) + Q s` bounded below on `[0, ∞)` lies in some
`radialGoodSet Q T ℓ`. -/
theorem exists_mem_radialGoodSet (Q T : ℝ) {w : C(ℝ, ℝ)} {M : ℝ}
    (hM : ∀ s, 0 ≤ s → -M ≤ w (-s) + Q * s) : ∃ ℓ, w ∈ radialGoodSet Q T ℓ := by
  obtain ⟨m, hm⟩ := (isCompact_Icc : IsCompact (Icc 0 T)).bddBelow_image
    (f := fun u => w u - Q * u) (by fun_prop : Continuous fun u => w u - Q * u).continuousOn
  refine ⟨max M (-m), mem_radialGoodSet.2 ⟨fun s hs => ?_, fun u hu => ?_⟩⟩
  · have := hM s hs
    have := le_max_left M (-m)
    linarith
  · have : m ≤ w u - Q * u := hm ⟨u, hu, rfl⟩
    have := le_max_right M (-m)
    linarith

/-- A good drift is bounded below on `[0, ∞)`. -/
theorem exists_forall_le_of_goodDrift {c : ℝ → ℝ} {μ : ℝ} (h : CellScaling.GoodDrift c μ) :
    ∃ M, ∀ s, 0 ≤ s → -M ≤ c s := by
  obtain ⟨U, hU⟩ := eventually_atTop.1 (h.tendsto_atTop.eventually_ge_atTop 0)
  obtain ⟨m, hm⟩ := (isCompact_Icc : IsCompact (Icc 0 U)).bddBelow_image h.cont.continuousOn
  refine ⟨max 0 (-m), fun s hs => ?_⟩
  rcases le_total U s with hUs | hsU
  · have := hU s hUs
    have := le_max_left 0 (-m)
    linarith
  · have : m ≤ c s := hm ⟨s, ⟨hs, hsU⟩, rfl⟩
    have := le_max_right 0 (-m)
    linarith

/-- If `w(−s) + Q s` is a.s. bounded below on `[0, ∞)`, the probability that `w` is not in
`radialGoodSet Q T ℓ` tends to `0` as `ℓ → ∞`. -/
theorem tendsto_measure_preimage_compl_radialGoodSet {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {w : Ω → C(ℝ, ℝ)} (hwm : Measurable w) (Q T : ℝ)
    (hw : ∀ᵐ ω ∂P, ∃ M, ∀ s, 0 ≤ s → -M ≤ w ω (-s) + Q * s) :
    Tendsto (fun ℓ : ℝ => P (w ⁻¹' (radialGoodSet Q T ℓ)ᶜ)) atTop (𝓝 0) := by
  have hanti : Antitone fun ℓ : ℝ => w ⁻¹' (radialGoodSet Q T ℓ)ᶜ := fun ℓ ℓ' h =>
    preimage_mono (compl_subset_compl.2 (radialGoodSet_mono Q T h))
  have h := tendsto_measure_iInter_atTop (μ := P)
    (fun ℓ => (hwm (isClosed_radialGoodSet Q T ℓ).measurableSet.compl).nullMeasurableSet) hanti
    ⟨0, measure_ne_top P _⟩
  have hgood : ∀ᵐ ω ∂P, ∃ ℓ, w ω ∈ radialGoodSet Q T ℓ :=
    hw.mono fun ω hω => exists_mem_radialGoodSet Q T hω.choose_spec
  have h0 : P (⋂ ℓ : ℝ, w ⁻¹' (radialGoodSet Q T ℓ)ᶜ) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hgood)
    rintro ⟨ℓ, hℓ⟩
    exact mem_iInter.1 hω ℓ hℓ
  rw [h0] at h
  exact h

/-! ### The convergence in total variation -/

/-- **The radial part of the field seen from a far level** (radial part of the weak limit of
Duplantier–Miller–Sheffield, arXiv:1409.7055, Proposition 4.13 (ii), p. 80, with `α = 0`; the statement here
is in total-variation form). Let `ρ` be a
two-sided Brownian motion and `W` the radial path of the `0`-quantum cone built from independent
Brownian motions `b, b'`. Then the law of `radShift Q 0 (ρ + ℓ')`, frozen below `−T`, converges in
total variation to the law of `W`, frozen below `−T`, as `ℓ' → ∞`, uniformly in the levels `ℓ' ≥ ℓ`.

Sources: the law of `W` is invariant under the re-centring at every level (the radial part of DMS
Proposition 4.13 (i), `MatedCRTHarmonic.IGLaw.map_radShift_coneRadial_alpha`). It is derived in LP
from the wedge translation invariance `QuantumZipper.Wire5.wedge_translation_uncond`, which combines
the strong Markov property of Brownian motion (`QuantumZipper.WedgeTrans.wedge_translation`) with
Williams' path decomposition of Brownian motion with drift (Williams (1974); Rogers–Pitman (1981),
Thm 1; `QuantumZipper.Williams.williamsDriftDecomposition_holds`). The law of `ρ` is the law of the
two-sided path of two independent Brownian motions (`MatedCRTHarmonic.GMCFacts.map_eq_of_radCov`,
`LatticeProb.LQG.twoSided_preBrownian_gaussian`). The coupling bound is
`MatedCRT.tvDist_map_le_measure_ne`. -/
theorem tendsto_tvDist_freezePath_radShift {γ : ℝ} (hγ : 0 < γ) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ρ : Ω → C(ℝ, ℝ)} (hρm : Measurable ρ)
    (hρg : IsGaussianProcess (fun t ω => ρ ω t) P) (hρ0 : ∀ t, ∫ ω, ρ ω t ∂P = 0)
    (hρc : ∀ s t, cov[fun ω => ρ ω s, fun ω => ρ ω t; P] = MatedCRTHarmonic.GMCFacts.radCov s t)
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {b b' : ℝ≥0 → Ω' → ℝ}
    (hb : IsBrownianReal b P') (hb' : IsBrownianReal b' P')
    (hbb' : IndepFun (QuantumZipper.pathOf b) (QuantumZipper.pathOf b') P')
    {W : Ω' → C(ℝ, ℝ)} (hWm : Measurable W)
    (hW : ∀ᵐ ω ∂P', ∀ t, W ω t =
      MatedCRTHarmonic.CellScaling.coneRadial γ 0 (fun s => b s ω) (fun s => b' s ω) t)
    (T : ℝ) :
    Tendsto (fun ℓ : ℝ => ⨆ ℓ' ∈ Ici ℓ, QuantumZipper.TV.tvDist
        (P.map fun ω => freezePath T
          (MatedCRTHarmonic.ConeScaling.radShift (MatedCRTHarmonic.MatedCRT.lqgQ γ) 0
            (ρ ω + ContinuousMap.const ℝ ℓ')))
        (P'.map fun ω => freezePath T (W ω))) atTop (𝓝 0) := by
  have hQe : MatedCRTHarmonic.MatedCRT.lqgQ γ = CellScaling.lqgQ γ := rfl
  rw [hQe]
  set Q := CellScaling.lqgQ γ with hQdef
  have hQ : 0 < Q := by rw [hQdef, CellScaling.lqgQ]; positivity
  have hQ0 : 0 < CellScaling.lqgQ γ - 0 := by rw [sub_zero]; exact hQ
  -- step 1: the two-sided path of continuous versions of `b, b'` has the law of `ρ`
  obtain ⟨Bc, hBcm, hBc⟩ := ConeScaling.exists_continuousMap_version hb
  obtain ⟨Bc', hBc'm, hBc'⟩ := ConeScaling.exists_continuousMap_version hb'
  have hBp : IsPreBrownianReal (fun t ω => Bc ω t) P' :=
    hb.toIsPreBrownianReal.congr fun t => hBc.mono fun ω h => (h t).symm
  have hB'p : IsPreBrownianReal (fun t ω => Bc' ω t) P' :=
    hb'.toIsPreBrownianReal.congr fun t => hBc'.mono fun ω h => (h t).symm
  have hind : IndepFun (fun ω t => Bc ω t) (fun ω t => Bc' ω t) P' := by
    refine hbb'.congr ?_ ?_
    · filter_upwards [hBc] with ω h
      funext t
      exact (h t).symm
    · filter_upwards [hBc'] with ω h
      funext t
      exact (h t).symm
  set ρ' : Ω' → C(ℝ, ℝ) := fun ω => GMCFacts.twoSided (Bc ω) (Bc' ω) with hρ'def
  have hρ'm : Measurable ρ' := GMCFacts.measurable_twoSided.comp (hBcm.prodMk hBc'm)
  have hlaw : P.map ρ = P'.map ρ' := by
    obtain ⟨hg, h0, hc⟩ := LatticeProb.LQG.twoSided_preBrownian_gaussian hBp hB'p hind
    exact GMCFacts.map_eq_of_radCov hρm hρ'm hρg hg hρ0 h0 hρc hc
  -- step 2: both laws as images of `ρ'` and `W` under the same map
  have hA : ∀ ℓ' : ℝ, Measurable fun w : C(ℝ, ℝ) => freezePath T (radShift Q (-ℓ') w) :=
    fun ℓ' => (measurable_freezePath T).comp (measurable_radShift Q (-ℓ'))
  have hμ : ∀ ℓ' : ℝ,
      P.map (fun ω => freezePath T (radShift Q 0 (ρ ω + ContinuousMap.const ℝ ℓ'))) =
      P'.map (fun ω => freezePath T (radShift Q (-ℓ') (ρ' ω))) := by
    intro ℓ'
    simp_rw [radShift_add_const]
    calc P.map (fun ω => freezePath T (radShift Q (-ℓ') (ρ ω)))
        = (P.map ρ).map (fun w => freezePath T (radShift Q (-ℓ') w)) :=
          (Measure.map_map (hA ℓ') hρm).symm
      _ = (P'.map ρ').map (fun w => freezePath T (radShift Q (-ℓ') w)) := by rw [hlaw]
      _ = P'.map (fun ω => freezePath T (radShift Q (-ℓ') (ρ' ω))) := Measure.map_map (hA ℓ') hρ'm
  have hν : ∀ ℓ' : ℝ, P'.map (fun ω => freezePath T (W ω)) =
      P'.map (fun ω => freezePath T (radShift Q (-ℓ') (W ω))) := by
    intro ℓ'
    have hr : P'.map (fun ω => radShift Q (-ℓ') (W ω)) = P'.map W :=
      IGLaw.map_radShift_coneRadial_alpha (γ := γ) (α := 0) hQ hb hb' hbb' hWm hW (-ℓ')
    calc P'.map (fun ω => freezePath T (W ω)) = (P'.map W).map (freezePath T) :=
          (Measure.map_map (measurable_freezePath T) hWm).symm
      _ = (P'.map fun ω => radShift Q (-ℓ') (W ω)).map (freezePath T) := by rw [hr]
      _ = P'.map (fun ω => freezePath T (radShift Q (-ℓ') (W ω))) :=
          Measure.map_map (measurable_freezePath T) ((measurable_radShift Q (-ℓ')).comp hWm)
  -- step 3: the paths `ρ'` and `W` agree on `[0, ∞)`, and `b(u) − Q u` reaches every negative level
  have hG : ∀ᵐ ω ∂P', freezePath 0 (ρ' ω) = freezePath 0 (W ω) ∧
      ∀ c : ℝ, ∃ u, 0 ≤ u ∧ W ω u - Q * u ≤ -c := by
    filter_upwards [hBc, hBc', hb.eval_zero_ae_eq_zero, hW,
      CellScaling.ae_goodDrift hb.neg hQ0] with ω h1 h2 h3 h4 h5
    refine ⟨?_, fun c => ?_⟩
    · ext t
      show GMCFacts.twoSided (Bc ω) (Bc' ω) (max t (-0)) = W ω (max t (-0))
      rw [neg_zero, h4, GMCFacts.coneRadial_of_nonneg _ _ _ _ (le_max_right t 0),
        GMCFacts.twoSided_apply, Real.toNNReal_of_nonpos (neg_nonpos.2 (le_max_right t 0)),
        h1, h1, h3]
      simp
    · obtain ⟨u, hu1, hu0⟩ :=
        ((tendsto_atTop.1 h5.tendsto_atTop c).and (eventually_ge_atTop 0)).exists
      refine ⟨u, hu0, ?_⟩
      rw [h4, GMCFacts.coneRadial_of_nonneg _ _ _ _ hu0]
      show b u.toNNReal ω + 0 * u - Q * u ≤ -c
      simp only [CellScaling.coneDrift, Pi.neg_apply, sub_zero, ← hQdef] at hu1
      linarith
  -- step 4: the bounds below on the negative half-lines
  have hρ'b : ∀ᵐ ω ∂P', ∃ M, ∀ s, 0 ≤ s → -M ≤ ρ' ω (-s) + Q * s := by
    filter_upwards [hBc', hb'.eval_zero_ae_eq_zero, CellScaling.ae_goodDrift hb' hQ0]
      with ω h2 h3 h6
    obtain ⟨M, hM⟩ := exists_forall_le_of_goodDrift h6
    refine ⟨M, fun s hs => ?_⟩
    have e : ρ' ω (-s) + Q * s = CellScaling.coneDrift γ 0 (fun t => b' t ω) s := by
      show GMCFacts.twoSided (Bc ω) (Bc' ω) (-s) + Q * s = _
      rw [GMCFacts.twoSided_apply, Real.toNNReal_of_nonpos (neg_nonpos.2 hs), neg_neg, h2, h2, h3]
      simp only [CellScaling.coneDrift, sub_zero, ← hQdef]
      ring
    rw [e]
    exact hM s hs
  have hWb : ∀ᵐ ω ∂P', ∃ M, ∀ s, 0 ≤ s → -M ≤ W ω (-s) + Q * s := by
    filter_upwards [hW, hb.eval_zero_ae_eq_zero, CellScaling.ae_goodDrift hb' hQ0] with ω h4 h3 h6
    refine ⟨0, fun s hs => ?_⟩
    rcases hs.eq_or_lt with h | h
    · subst h
      rw [neg_zero, mul_zero, add_zero, h4, GMCFacts.coneRadial_of_nonneg _ _ _ _ le_rfl]
      simp [h3]
    · have e : W ω (-s) + Q * s =
          CellScaling.coneLogRadial γ 0 (fun t => b t ω) (fun t => b' t ω) s := by
        rw [h4, hQdef]
        rfl
      rw [e, CellScaling.coneLogRadial_of_pos _ _ _ _ h, neg_zero]
      exact (h6.pos_of_lastZeroR_lt (by linarith [h6.lastZeroR_nonneg])).le
  -- step 5: the coupling bound, uniformly in the levels `ℓ' ≥ ℓ`
  have hbound : ∀ ℓ ℓ' : ℝ, ℓ ≤ ℓ' → QuantumZipper.TV.tvDist
      (P.map fun ω => freezePath T (radShift Q 0 (ρ ω + ContinuousMap.const ℝ ℓ')))
      (P'.map fun ω => freezePath T (W ω)) ≤
      P' (ρ' ⁻¹' (radialGoodSet Q T (ℓ - 1))ᶜ) + P' (W ⁻¹' (radialGoodSet Q T (ℓ - 1))ᶜ) := by
    intro ℓ ℓ' hℓ'
    rw [hμ ℓ', hν ℓ']
    refine (tvDist_map_le_measure_ne P' ((hA ℓ').comp hρ'm).aemeasurable
      ((hA ℓ').comp hWm).aemeasurable).trans ?_
    set N : Set Ω' := {ω | ¬ (freezePath 0 (ρ' ω) = freezePath 0 (W ω) ∧
      ∀ c : ℝ, ∃ u, 0 ≤ u ∧ W ω u - Q * u ≤ -c)} with hNdef
    have hN : P' N = 0 := ae_iff.1 hG
    have hsub :
        {ω | freezePath T (radShift Q (-ℓ') (ρ' ω)) ≠ freezePath T (radShift Q (-ℓ') (W ω))} ⊆
        (ρ' ⁻¹' (radialGoodSet Q T (ℓ - 1))ᶜ ∪ W ⁻¹' (radialGoodSet Q T (ℓ - 1))ᶜ) ∪ N := by
      intro ω hne
      by_contra hc
      simp only [mem_union, mem_preimage, mem_compl_iff, not_or, not_not, hNdef,
        mem_ofPred_eq] at hc
      obtain ⟨⟨hρG, hWG⟩, hfp, hhit⟩ := hc
      rw [mem_radialGoodSet] at hρG hWG
      apply hne
      have hlt : ℓ - 1 < ℓ' := by linarith
      obtain ⟨u, hu0, hu⟩ := hhit ℓ'
      have hu' : ρ' ω u - Q * u ≤ -ℓ' := by
        have h0u : -(0 : ℝ) ≤ u := by rw [neg_zero]; exact hu0
        have := DFunLike.congr_fun hfp u
        rw [freezePath_apply_of_le _ h0u, freezePath_apply_of_le _ h0u] at this
        rw [this]
        exact hu
      rw [← freezePath_radShift_freezePath_zero hQ.le hlt hρG.1 hρG.2 ⟨u, hu0, hu'⟩, hfp,
        freezePath_radShift_freezePath_zero hQ.le hlt hWG.1 hWG.2 ⟨u, hu0, hu⟩]
    calc P' {ω | freezePath T (radShift Q (-ℓ') (ρ' ω)) ≠ freezePath T (radShift Q (-ℓ') (W ω))}
        ≤ P' ((ρ' ⁻¹' (radialGoodSet Q T (ℓ - 1))ᶜ ∪ W ⁻¹' (radialGoodSet Q T (ℓ - 1))ᶜ) ∪ N) :=
          measure_mono hsub
      _ ≤ P' (ρ' ⁻¹' (radialGoodSet Q T (ℓ - 1))ᶜ ∪ W ⁻¹' (radialGoodSet Q T (ℓ - 1))ᶜ) + P' N :=
          measure_union_le _ _
      _ = P' (ρ' ⁻¹' (radialGoodSet Q T (ℓ - 1))ᶜ ∪ W ⁻¹' (radialGoodSet Q T (ℓ - 1))ᶜ) := by
          rw [hN, add_zero]
      _ ≤ _ := measure_union_le _ _
  -- step 6: the bound tends to `0`
  have h1 := tendsto_measure_preimage_compl_radialGoodSet hρ'm Q T hρ'b
  have h2 := tendsto_measure_preimage_compl_radialGoodSet hWm Q T hWb
  have hsub1 : Tendsto (fun ℓ : ℝ => ℓ - 1) atTop atTop :=
    tendsto_atTop_atTop.2 fun x => ⟨x + 1, fun y hy => by linarith⟩
  have hε := (h1.add h2).comp hsub1
  rw [add_zero] at hε
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε (fun _ => zero_le)
    fun ℓ => iSup₂_le fun ℓ' hℓ' => hbound ℓ ℓ' hℓ'

end MatedCRT.ZeroConeLaw
