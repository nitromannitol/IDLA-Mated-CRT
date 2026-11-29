import MatedCRT.FirstPass.Derived.LQGMeasureChartPerturb
import MatedCRT.FirstPass.Derived.SheffieldWangWindowContinuity
import LatticeProb.Bonanno.LQGMetric.Papers.DFGPS.L2_1Cont

/-!
# Measurability of the envelope densities of a distribution on a disc

For a distribution `g` on a disc, the smoothed field `(ε, z) ↦ ⟨g, f_ε(z - ·)⟩` is jointly continuous where the
mollifier discs `B̄_ε(z)` stay in a fixed compact subset of the disc (the translates and dilates are continuous into
the test functions supported there). Hence the supremum and the infimum over the scales `ε ∈ [a, b]` of
`exp(h̃_ε(z))`, which are suprema and infima over the rational scales, are measurable in `z` on a compact set.

* `MatedCRT.SheffieldWang.continuousOn_pairFun_mollScale_param`: joint continuity in `(log ε, z)`.
* `MatedCRT.SheffieldWang.aemeasurable_iSup_smoothDensity`, `aemeasurable_iInf_smoothDensity`: the densities of
  the upper and the lower envelope are almost everywhere measurable on a compact set.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal Pointwise

namespace MatedCRT.SheffieldWang

open LQGMeasureChart

/-- The pairing of a distribution with (the function of) a test function is its value. -/
theorem pairFun_testFunction' {V : TopologicalSpace.Opens ℂ} (g : LQGMetric.DistOn V)
    (φ : LQGMetric.TestOn V) : pairFun g ⇑φ = g φ := by
  have h : ContDiff ℝ (⊤ : ℕ∞) ⇑φ ∧ HasCompactSupport ⇑φ ∧ tsupport ⇑φ ⊆ V :=
    ⟨φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset⟩
  unfold pairFun
  exact (dite_eq_left h).trans rfl

/-- The kernel `w ↦ f_{e^t}(z - w)` with the parameter `(t, z)`, written with the smooth dependence on `t`. -/
def expScaleKer (f : ℂ → ℝ) (p : ℝ × ℂ) (w : ℂ) : ℝ :=
  ((Real.exp p.1) ^ 2)⁻¹ * f ((p.2 - w) * ((Real.exp (-p.1) : ℝ) : ℂ))

theorem expScaleKer_eq (f : ℂ → ℝ) (p : ℝ × ℂ) (w : ℂ) :
    expScaleKer f p w = mollScale f (Real.exp p.1) (p.2 - w) := by
  unfold expScaleKer mollScale
  congr 2
  rw [div_eq_mul_inv, Real.exp_neg, Complex.ofReal_inv]

theorem contDiff_expScaleKer {f : ℂ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (expScaleKer f)) := by
  unfold expScaleKer Function.uncurry
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun q : (ℝ × ℂ) × ℂ => Real.exp q.1.1 :=
    Real.contDiff_exp.comp (contDiff_fst.comp contDiff_fst)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) fun q : (ℝ × ℂ) × ℂ => ((Real.exp (-q.1.1) : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_fst.comp contDiff_fst).neg)
  have h3 : ContDiff ℝ (⊤ : ℕ∞) fun q : (ℝ × ℂ) × ℂ => q.1.2 - q.2 :=
    (contDiff_snd.comp contDiff_fst).sub contDiff_snd
  exact ((h1.pow 2).inv fun q => by positivity).mul (hf.comp (h3.mul h2))

/-- **Joint continuity of the smoothed field.** On a compact set `S` of parameters `(t, z)` such that the discs
`B̄_{e^t}(z)` lie in a fixed compact subset `K` of the open set `V`, the pairing `⟨g, f_{e^t}(z - ·)⟩` is
continuous. -/
theorem continuousOn_pairFun_mollScale_param {V : TopologicalSpace.Opens ℂ} {f : ℂ → ℝ} (hf : IsMollifier f)
    (g : LQGMetric.DistOn V) {S : Set (ℝ × ℂ)} (hS : IsCompact S) {K : Set ℂ} (hK : IsCompact K)
    (hKV : K ⊆ V) (hSK : ∀ p ∈ S, closedBall p.2 (Real.exp p.1) ⊆ K) :
    ContinuousOn (fun p : ℝ × ℂ => pairFun g fun w => mollScale f (Real.exp p.1) (p.2 - w)) S := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let Kc : TopologicalSpace.Compacts ℂ := ⟨K, hK⟩
  let Ψ : S → ℂ → ℝ := fun x => expScaleKer f x.1
  have hΨ : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (expScaleKer f)) := contDiff_expScaleKer hf.contDiff
  have hs : ∀ x : S, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Ψ x) := fun x =>
    hΨ.comp (contDiff_const.prodMk contDiff_id)
  have hKz : ∀ x : S, ∀ w ∉ (Kc : Set ℂ), Ψ x w = 0 := by
    intro x w hw
    show expScaleKer f x.1 w = 0
    rw [expScaleKer_eq]
    refine image_eq_zero_of_notMem_tsupport
      (f := fun w' => mollScale f (Real.exp x.1.1) (x.1.2 - w')) fun h => hw (hSK x.1 x.2 ?_)
    have := tsupport_mollScale_sub_subset hf (Real.exp_pos x.1.1) x.1.2 h
    exact ball_subset_closedBall this
  have hD : ∀ i : ℕ, Continuous fun p : S × ℂ => iteratedFDeriv ℝ i (Ψ p.1) p.2 := fun i =>
    (LQGMetric.DFGPS.continuous_iteratedFDeriv_snd_rc (Ψ := expScaleKer f) hΨ i).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hc := LQGMetric.continuous_testFamK Kc Ψ hs hKz hD
  let T : S → LQGMetric.TestOn V := fun x =>
    TestFunction.ofSupportedIn (show (Kc : Set ℂ) ⊆ V from hKV) (LQGMetric.testFamK Kc Ψ hs hKz x)
  have hTc : Continuous T := (TestFunction.continuous_ofSupportedIn _).comp hc
  have heq : ∀ x : S, (pairFun g fun w => mollScale f (Real.exp x.1.1) (x.1.2 - w)) = g (T x) := by
    intro x
    have : (fun w => mollScale f (Real.exp x.1.1) (x.1.2 - w)) = ⇑(T x) := by
      funext w
      show _ = expScaleKer f x.1 w
      rw [expScaleKer_eq]
    rw [this]
    exact pairFun_testFunction' g (T x)
  rw [continuousOn_iff_continuous_domRestrict]
  have h2 : Continuous fun x : S => pairFun g fun w => mollScale f (Real.exp x.1.1) (x.1.2 - w) := by
    simp_rw [heq]
    exact (map_continuous g).comp hTc
  exact h2

/-- **Continuity of the smooth exponent of a distribution on a disc**, in the scale on `[a, b]` for every centre of a
compact set `K₀`, and in the centre on `K₀` for every scale in `[a, b]`, when `B̄_b(z) ⊆ B(c, r)` for `z ∈ K₀`. -/
theorem smoothExponent_continuity {c : ℂ} {r : ℝ} {f : ℂ → ℝ} (hf : IsMollifier f) (γ : ℝ)
    (g : LQGMetric.DistOn (disc c r)) {K₀ : Set ℂ} (hK₀ : IsCompact K₀) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (hKb : ∀ z ∈ K₀, closedBall z b ⊆ ball c r) :
    (∀ z ∈ K₀, ContinuousOn (fun ε => smoothExponent γ f (pairFun g) ε z) (Icc a b)) ∧
      ∀ ε ∈ Icc a b, ContinuousOn (fun z => smoothExponent γ f (pairFun g) ε z) K₀ := by
  have hb : 0 < b := ha.trans hab
  set K : Set ℂ := K₀ + closedBall (0 : ℂ) b with hKdef
  have hK : IsCompact K := hK₀.add (isCompact_closedBall _ _)
  have hKV : K ⊆ ((disc c r : TopologicalSpace.Opens ℂ) : Set ℂ) := by
    rintro w ⟨z, hz, y, hy, rfl⟩
    refine hKb z hz ?_
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    simpa using hy
  set S : Set (ℝ × ℂ) := Icc (Real.log a) (Real.log b) ×ˢ K₀ with hS
  have hSc : IsCompact S := isCompact_Icc.prod hK₀
  have hH := continuousOn_pairFun_mollScale_param hf g hSc hK hKV (fun p hp => by
    rintro w hw
    refine ⟨p.2, hp.2, w - p.2, ?_, by ring⟩
    rw [mem_closedBall, dist_zero_right]
    have h1 : ‖w - p.2‖ ≤ Real.exp p.1 := by
      have := mem_closedBall.1 hw
      rwa [dist_eq_norm] at this
    have h2 : Real.exp p.1 ≤ b :=
      calc Real.exp p.1 ≤ Real.exp (Real.log b) := Real.exp_le_exp.2 hp.1.2
        _ = b := Real.exp_log hb
    exact h1.trans h2)
  have hmem : ∀ ε ∈ Icc a b, Real.log ε ∈ Icc (Real.log a) (Real.log b) := fun ε hε =>
    ⟨Real.log_le_log ha hε.1, Real.log_le_log (ha.trans_le hε.1) hε.2⟩
  have hpair : ∀ ε ∈ Icc a b, ∀ z : ℂ, (pairFun g fun w => mollScale f ε (z - w)) =
      pairFun g fun w => mollScale f (Real.exp (Real.log ε)) (z - w) := fun ε hε z => by
    rw [Real.exp_log (ha.trans_le hε.1)]
  refine ⟨fun z hz => ?_, fun ε hε => ?_⟩
  · have h1 : ContinuousOn (fun ε : ℝ => pairFun g fun w => mollScale f ε (z - w)) (Icc a b) := by
      have h2 : ContinuousOn (fun ε : ℝ => (Real.log ε, z)) (Icc a b) :=
        (Real.continuousOn_log.mono fun ε hε => (ha.trans_le hε.1).ne').prodMk continuousOn_const
      have := hH.comp h2 fun ε hε => ⟨hmem ε hε, hz⟩
      exact this.congr fun ε hε => hpair ε hε z
    unfold smoothExponent
    exact (continuousOn_const.mul h1).add (continuousOn_const.mul
      ((Real.continuousOn_log.mono fun ε hε => (ha.trans_le hε.1).ne').add continuousOn_const))
  · have h2 : ContinuousOn (fun z : ℂ => (Real.log ε, z)) K₀ :=
      continuousOn_const.prodMk continuousOn_id
    have h1 := hH.comp h2 fun z hz => ⟨hmem ε hε, hz⟩
    unfold smoothExponent
    exact (continuousOn_const.mul (h1.congr fun z _ => hpair ε hε z)).add continuousOn_const

/-- **The density of the upper envelope is measurable on a compact set.** -/
theorem aemeasurable_iSup_smoothDensity {c : ℂ} {r : ℝ} {f : ℂ → ℝ} (hf : IsMollifier f) (γ : ℝ)
    (g : LQGMetric.DistOn (disc c r)) {K₀ : Set ℂ} (hK₀ : IsCompact K₀) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (hKb : ∀ z ∈ K₀, closedBall z b ⊆ ball c r) :
    AEMeasurable (fun z => ⨆ ε ∈ Icc a b,
      ENNReal.ofReal (Real.exp (smoothExponent γ f (pairFun g) ε z))) (volume.restrict K₀) := by
  classical
  obtain ⟨h1, h2⟩ := smoothExponent_continuity hf γ g hK₀ ha hab hKb
  have e : ∀ z ∈ K₀, (⨆ ε ∈ Icc a b, ENNReal.ofReal (Real.exp (smoothExponent γ f (pairFun g) ε z))) =
      ⨆ q : ℚ, if (q : ℝ) ∈ Icc a b then
        ENNReal.ofReal (Real.exp (smoothExponent γ f (pairFun g) q z)) else 0 := by
    intro z hz
    rw [iSup_Icc_ofReal_exp_eq_iSup_rat hab (h1 z hz)]
    refine iSup_congr fun q => ?_
    rw [iSup_eq_if, bot_eq_zero]
  refine AEMeasurable.congr (f := fun z => ⨆ q : ℚ, if (q : ℝ) ∈ Icc a b then
    ENNReal.ofReal (Real.exp (smoothExponent γ f (pairFun g) q z)) else 0) ?_
    ((ae_restrict_iff' hK₀.measurableSet).2 (Filter.Eventually.of_forall fun z hz => (e z hz).symm))
  refine AEMeasurable.iSup fun q => ?_
  by_cases hq : (q : ℝ) ∈ Icc a b
  · simp only [hq, ↓reduceIte]
    exact ((Real.continuous_exp.comp_continuousOn (h2 q hq)).aemeasurable hK₀.measurableSet).ennreal_ofReal
  · simp only [hq, ↓reduceIte]
    exact aemeasurable_const

/-- **The density of the lower envelope is measurable on a compact set.** -/
theorem aemeasurable_iInf_smoothDensity {c : ℂ} {r : ℝ} {f : ℂ → ℝ} (hf : IsMollifier f) (γ : ℝ)
    (g : LQGMetric.DistOn (disc c r)) {K₀ : Set ℂ} (hK₀ : IsCompact K₀) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (hKb : ∀ z ∈ K₀, closedBall z b ⊆ ball c r) :
    AEMeasurable (fun z => ⨅ ε ∈ Icc a b,
      ENNReal.ofReal (Real.exp (smoothExponent γ f (pairFun g) ε z))) (volume.restrict K₀) := by
  classical
  obtain ⟨h1, h2⟩ := smoothExponent_continuity hf γ g hK₀ ha hab hKb
  have e : ∀ z ∈ K₀, (⨅ ε ∈ Icc a b, ENNReal.ofReal (Real.exp (smoothExponent γ f (pairFun g) ε z))) =
      ⨅ q : ℚ, if (q : ℝ) ∈ Icc a b then
        ENNReal.ofReal (Real.exp (smoothExponent γ f (pairFun g) q z)) else ⊤ := by
    intro z hz
    rw [iInf_Icc_ofReal_exp_eq_iInf_rat hab (h1 z hz)]
    refine iInf_congr fun q => ?_
    rw [iInf_eq_if]
  refine AEMeasurable.congr (f := fun z => ⨅ q : ℚ, if (q : ℝ) ∈ Icc a b then
    ENNReal.ofReal (Real.exp (smoothExponent γ f (pairFun g) q z)) else ⊤) ?_
    ((ae_restrict_iff' hK₀.measurableSet).2 (Filter.Eventually.of_forall fun z hz => (e z hz).symm))
  refine AEMeasurable.iInf fun q => ?_
  by_cases hq : (q : ℝ) ∈ Icc a b
  · simp only [hq, ↓reduceIte]
    exact ((Real.continuous_exp.comp_continuousOn (h2 q hq)).aemeasurable hK₀.measurableSet).ennreal_ofReal
  · simp only [hq, ↓reduceIte]
    exact aemeasurable_const

end MatedCRT.SheffieldWang
