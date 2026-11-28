import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4Existence

/-!
# The area measure of the `0`-quantum cone has no atom at the origin

For `X₀'` a whole-plane GFF and `b`, `b'` independent standard Brownian motions independent of it,
the area approximations `lqgAreaApprox γ h` of the circle-average embedding `h` of the `0`-quantum
cone are, almost surely, uniformly small on small balls around `0` (the tightness at `0` of the
construction of the cone area, `γ < 2`, `0 < Q`). A vague limit `ν` of measures which are eventually
of mass at most `ε` on a ball `B(0, δ)` satisfies `ν {0} ≤ ε`: the plateau function equal to `1` at
`0` and supported in `B(0, δ)` has `ν`-integral at most `ε` as the limit of its integrals against
the approximations. Hence `ν {0} = 0`.

## Main statements

* `ZeroConeNoAtom.measure_singleton_zero_of_tight`: a vague limit of measures which are tight at `0`
  has no atom at `0`.
* `zeroConeNoAtomAtOrigin_holds`: `ZeroConeNoAtomAtOrigin γ hγ`.
-/

set_option autoImplicit false

noncomputable section

namespace MatedCRT

open MeasureTheory ProbabilityTheory Set Filter Topology ReflectedGMS.GMS MatedCRTHarmonic
open MatedCRTHarmonic.MatedCRT MatedCRTHarmonic.GMS4b
open scoped NNReal ENNReal

namespace ZeroConeNoAtom

/-- **A vague limit of measures which are tight at `0` has no atom at `0`.** If the measures `νs k`
give mass at most `ε` to a ball `B(0, δ)` for large `k`, for every `ε > 0` and some `δ > 0`
depending on `ε`, and `νs` converges vaguely to a locally finite measure `μ`, then `μ {0} = 0`. -/
theorem measure_singleton_zero_of_tight {νs : ℕ → Measure ℂ} {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → μ K < ⊤)
    (hlim : ∀ f : ℂ → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun k => ∫ z, f z ∂(νs k)) atTop (𝓝 (∫ z, f z ∂μ)))
    (htight : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ᶠ k in atTop, νs k (Metric.ball 0 δ) ≤ ENNReal.ofReal ε) :
    μ {0} = 0 := by
  have : IsFiniteMeasureOnCompacts μ := ⟨hμ⟩
  have hfin : μ {0} < ⊤ := hμ {0} isCompact_singleton
  have key : ∀ ε : ℝ, 0 < ε → (μ {0}).toReal ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, hev⟩ := htight ε hε
    set f : ℂ → ℝ := QuantumZipper.AtomlessUncond.trapC 0 δ with hf
    have hfc : Continuous f := QuantumZipper.AtomlessUncond.continuous_trapC 0 δ
    have hfs : HasCompactSupport f :=
      (isCompact_closedBall (0 : ℂ) δ).of_isClosed_subset (isClosed_tsupport _)
        (QuantumZipper.AtomlessUncond.tsupport_trapC_subset hδ)
    have hf0 : ∀ z, 0 ≤ f z := fun z => QuantumZipper.AtomlessUncond.trapC_nonneg
    have hf1 : ∀ z, f z ≤ 1 := fun z => QuantumZipper.AtomlessUncond.trapC_le_one
    have hfz : ∀ z, f z ≤ (Metric.ball (0 : ℂ) δ).indicator (fun _ => (1 : ℝ)) z := by
      intro z
      by_cases hz : z ∈ Metric.ball (0 : ℂ) δ
      · rw [indicator_of_mem hz]
        exact hf1 z
      · rw [indicator_of_notMem hz]
        refine le_of_eq (QuantumZipper.AtomlessUncond.trapC_eq_zero hδ ?_)
        rw [Metric.mem_ball, not_lt, dist_zero_right] at hz
        simpa [dist_zero_right] using hz
    have hbound : ∀ᶠ k in atTop, ∫ z, f z ∂(νs k) ≤ ε := by
      filter_upwards [hev] with k hk
      have hkfin : νs k (Metric.ball 0 δ) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hk
      have hint :
          Integrable ((Metric.ball (0 : ℂ) δ).indicator (fun _ => (1 : ℝ))) (νs k) := by
        exact (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2
          (integrableOn_const (hs := hkfin))
      calc ∫ z, f z ∂(νs k)
          ≤ ∫ z, (Metric.ball (0 : ℂ) δ).indicator (fun _ => (1 : ℝ)) z ∂(νs k) :=
            integral_mono_of_nonneg (Eventually.of_forall hf0) hint (Eventually.of_forall hfz)
        _ = (νs k (Metric.ball 0 δ)).toReal := by
            rw [integral_indicator_const _ Metric.isOpen_ball.measurableSet, smul_eq_mul, mul_one]
            rfl
        _ ≤ ε := by
            have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hk
            rwa [ENNReal.toReal_ofReal hε.le] at this
    have hle : ∫ z, f z ∂μ ≤ ε := le_of_tendsto (hlim f hfc hfs) hbound
    have hfi : Integrable f μ := hfc.integrable_of_hasCompactSupport hfs
    have hf00 : f 0 = 1 :=
      QuantumZipper.AtomlessUncond.trapC_eq_one hδ (by rw [dist_self]; exact (half_pos hδ).le)
    have hsing : ∫ z, ({0} : Set ℂ).indicator (fun _ => (1 : ℝ)) z ∂μ ≤
        ∫ z, f z ∂μ := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun z => ?_) hfi
        (Eventually.of_forall fun z => ?_)
      · by_cases hz : z ∈ ({0} : Set ℂ)
        · rw [indicator_of_mem hz]; exact zero_le_one
        · rw [indicator_of_notMem hz]; exact le_rfl
      · by_cases hz : z ∈ ({0} : Set ℂ)
        · rw [indicator_of_mem hz, mem_singleton_iff.1 hz, hf00]
        · rw [indicator_of_notMem hz]; exact hf0 z
    rw [integral_indicator_const _ (measurableSet_singleton 0), smul_eq_mul, mul_one] at hsing
    exact hsing.trans hle
  by_contra hne
  have hpos : 0 < (μ {0}).toReal := ENNReal.toReal_pos hne hfin.ne
  have := key ((μ {0}).toReal / 2) (by positivity)
  linarith

end ZeroConeNoAtom

/-- **The area measure of the `0`-quantum cone has no atom at the origin**
(`ZeroConeNoAtomAtOrigin`). For `X₀'` a whole-plane GFF and `b`, `b'` independent standard Brownian
motions independent of it, almost surely the vague limit `M h` of the dyadic area approximations of
the circle-average embedding `h` of the `0`-quantum cone satisfies `M h {0} = 0`: the approximations
are almost surely uniformly small on small balls around `0` (`MoTPort.ConeArea6.b3'`), which a vague
limit inherits. -/
theorem zeroConeNoAtomAtOrigin_holds (γ : ℝ) (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) :
    ZeroConeNoAtomAtOrigin γ hγ := by
  intro Ω' _ P' X₀' b b' hP hX hb hb' hXbb hbb' M hM hMv
  have hQc : 0 < QuantumZipper.Qc γ := by
    unfold QuantumZipper.Qc
    have := hγ.1
    positivity
  have hXA := MesoModel.FrozenIdentities.indepFun_motConeRadial_of_indep γ 0 hb hb' hXbb
  let W : ℝ := 2 * γ * (QuantumZipper.Qc γ - 0)
  have hW : 0 < W := by
    have := hγ.1
    dsimp only [W]
    positivity
  have hγ0 : γ ≠ 0 := hγ.1.ne'
  have hconeAlpha : MoTPort.coneAlpha γ W = 0 := by
    dsimp [MoTPort.coneAlpha, W]
    field_simp
    ring
  let A : ℝ → Ω' → ℝ := fun t ω =>
    LQGCone.motConeRadial γ 0 (fun s => b s ω) (fun s => b' s ω) t
  have hA : MoTPort.IsConeProcess 0 (QuantumZipper.Qc γ) A P' :=
    LQGCone.isConeProcess_motConeRadial hb hb' hbb'
  have hAlpha : MoTPort.IsConeProcess (MoTPort.coneAlpha γ W) (QuantumZipper.Qc γ) A P' := by
    rw [hconeAlpha]
    exact hA
  have htight := MoTPort.ConeArea6.b3' hγ.1 hγ.2 hW Ω' _ P' X₀' A hP hX hAlpha hXA
  have hHm := ZeroConeRoot.aemeasurable_zeroConeFieldOf γ hX hb hb' hbb'
  have hMω := ae_of_ae_map hHm hMv
  have hset : MeasurableSet {h : Field | M h {0} = 0} :=
    measurableSet_eq_fun (Measure.measurable_coe (measurableSet_singleton 0) |>.comp hM)
      measurable_const
  refine (ae_map_iff hHm hset).2 ?_
  filter_upwards [htight, hMω] with ω ht hv
  have hfield : zeroConeFieldOf γ X₀' b b' ω =
      MoTPort.coneField (MoTPort.lateralPartC (X₀' ω)) (fun t => A t ω) (QuantumZipper.Qc γ) :=
    LQGCone.coneField_eq_motConeField γ 0 (X₀' ω) (fun t => b t ω) (fun t => b' t ω)
  have hseq : (lqgAreaApprox γ (zeroConeFieldOf γ X₀' b b' ω)) =
      MoTPort.areaApproxC γ
        (MoTPort.coneField (MoTPort.lateralPartC (X₀' ω)) (fun t => A t ω)
          (QuantumZipper.Qc γ)) := by
    funext k
    rw [← hfield]
    exact LQGCone.lqgAreaApprox_eq_areaApproxC γ _ k
  refine ZeroConeNoAtom.measure_singleton_zero_of_tight (νs := MoTPort.areaApproxC γ
    (MoTPort.coneField (MoTPort.lateralPartC (X₀' ω)) (fun t => A t ω) (QuantumZipper.Qc γ)))
    hv.1 (fun f hf hfs => ?_) ht
  rw [← hseq]
  exact hv.2 f hf hfs

end MatedCRT
