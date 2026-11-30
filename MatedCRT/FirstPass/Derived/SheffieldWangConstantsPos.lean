-- Adapted in part from Leonardo Bonanno's lean-formalizations (QuantumZipper/Proofs/Zipper/AreaWinSWConst.lean)
import MatedCRT.FirstPass.Derived.SheffieldWangConstants
import MatedCRT.FirstPass.Derived.SheffieldWangDoob

/-!
# Positivity of the Brownian constants of the envelope and their limit `1`

Source: S. Sheffield, M. Wang, *Field-measure correspondence in Liouville quantum gravity almost
surely commutes with all conformal maps simultaneously*, arXiv:1605.06171v2, pp. 10-11.

For a continuous compactly supported `f` and `γ : ℝ`, the envelope constant `envConst γ f N b` is the ratio
of the numerator `envNum γ f = E exp(2πγ ∫₀^∞ B_t w(t) dt)` and the denominator `envDen γ f N b`, the
expectation of the supremum (`b = true`) or infimum (otherwise) of
`exp(2πγ ∫₀^∞ (B_{t+Δ} − γΔ/2) w(t) dt)` over the rational `Δ ∈ [0, log 2 / N]`, where
`w(t) = f(e^{-t}) e^{-2t}` and `B` is the fixed Wiener motion.

The integrals are controlled by Jensen's inequality for the probability measure `e^{-t} dt` on `(0, ∞)`:
the supremum over the window of the exponent is dominated by an `e^{-t} dt`-average of suprema of the
exponentials of a Brownian motion with drift (`envVMom`, bounded in `lintegral_envVMom_le`), and these have a
finite first moment; the infimum is bounded below in the same way with the sign of the exponent reversed.

* `envNum_bounds`, `envDen_bounds`: the numerator and the denominator lie in `(0, ∞)`.
* `envConst_pos`: `0 < envConst γ f N b` for every `N` and `b`.
* `tendsto_envDen`, `tendsto_envConst`: as `N → ∞` the window `[0, log 2 / N]` shrinks to `{0}`, the denominator
  tends to the numerator, and `envConst γ f N b → 1` (Sheffield–Wang (2016), pp. 10-11, the limit `C(N) → 1`; the
  Lean proof uses dominated convergence, as named on p. 11, with Doob's maximal inequality (`SheffieldWangDoob.lean`)
  for integrability).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function Real
open scoped Topology NNReal ENNReal
open LQGDimension.ExistAsm

namespace MatedCRT
namespace SheffieldWang

theorem continuous_swBMAt_ae : ∀ᵐ ω ∂stdP, Continuous fun t : ℝ => swBMAt t ω := by
  filter_upwards [isBrownianReal_swBM.cont] with ω h
  exact h.comp continuous_real_toNNReal

/-- The Brownian motion is jointly almost everywhere measurable in time and path. -/
theorem aemeasurable_swBMAt (ν : Measure ℝ) [SFinite ν] :
    AEMeasurable (fun p : ℝ × (ℕ → ℝ) => swBMAt p.1 p.2) (ν.prod stdP) := by
  have hpre := isBrownianReal_swBM.toIsPreBrownianReal
  set B' : ℝ≥0 → (ℕ → ℝ) → ℝ := fun q => (hpre.aemeasurable q).mk (swBM q) with hB'
  have hBm : ∀ q, Measurable (B' q) := fun q => (hpre.aemeasurable q).measurable_mk
  let grid : ℕ → ℝ → ℝ≥0 := fun n t => ((⌊((n : ℝ) + 1) * t⌋₊ : ℕ) : ℝ≥0) / ((n : ℝ≥0) + 1)
  let G : ℕ → ℝ × (ℕ → ℝ) → ℝ := fun n p => B' (grid n p.1) p.2
  have hG : ∀ n, Measurable (G n) := by
    intro n
    have h1 : Measurable fun p : ℕ × (ℕ → ℝ) => B' (((p.1 : ℕ) : ℝ≥0) / ((n : ℝ≥0) + 1)) p.2 :=
      measurable_from_prod_countable_right fun k => hBm (((k : ℕ) : ℝ≥0) / ((n : ℝ≥0) + 1))
    have h2 : Measurable fun p : ℝ × (ℕ → ℝ) => (⌊((n : ℝ) + 1) * p.1⌋₊, p.2) :=
      ((measurable_const.mul measurable_fst).nat_floor).prodMk measurable_snd
    have h3 := h1.comp h2
    simpa only [Function.comp_def, G, grid] using h3
  refine aemeasurable_of_tendsto_metrizable_ae' (μ := ν.prod stdP) (f := G)
    (g := fun p : ℝ × (ℕ → ℝ) => swBMAt p.1 p.2) (fun n => (hG n).aemeasurable) ?_
  have hae : ∀ᵐ ω ∂stdP, Continuous (fun t : ℝ => swBMAt t ω) ∧
      ∀ n k : ℕ, B' (((k : ℕ) : ℝ≥0) / ((n : ℝ≥0) + 1)) ω =
        swBM (((k : ℕ) : ℝ≥0) / ((n : ℝ≥0) + 1)) ω := by
    refine (continuous_swBMAt_ae).and ?_
    rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro k
    exact (hpre.aemeasurable _).ae_eq_mk.symm
  have hae' := (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := stdP)).ae hae
  filter_upwards [hae'] with p hp
  obtain ⟨hc, hk⟩ := hp
  have hgrid : Tendsto (fun n : ℕ => ((grid n p.1 : ℝ≥0) : ℝ)) atTop (𝓝 (max p.1 0)) := by
    have hcoe : ∀ n : ℕ, ((grid n p.1 : ℝ≥0) : ℝ) = (⌊((n : ℝ) + 1) * p.1⌋₊ : ℝ) / ((n : ℝ) + 1) := by
      intro n; simp [grid]
    simp_rw [hcoe]
    rcases le_total 0 p.1 with h0 | h0
    · rw [max_eq_left h0]
      have hl : Tendsto (fun n : ℕ => p.1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 p.1) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub p.1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds (fun n => ?_)
        (fun n => ?_)
      · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have := Nat.lt_floor_add_one (((n : ℝ) + 1) * p.1)
        rw [le_div_iff₀ hn]
        have : p.1 * ((n : ℝ) + 1) - 1 ≤ ⌊((n : ℝ) + 1) * p.1⌋₊ := by nlinarith
        calc (p.1 - 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = p.1 * ((n : ℝ) + 1) - 1 := by
              field_simp
          _ ≤ _ := this
      · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [div_le_iff₀ hn]
        have := Nat.floor_le (mul_nonneg hn.le h0)
        linarith
    · rw [max_eq_right h0]
      have : ∀ n : ℕ, ⌊((n : ℝ) + 1) * p.1⌋₊ = 0 := fun n =>
        Nat.floor_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) h0)
      simp [this]
  have hbm : ∀ n : ℕ, G n p = swBMAt ((grid n p.1 : ℝ≥0) : ℝ) p.2 := by
    intro n
    simp only [G, swBMAt, Real.toNNReal_coe]
    exact hk n _
  have hfin : Tendsto (fun n => swBMAt ((grid n p.1 : ℝ≥0) : ℝ) p.2) atTop (𝓝 (swBMAt (max p.1 0) p.2)) :=
    (hc.tendsto _).comp hgrid
  have hmax : swBMAt (max p.1 0) p.2 = swBMAt p.1 p.2 := by
    simp only [swBMAt]; congr 1; ext; simp
  simpa only [hbm, hmax] using hfin



theorem continuous_envWeight {f : ℂ → ℝ} (hf : Continuous f) : Continuous (envWeight f) := by
  unfold envWeight
  have := Complex.continuous_ofReal
  fun_prop

theorem abs_envWeight_le {f : ℂ → ℝ} {F : ℝ} (hF : ∀ x, |f x| ≤ F) (t : ℝ) :
    |envWeight f t| ≤ F * Real.exp (-2 * t) := by
  unfold envWeight
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (hF _) (Real.exp_pos _).le

theorem envDeltaSet_countable (N : ℕ) : (envDeltaSet N).Countable :=
  (Set.countable_range ((↑) : ℚ → ℝ)).mono fun _ h => h.2.2

theorem zero_mem_envDeltaSet (N : ℕ) : (0 : ℝ) ∈ envDeltaSet N :=
  ⟨le_rfl, div_nonneg (Real.log_nonneg (by norm_num)) (Nat.cast_nonneg N), 0, by simp⟩


/-! ### The window integrand and its moments -/

/-- The integrand `c (B_{t+Δ} − θΔ) f(e^{-t}) e^{-2t}` of the radial exponent. -/
def envPhi (f : ℂ → ℝ) (c θ Δ : ℝ) (ω : ℕ → ℝ) (t : ℝ) : ℝ :=
  c * ((swBMAt (t + Δ) ω - θ * Δ) * envWeight f t)

/-- The supremum over the window of the Jensen integrand at time `t`. -/
def envJSup (f : ℂ → ℝ) (c θ : ℝ) (S : Set ℝ) (ω : ℕ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ⨆ Δ ∈ S, ENNReal.ofReal (Real.exp (envPhi f c θ Δ ω t * Real.exp t))

/-- The `e^{-t} dt`-average of `envJSup`. -/
def envVMom (f : ℂ → ℝ) (c θ : ℝ) (S : Set ℝ) (ω : ℕ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), envJSup f c θ S ω t * ENNReal.ofReal (Real.exp (-t))

theorem envPhi_neg (f : ℂ → ℝ) (c θ Δ : ℝ) (ω : ℕ → ℝ) (t : ℝ) :
    envPhi f (-c) θ Δ ω t = -envPhi f c θ Δ ω t := by
  simp only [envPhi]; ring

/-- The bound on the first moment of `envJSup`. -/
def envMomConst (C θ σ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (C ^ 2 * (1 + σ) / 2 + C * |θ| * σ)) *
    (1 + 2 * ENNReal.ofReal (√(Real.exp (C ^ 2 * (1 + σ)) - 1)))

theorem envMomConst_lt_top (C θ σ : ℝ) : envMomConst C θ σ < ⊤ :=
  ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top⟩)

theorem exp_neg_two_mul_mul_le (t : ℝ) (ht : 0 < t) : Real.exp (-2 * t) * t ≤ 1 := by
  have h := Real.add_one_le_exp (2 * t)
  have h2 : Real.exp (-2 * t) = (Real.exp (2 * t))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [h2, ← div_eq_inv_mul, div_le_one (Real.exp_pos _)]
  linarith

theorem lintegral_envJSup_le {f : ℂ → ℝ} {F : ℝ} (hF : ∀ x, |f x| ≤ F) (c θ σ : ℝ) (hσ : 0 ≤ σ)
    {S : Set ℝ} (hS : S.Countable) (hS0 : ∀ Δ ∈ S, 0 ≤ Δ ∧ Δ ≤ σ) {t : ℝ} (ht : 0 < t) :
    ∫⁻ ω, envJSup f c θ S ω t ∂stdP ≤ envMomConst (|c| * F) θ σ := by
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF 0)
  set C : ℝ := |c| * F with hC
  have hC0 : 0 ≤ C := mul_nonneg (abs_nonneg _) hF0
  set κ : ℝ := c * envWeight f t * Real.exp t with hκ
  have hκC : |κ| ≤ C * Real.exp (-t) := by
    have h1 := abs_envWeight_le hF t
    have e : Real.exp (-2 * t) * Real.exp t = Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hκ, abs_mul, abs_mul, abs_of_pos (Real.exp_pos t)]
    calc |c| * |envWeight f t| * Real.exp t ≤ |c| * (F * Real.exp (-2 * t)) * Real.exp t := by
          gcongr
      _ = C * (Real.exp (-2 * t) * Real.exp t) := by rw [hC]; ring
      _ = C * Real.exp (-t) := by rw [e]
  have hexp1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hκC' : |κ| ≤ C := hκC.trans (by nlinarith)
  have hκ2 : κ ^ 2 * (t + σ) ≤ C ^ 2 * (1 + σ) := by
    have h1 : κ ^ 2 ≤ C ^ 2 * Real.exp (-2 * t) := by
      have : κ ^ 2 = |κ| ^ 2 := (sq_abs κ).symm
      rw [this]
      calc |κ| ^ 2 ≤ (C * Real.exp (-t)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hκC 2
        _ = C ^ 2 * Real.exp (-2 * t) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    have h2 : Real.exp (-2 * t) * (t + σ) ≤ 1 + σ := by
      have := exp_neg_two_mul_mul_le t ht
      have h3 : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      nlinarith
    calc κ ^ 2 * (t + σ) ≤ (C ^ 2 * Real.exp (-2 * t)) * (t + σ) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = C ^ 2 * (Real.exp (-2 * t) * (t + σ)) := by ring
      _ ≤ C ^ 2 * (1 + σ) := mul_le_mul_of_nonneg_left h2 (sq_nonneg C)
  set D : Set ℝ≥0 := (fun Δ : ℝ => (t + Δ).toNNReal) '' S with hD
  have hDc : D.Countable := hS.image _
  have hDs : ∀ s ∈ D, s ≤ (t + σ).toNNReal := by
    rintro s ⟨Δ, hΔ, rfl⟩
    exact Real.toNNReal_le_toNNReal (by linarith [(hS0 Δ hΔ).2])
  set K0 : ℝ≥0∞ := ENNReal.ofReal (Real.exp (C ^ 2 * (1 + σ) / 2 + C * |θ| * σ)) with hK0
  have hpt : ∀ ω, envJSup f c θ S ω t ≤ K0 * ⨆ s ∈ D,
      ENNReal.ofReal (Real.exp (κ * swBM s ω - κ ^ 2 / 2 * s)) := by
    intro ω
    refine iSup₂_le fun Δ hΔ => ?_
    obtain ⟨hΔ0, hΔσ⟩ := hS0 Δ hΔ
    have hs : (((t + Δ).toNNReal : ℝ≥0) : ℝ) = t + Δ := Real.coe_toNNReal _ (by linarith)
    have hmem : (t + Δ).toNNReal ∈ D := ⟨Δ, hΔ, rfl⟩
    have h1 : envPhi f c θ Δ ω t * Real.exp t = κ * (swBM (t + Δ).toNNReal ω - θ * Δ) := by
      simp only [envPhi, hκ, swBMAt]; ring
    have h2 : κ ^ 2 / 2 * (t + Δ) ≤ C ^ 2 * (1 + σ) / 2 := by
      have : κ ^ 2 * (t + Δ) ≤ κ ^ 2 * (t + σ) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg κ)
      linarith
    have h3 : -(κ * (θ * Δ)) ≤ C * |θ| * σ := by
      calc -(κ * (θ * Δ)) ≤ |κ * (θ * Δ)| := neg_le_abs _
        _ = |κ| * (|θ| * Δ) := by rw [abs_mul κ (θ * Δ), abs_mul θ Δ, abs_of_nonneg hΔ0]
        _ ≤ C * (|θ| * σ) := by gcongr
        _ = C * |θ| * σ := by ring
    calc ENNReal.ofReal (Real.exp (envPhi f c θ Δ ω t * Real.exp t))
        = ENNReal.ofReal (Real.exp (κ * (swBM (t + Δ).toNNReal ω - θ * Δ))) := by rw [h1]
      _ ≤ K0 * ENNReal.ofReal (Real.exp (κ * swBM (t + Δ).toNNReal ω -
            κ ^ 2 / 2 * ((t + Δ).toNNReal : ℝ≥0))) := by
          rw [hK0, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
          rw [hs]; nlinarith
      _ ≤ K0 * ⨆ s ∈ D, ENNReal.ofReal (Real.exp (κ * swBM s ω - κ ^ 2 / 2 * s)) := by
          gcongr
          exact le_iSup₂_of_le (f := fun s (_ : s ∈ D) =>
            ENNReal.ofReal (Real.exp (κ * swBM s ω - κ ^ 2 / 2 * s))) _ hmem le_rfl
  have hdoob := lintegral_iSup_expMart_le isBrownianReal_swBM.toIsPreBrownianReal κ
    (t + σ).toNNReal hDc hDs
  calc ∫⁻ ω, envJSup f c θ S ω t ∂stdP
      ≤ ∫⁻ ω, K0 * ⨆ s ∈ D, ENNReal.ofReal (Real.exp (κ * swBM s ω - κ ^ 2 / 2 * s)) ∂stdP :=
        lintegral_mono hpt
    _ = K0 * ∫⁻ ω, ⨆ s ∈ D, ENNReal.ofReal (Real.exp (κ * swBM s ω - κ ^ 2 / 2 * s)) ∂stdP :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ K0 * (1 + 2 * ENNReal.ofReal (√(Real.exp (κ ^ 2 * ((t + σ).toNNReal : ℝ)) - 1))) := by
        gcongr
    _ ≤ envMomConst C θ σ := by
        unfold envMomConst
        rw [← hK0]
        have h1 : κ ^ 2 * (((t + σ).toNNReal : ℝ≥0) : ℝ) ≤ C ^ 2 * (1 + σ) := by
          rw [Real.coe_toNNReal _ (by linarith)]
          exact hκ2
        have h2 : Real.exp (κ ^ 2 * (((t + σ).toNNReal : ℝ≥0) : ℝ)) - 1 ≤
            Real.exp (C ^ 2 * (1 + σ)) - 1 := sub_le_sub_right (Real.exp_le_exp.2 h1) 1
        exact mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right
          (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt h2)) 2)) K0

theorem aemeasurable_swBMAt_shift (Δ : ℝ) :
    AEMeasurable (fun q : (ℕ → ℝ) × ℝ => swBMAt (q.2 + Δ) q.1)
      (stdP.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have h0 := aemeasurable_swBMAt (volume : Measure ℝ)
  have hT : MeasurePreserving (fun p : ℝ × (ℕ → ℝ) => (p.1 + Δ, p.2))
      ((volume : Measure ℝ).prod stdP) ((volume : Measure ℝ).prod stdP) :=
    (measurePreserving_add_right (volume : Measure ℝ) Δ).prod (MeasurePreserving.id stdP)
  have h1 : AEMeasurable (fun p : ℝ × (ℕ → ℝ) => swBMAt (p.1 + Δ) p.2)
      ((volume : Measure ℝ).prod stdP) := AEMeasurable.comp_quasiMeasurePreserving h0 hT.quasiMeasurePreserving
  have h2 : AEMeasurable (fun p : ℝ × (ℕ → ℝ) => swBMAt (p.1 + Δ) p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod stdP) :=
    h1.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  exact AEMeasurable.comp_quasiMeasurePreserving h2 (Measure.measurePreserving_swap (μ := stdP)
    (ν := volume.restrict (Ioi (0 : ℝ)))).quasiMeasurePreserving

theorem aemeasurable_jfun {f : ℂ → ℝ} (hf : Continuous f) (c θ : ℝ) {S : Set ℝ}
    (hS : S.Countable) :
    AEMeasurable (fun q : (ℕ → ℝ) × ℝ =>
      envJSup f c θ S q.1 q.2 * ENNReal.ofReal (Real.exp (-q.2)))
      (stdP.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hw : Measurable (envWeight f) := (continuous_envWeight hf).measurable
  refine AEMeasurable.mul ?_ (by fun_prop)
  unfold envJSup
  refine AEMeasurable.biSup S hS fun Δ _ => ?_
  have h1 := aemeasurable_swBMAt_shift Δ
  have h3 : AEMeasurable (fun q : (ℕ → ℝ) × ℝ => envPhi f c θ Δ q.1 q.2 * Real.exp q.2)
      (stdP.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    unfold envPhi
    exact (((h1.sub_const _).mul (hw.comp measurable_snd).aemeasurable).const_mul c).mul
      (Real.measurable_exp.comp measurable_snd).aemeasurable
  exact (ENNReal.measurable_ofReal.comp Real.measurable_exp).comp_aemeasurable h3

theorem lintegral_ofReal_exp_neg_Ioi_zero :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
    (ae_of_all _ fun t => (Real.exp_pos _).le), integral_exp_neg_Ioi_zero]
  simp

theorem lintegral_envVMom_le {f : ℂ → ℝ} {F : ℝ} (hf : Continuous f) (hF : ∀ x, |f x| ≤ F)
    (c θ σ : ℝ) (hσ : 0 ≤ σ) {S : Set ℝ} (hS : S.Countable) (hS0 : ∀ Δ ∈ S, 0 ≤ Δ ∧ Δ ≤ σ) :
    ∫⁻ ω, envVMom f c θ S ω ∂stdP ≤ envMomConst (|c| * F) θ σ := by
  unfold envVMom
  rw [lintegral_lintegral_swap (f := fun ω t => envJSup f c θ S ω t *
    ENNReal.ofReal (Real.exp (-t))) (aemeasurable_jfun hf c θ hS)]
  calc ∫⁻ t in Ioi (0 : ℝ), ∫⁻ ω, envJSup f c θ S ω t * ENNReal.ofReal (Real.exp (-t)) ∂stdP
      = ∫⁻ t in Ioi (0 : ℝ), (∫⁻ ω, envJSup f c θ S ω t ∂stdP) * ENNReal.ofReal (Real.exp (-t)) :=
        lintegral_congr fun t => lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), envMomConst (|c| * F) θ σ * ENNReal.ofReal (Real.exp (-t)) :=
        setLIntegral_mono' measurableSet_Ioi fun t ht =>
          mul_le_mul_left (lintegral_envJSup_le hF c θ σ hσ hS hS0 ht) _
    _ = envMomConst (|c| * F) θ σ := by
        rw [lintegral_const_mul' _ _ (envMomConst_lt_top _ _ _).ne, lintegral_ofReal_exp_neg_Ioi_zero, mul_one]

/-- Jensen's inequality for the probability measure `e^{-t} dt` on `(0, ∞)`. -/
theorem ofReal_exp_integral_le (φ : ℝ → ℝ) (hφ : IntegrableOn φ (Ioi (0 : ℝ))) :
    ENNReal.ofReal (Real.exp (∫ t in Ioi (0 : ℝ), φ t)) ≤
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (φ t * Real.exp t)) *
        ENNReal.ofReal (Real.exp (-t)) := by
  set m := ∫ t in Ioi (0 : ℝ), φ t with hm
  set h : ℝ → ℝ := fun t => Real.exp m * (1 - m) * Real.exp (-t) + Real.exp m * φ t with hh
  have hi1 : IntegrableOn (fun t : ℝ => Real.exp m * (1 - m) * Real.exp (-t)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).const_mul _
  have hi2 : IntegrableOn (fun t : ℝ => Real.exp m * φ t) (Ioi 0) := hφ.const_mul _
  have hint : IntegrableOn h (Ioi 0) := hi1.add hi2
  have hint_val : ∫ t in Ioi (0 : ℝ), h t = Real.exp m := by
    rw [hh]
    simp only
    rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul, integral_exp_neg_Ioi_zero,
      ← hm]
    ring
  have hle : ∀ t, ENNReal.ofReal (h t) ≤
      ENNReal.ofReal (Real.exp (φ t * Real.exp t)) * ENNReal.ofReal (Real.exp (-t)) := by
    intro t
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 + (φ t * Real.exp t - m) ≤ Real.exp (φ t * Real.exp t - m) := by
      linarith [Real.add_one_le_exp (φ t * Real.exp t - m)]
    have h2 : Real.exp m * (1 + (φ t * Real.exp t - m)) ≤ Real.exp (φ t * Real.exp t) := by
      calc _ ≤ Real.exp m * Real.exp (φ t * Real.exp t - m) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos m).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    have h3 : h t = Real.exp m * (1 + (φ t * Real.exp t - m)) * Real.exp (-t) := by
      have e : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
      calc h t = Real.exp m * (1 - m) * Real.exp (-t) +
            Real.exp m * φ t * (Real.exp t * Real.exp (-t)) := by rw [hh, e]; ring
        _ = _ := by ring
    rw [h3]
    exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  have hpos : IntegrableOn (fun t => max (h t) 0) (Ioi 0) := hint.pos_part
  calc ENNReal.ofReal (Real.exp m) = ENNReal.ofReal (∫ t in Ioi (0 : ℝ), h t) := by
        rw [hint_val]
    _ ≤ ENNReal.ofReal (∫ t in Ioi (0 : ℝ), max (h t) 0) :=
        ENNReal.ofReal_le_ofReal (integral_mono hint hpos fun t => le_max_left _ _)
    _ = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (max (h t) 0) :=
        ofReal_integral_eq_lintegral_ofReal hpos (ae_of_all _ fun t => le_max_right _ _)
    _ ≤ _ := by
        refine lintegral_mono fun t => ?_
        rcases le_total (h t) 0 with h0 | h0
        · rw [max_eq_right h0]; simp
        · rw [max_eq_left h0]; exact hle t

theorem aemeasurable_envVMom {f : ℂ → ℝ} (hf : Continuous f) (c θ : ℝ) {S : Set ℝ}
    (hS : S.Countable) : AEMeasurable (envVMom f c θ S) stdP :=
  (aemeasurable_jfun hf c θ hS).lintegral_prod_right'

theorem ae_envVMom_lt_top {f : ℂ → ℝ} {F : ℝ} (hf : Continuous f) (hF : ∀ x, |f x| ≤ F)
    (c θ σ : ℝ) (hσ : 0 ≤ σ) {S : Set ℝ} (hS : S.Countable) (hS0 : ∀ Δ ∈ S, 0 ≤ Δ ∧ Δ ≤ σ) :
    ∀ᵐ ω ∂stdP, envVMom f c θ S ω < ⊤ :=
  ae_lt_top' (aemeasurable_envVMom hf c θ hS)
    ((lintegral_envVMom_le hf hF c θ σ hσ hS hS0).trans_lt (envMomConst_lt_top _ _ _)).ne

theorem integrableOn_envPhi {f : ℂ → ℝ} (hf : Continuous f) (c θ Δ : ℝ) (ω : ℕ → ℝ)
    (hc : Continuous fun t : ℝ => swBMAt t ω) {S : Set ℝ} (hΔ : Δ ∈ S)
    (h1 : envVMom f c θ S ω < ⊤) (h2 : envVMom f (-c) θ S ω < ⊤) :
    IntegrableOn (envPhi f c θ Δ ω) (Ioi (0 : ℝ)) := by
  have hcont : Continuous (envPhi f c θ Δ ω) := by
    unfold envPhi
    have := continuous_envWeight hf
    have h3 : Continuous fun t : ℝ => swBMAt (t + Δ) ω := hc.comp (continuous_id.add continuous_const)
    fun_prop
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  set gp : ℝ → ℝ≥0∞ := fun t =>
    ENNReal.ofReal (Real.exp (envPhi f c θ Δ ω t * Real.exp t)) * ENNReal.ofReal (Real.exp (-t))
    with hgp
  set gm : ℝ → ℝ≥0∞ := fun t =>
    ENNReal.ofReal (Real.exp (envPhi f (-c) θ Δ ω t * Real.exp t)) * ENNReal.ofReal (Real.exp (-t))
    with hgm
  have hgpm : Measurable gp := by
    rw [hgp]
    exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((hcont.measurable).mul Real.measurable_exp))).mul
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp measurable_neg))
  have hpt : ∀ t, ‖envPhi f c θ Δ ω t‖ₑ ≤ gp t + gm t := by
    intro t
    have e : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    set x := envPhi f c θ Δ ω t * Real.exp t with hx
    have hx2 : envPhi f (-c) θ Δ ω t * Real.exp t = -x := by rw [envPhi_neg]; ring
    have h4 : |envPhi f c θ Δ ω t| = |x| * Real.exp (-t) := by
      rw [hx, abs_mul, abs_of_pos (Real.exp_pos t), mul_assoc, ← Real.exp_add]
      simp
    have h5 : |x| ≤ Real.exp x + Real.exp (-x) := by
      rcases le_total 0 x with h0 | h0
      · rw [abs_of_nonneg h0]
        linarith [Real.add_one_le_exp x, Real.exp_pos (-x)]
      · rw [abs_of_nonpos h0]
        linarith [Real.add_one_le_exp (-x), Real.exp_pos x]
    simp only [hgp, hgm, hx2]
    rw [← add_mul, ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (by positivity), Real.enorm_eq_ofReal_abs, h4]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le)
  calc ∫⁻ t in Ioi (0 : ℝ), ‖envPhi f c θ Δ ω t‖ₑ ≤ ∫⁻ t in Ioi (0 : ℝ), (gp t + gm t) :=
        lintegral_mono hpt
    _ = (∫⁻ t in Ioi (0 : ℝ), gp t) + ∫⁻ t in Ioi (0 : ℝ), gm t := lintegral_add_left hgpm _
    _ < ⊤ := by
        refine ENNReal.add_lt_top.2 ⟨lt_of_le_of_lt ?_ h1, lt_of_le_of_lt ?_ h2⟩
        · refine lintegral_mono fun t => ?_
          exact mul_le_mul_left (le_iSup₂_of_le (f := fun Δ (_ : Δ ∈ S) =>
            ENNReal.ofReal (Real.exp (envPhi f c θ Δ ω t * Real.exp t))) Δ hΔ le_rfl) _
        · refine lintegral_mono fun t => ?_
          exact mul_le_mul_left (le_iSup₂_of_le (f := fun Δ (_ : Δ ∈ S) =>
            ENNReal.ofReal (Real.exp (envPhi f (-c) θ Δ ω t * Real.exp t))) Δ hΔ le_rfl) _

theorem ae_sup_le {f : ℂ → ℝ} {F : ℝ} (hf : Continuous f) (hF : ∀ x, |f x| ≤ F)
    (c θ σ : ℝ) (hσ : 0 ≤ σ) {S : Set ℝ} (hS : S.Countable) (hS0 : ∀ Δ ∈ S, 0 ≤ Δ ∧ Δ ≤ σ) :
    ∀ᵐ ω ∂stdP, (⨆ Δ ∈ S, ENNReal.ofReal (Real.exp (∫ t in Ioi (0 : ℝ), envPhi f c θ Δ ω t))) ≤
      envVMom f c θ S ω := by
  filter_upwards [continuous_swBMAt_ae, ae_envVMom_lt_top hf hF c θ σ hσ hS hS0,
    ae_envVMom_lt_top hf hF (-c) θ σ hσ hS hS0] with ω hc h1 h2
  refine iSup₂_le fun Δ hΔ => ?_
  refine (ofReal_exp_integral_le _ (integrableOn_envPhi hf c θ Δ ω hc hΔ h1 h2)).trans ?_
  refine lintegral_mono fun t => mul_le_mul_left ?_ _
  exact le_iSup₂_of_le (f := fun Δ (_ : Δ ∈ S) =>
    ENNReal.ofReal (Real.exp (envPhi f c θ Δ ω t * Real.exp t))) Δ hΔ le_rfl

theorem ae_inv_le {f : ℂ → ℝ} {F : ℝ} (hf : Continuous f) (hF : ∀ x, |f x| ≤ F)
    (c θ σ : ℝ) (hσ : 0 ≤ σ) {S : Set ℝ} (hS : S.Countable) (hS0 : ∀ Δ ∈ S, 0 ≤ Δ ∧ Δ ≤ σ) :
    ∀ᵐ ω ∂stdP, (envVMom f (-c) θ S ω)⁻¹ ≤
      ⨅ Δ ∈ S, ENNReal.ofReal (Real.exp (∫ t in Ioi (0 : ℝ), envPhi f c θ Δ ω t)) := by
  filter_upwards [continuous_swBMAt_ae, ae_envVMom_lt_top hf hF c θ σ hσ hS hS0,
    ae_envVMom_lt_top hf hF (-c) θ σ hσ hS hS0] with ω hc h1 h2
  refine le_iInf₂ fun Δ hΔ => ?_
  have hJ := ofReal_exp_integral_le _ (integrableOn_envPhi hf (-c) θ Δ ω hc hΔ h2 (by simpa only [neg_neg] using h1))
  have hJ' : ENNReal.ofReal (Real.exp (∫ t in Ioi (0 : ℝ), envPhi f (-c) θ Δ ω t)) ≤
      envVMom f (-c) θ S ω := by
    refine hJ.trans (lintegral_mono fun t => mul_le_mul_left ?_ _)
    exact le_iSup₂_of_le (f := fun Δ (_ : Δ ∈ S) =>
      ENNReal.ofReal (Real.exp (envPhi f (-c) θ Δ ω t * Real.exp t))) Δ hΔ le_rfl
  have hneg : ∫ t in Ioi (0 : ℝ), envPhi f (-c) θ Δ ω t = -∫ t in Ioi (0 : ℝ), envPhi f c θ Δ ω t := by
    simp only [envPhi_neg]; exact integral_neg _
  rw [hneg] at hJ'
  calc (envVMom f (-c) θ S ω)⁻¹
      ≤ (ENNReal.ofReal (Real.exp (-∫ t in Ioi (0 : ℝ), envPhi f c θ Δ ω t)))⁻¹ :=
        ENNReal.inv_le_inv.2 hJ'
    _ = ENNReal.ofReal (Real.exp (∫ t in Ioi (0 : ℝ), envPhi f c θ Δ ω t)) := by
        rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), Real.exp_neg, inv_inv]

theorem lintegral_inv_pos {V : (ℕ → ℝ) → ℝ≥0∞} (hV : AEMeasurable V stdP)
    (hlt : ∀ᵐ ω ∂stdP, V ω < ⊤) : 0 < ∫⁻ ω, (V ω)⁻¹ ∂stdP := by
  rw [pos_iff_ne_zero]
  intro h
  have h' := (lintegral_eq_zero_iff' hV.inv).1 h
  obtain ⟨ω, h1, h2⟩ := (h'.and hlt).exists
  have : (V ω)⁻¹ = 0 := h1
  exact h2.ne (ENNReal.inv_eq_zero.1 this)

theorem integral_envPhi_zero (f : ℂ → ℝ) (c θ : ℝ) (ω : ℕ → ℝ) :
    ∫ t in Ioi (0 : ℝ), envPhi f c θ 0 ω t = c * ∫ t in Ioi (0 : ℝ), swBMAt t ω * envWeight f t := by
  simp only [envPhi, add_zero, mul_zero, sub_zero]
  exact integral_const_mul _ _

theorem envFun_eq (γ : ℝ) (f : ℂ → ℝ) (Δ : ℝ) (ω : ℕ → ℝ) :
    envFun γ f Δ ω = ∫ t in Ioi (0 : ℝ), envPhi f (2 * π * γ) (γ / 2) Δ ω t := by
  simp only [envFun, envPhi]
  rw [integral_const_mul]
  congr 2
  ext t
  ring

theorem exists_abs_bound_of_hasCompactSupport {f : ℂ → ℝ} (hfc : Continuous f) (hfk : HasCompactSupport f) :
    ∃ F, ∀ x, |f x| ≤ F := by
  obtain ⟨F, hF⟩ := hfc.bounded_above_of_compact_support hfk
  exact ⟨F, fun x => by simpa using hF x⟩

theorem envNum_bounds {f : ℂ → ℝ} (hfc : Continuous f) (hfk : HasCompactSupport f) (γ : ℝ) :
    0 < envNum γ f ∧ envNum γ f < ⊤ := by
  obtain ⟨F, hF⟩ := exists_abs_bound_of_hasCompactSupport hfc hfk
  have hS : ({0} : Set ℝ).Countable := countable_singleton 0
  have hS0 : ∀ Δ ∈ ({0} : Set ℝ), 0 ≤ Δ ∧ Δ ≤ 0 := fun Δ h => by
    rw [mem_singleton_iff.1 h]; exact ⟨le_rfl, le_rfl⟩
  have hnum : envNum γ f = ∫⁻ ω, ENNReal.ofReal (Real.exp
      (∫ t in Ioi (0 : ℝ), envPhi f (2 * π * γ) (γ / 2) 0 ω t)) ∂stdP := by
    unfold envNum
    congr 1; ext ω
    rw [integral_envPhi_zero]
  rw [hnum]
  constructor
  · refine lt_of_lt_of_le (lintegral_inv_pos
      (aemeasurable_envVMom hfc (-(2 * π * γ)) (γ / 2) hS)
      (ae_envVMom_lt_top hfc hF (-(2 * π * γ)) (γ / 2) 0 le_rfl hS hS0)) ?_
    refine lintegral_mono_ae ?_
    filter_upwards [ae_inv_le hfc hF (2 * π * γ) (γ / 2) 0 le_rfl hS hS0] with ω hω
    exact hω.trans (iInf₂_le_of_le 0 (mem_singleton 0) le_rfl)
  · refine lt_of_le_of_lt (lintegral_mono_ae ?_)
      ((lintegral_envVMom_le hfc hF (2 * π * γ) (γ / 2) 0 le_rfl hS hS0).trans_lt
        (envMomConst_lt_top _ _ _))
    filter_upwards [ae_sup_le hfc hF (2 * π * γ) (γ / 2) 0 le_rfl hS hS0] with ω hω
    exact (le_iSup₂_of_le 0 (mem_singleton 0) le_rfl).trans hω

theorem envDen_bounds {f : ℂ → ℝ} (hfc : Continuous f) (hfk : HasCompactSupport f) (γ : ℝ)
    (N : ℕ) (b : Bool) : 0 < envDen γ f N b ∧ envDen γ f N b < ⊤ := by
  obtain ⟨F, hF⟩ := exists_abs_bound_of_hasCompactSupport hfc hfk
  obtain ⟨hn0, hnt⟩ := envNum_bounds hfc hfk γ
  have hS := envDeltaSet_countable N
  have hσ : (0 : ℝ) ≤ Real.log 2 / N := div_nonneg (Real.log_nonneg (by norm_num)) (Nat.cast_nonneg N)
  have hS0 : ∀ Δ ∈ envDeltaSet N, 0 ≤ Δ ∧ Δ ≤ Real.log 2 / N := fun Δ h => ⟨h.1, h.2.1⟩
  have hnum : envNum γ f = ∫⁻ ω, ENNReal.ofReal (Real.exp
      (∫ t in Ioi (0 : ℝ), envPhi f (2 * π * γ) (γ / 2) 0 ω t)) ∂stdP := by
    unfold envNum
    congr 1; ext ω
    rw [integral_envPhi_zero]
  have hden : envDen γ f N b = ∫⁻ ω, (if b then ⨆ Δ ∈ envDeltaSet N, ENNReal.ofReal (Real.exp
      (∫ t in Ioi (0 : ℝ), envPhi f (2 * π * γ) (γ / 2) Δ ω t))
      else ⨅ Δ ∈ envDeltaSet N, ENNReal.ofReal (Real.exp
      (∫ t in Ioi (0 : ℝ), envPhi f (2 * π * γ) (γ / 2) Δ ω t))) ∂stdP := by
    unfold envDen
    congr 1; ext ω
    simp only [envFun_eq]
  rw [hden]
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    constructor
    · refine lt_of_lt_of_le (lintegral_inv_pos
        (aemeasurable_envVMom hfc (-(2 * π * γ)) (γ / 2) hS)
        (ae_envVMom_lt_top hfc hF (-(2 * π * γ)) (γ / 2) (Real.log 2 / N) hσ hS hS0)) ?_
      refine lintegral_mono_ae ?_
      filter_upwards [ae_inv_le hfc hF (2 * π * γ) (γ / 2) _ hσ hS hS0] with ω hω
      exact hω
    · refine lt_of_le_of_lt ?_ hnt
      rw [hnum]
      refine lintegral_mono fun ω => ?_
      exact iInf₂_le_of_le 0 (zero_mem_envDeltaSet N) le_rfl
  · simp only [ite_true]
    have hle : envNum γ f ≤ ∫⁻ ω, ⨆ Δ ∈ envDeltaSet N, ENNReal.ofReal (Real.exp
        (∫ t in Ioi (0 : ℝ), envPhi f (2 * π * γ) (γ / 2) Δ ω t)) ∂stdP := by
      rw [hnum]
      refine lintegral_mono fun ω => ?_
      exact le_iSup₂_of_le 0 (zero_mem_envDeltaSet N) le_rfl
    refine ⟨lt_of_lt_of_le hn0 hle, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono_ae ?_)
      ((lintegral_envVMom_le hfc hF (2 * π * γ) (γ / 2) _ hσ hS hS0).trans_lt
        (envMomConst_lt_top _ _ _))
    exact ae_sup_le hfc hF (2 * π * γ) (γ / 2) _ hσ hS hS0

/-- The envelope constant is positive. -/
theorem envConst_pos {γ : ℝ} {f : ℂ → ℝ} (hfc : Continuous f) (hfk : HasCompactSupport f)
    (N : ℕ) (b : Bool) : 0 < envConst γ f N b := by
  obtain ⟨h1, h2⟩ := envNum_bounds hfc hfk γ
  obtain ⟨h3, h4⟩ := envDen_bounds hfc hfk γ N b
  rw [envConst, ENNReal.toReal_div]
  exact div_pos (ENNReal.toReal_pos h1.ne' h2.ne) (ENNReal.toReal_pos h3.ne' h4.ne)



/-! ### Convergence of the window constants -/

theorem measurable_envJSup_mul {f : ℂ → ℝ} (hf : Continuous f) (c θ : ℝ) {S : Set ℝ}
    (hS : S.Countable) (ω : ℕ → ℝ) (hc : Continuous fun t : ℝ => swBMAt t ω) :
    Measurable fun t : ℝ => envJSup f c θ S ω t * ENNReal.ofReal (Real.exp (-t)) := by
  refine Measurable.mul ?_ (by fun_prop)
  unfold envJSup
  refine Measurable.biSup S hS fun Δ _ => ?_
  have h1 : Continuous fun t : ℝ => swBMAt (t + Δ) ω := hc.comp (continuous_id.add continuous_const)
  have := continuous_envWeight hf
  have h2 : Continuous fun t : ℝ => envPhi f c θ Δ ω t * Real.exp t := by
    unfold envPhi; fun_prop
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp h2.measurable)

theorem enorm_envPhi_le (f : ℂ → ℝ) (c θ Δ : ℝ) (ω : ℕ → ℝ) (t : ℝ) {S : Set ℝ} (hΔ : Δ ∈ S) :
    ‖envPhi f c θ Δ ω t‖ₑ ≤
      (envJSup f c θ S ω t + envJSup f (-c) θ S ω t) * ENNReal.ofReal (Real.exp (-t)) := by
  set x := envPhi f c θ Δ ω t * Real.exp t with hx
  have hx2 : envPhi f (-c) θ Δ ω t * Real.exp t = -x := by rw [envPhi_neg]; ring
  have h4 : |envPhi f c θ Δ ω t| = |x| * Real.exp (-t) := by
    rw [hx, abs_mul, abs_of_pos (Real.exp_pos t), mul_assoc, ← Real.exp_add]
    simp
  have h5 : |x| ≤ Real.exp x + Real.exp (-x) := by
    rcases le_total 0 x with h0 | h0
    · rw [abs_of_nonneg h0]
      linarith [Real.add_one_le_exp x, Real.exp_pos (-x)]
    · rw [abs_of_nonpos h0]
      linarith [Real.add_one_le_exp (-x), Real.exp_pos x]
  have h6 : ‖envPhi f c θ Δ ω t‖ₑ ≤ (ENNReal.ofReal (Real.exp x) + ENNReal.ofReal (Real.exp (-x))) *
      ENNReal.ofReal (Real.exp (-t)) := by
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (by positivity), Real.enorm_eq_ofReal_abs, h4]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le)
  refine h6.trans (mul_le_mul_left (add_le_add ?_ ?_) _)
  · exact le_iSup₂_of_le (f := fun Δ (_ : Δ ∈ S) =>
      ENNReal.ofReal (Real.exp (envPhi f c θ Δ ω t * Real.exp t))) Δ hΔ le_rfl
  · have := le_iSup₂_of_le (f := fun Δ (_ : Δ ∈ S) =>
      ENNReal.ofReal (Real.exp (envPhi f (-c) θ Δ ω t * Real.exp t))) Δ hΔ le_rfl
    rwa [hx2] at this

theorem tendsto_integral_envPhi {f : ℂ → ℝ} (hf : Continuous f) (c θ : ℝ) (ω : ℕ → ℝ)
    (hc : Continuous fun t : ℝ => swBMAt t ω) (h1 : envVMom f c θ (envDeltaSet 1) ω < ⊤)
    (h2 : envVMom f (-c) θ (envDeltaSet 1) ω < ⊤) :
    Tendsto (fun Δ => ∫ t in Ioi (0 : ℝ), envPhi f c θ Δ ω t) (𝓝[envDeltaSet 1] 0)
      (𝓝 (∫ t in Ioi (0 : ℝ), envPhi f c θ 0 ω t)) := by
  have hcont : ∀ Δ, Continuous (envPhi f c θ Δ ω) := by
    intro Δ
    unfold envPhi
    have := continuous_envWeight hf
    have h3 : Continuous fun t : ℝ => swBMAt (t + Δ) ω := hc.comp (continuous_id.add continuous_const)
    fun_prop
  set G : ℝ → ℝ≥0∞ := fun t => (envJSup f c θ (envDeltaSet 1) ω t + envJSup f (-c) θ (envDeltaSet 1) ω t) *
    ENNReal.ofReal (Real.exp (-t)) with hG
  have hGm : Measurable G := by
    have a := measurable_envJSup_mul hf c θ (envDeltaSet_countable 1) ω hc
    have b := measurable_envJSup_mul hf (-c) θ (envDeltaSet_countable 1) ω hc
    have : G = fun t => envJSup f c θ (envDeltaSet 1) ω t * ENNReal.ofReal (Real.exp (-t)) +
        envJSup f (-c) θ (envDeltaSet 1) ω t * ENNReal.ofReal (Real.exp (-t)) := by
      ext t; rw [hG]; simp only; rw [add_mul]
    rw [this]; exact a.add b
  have hGint : ∫⁻ t in Ioi (0 : ℝ), G t ≠ ⊤ := by
    have : ∫⁻ t in Ioi (0 : ℝ), G t =
        envVMom f c θ (envDeltaSet 1) ω + envVMom f (-c) θ (envDeltaSet 1) ω := by
      unfold envVMom
      rw [← lintegral_add_left (measurable_envJSup_mul hf c θ (envDeltaSet_countable 1) ω hc)]
      refine lintegral_congr fun t => ?_
      rw [hG]; simp only; rw [add_mul]
    rw [this]; exact (ENNReal.add_lt_top.2 ⟨h1, h2⟩).ne
  have hGfin : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), G t < ⊤ := ae_lt_top hGm hGint
  refine tendsto_integral_filter_of_dominated_convergence (fun t => (G t).toReal)
    (Eventually.of_forall fun Δ => (hcont Δ).aestronglyMeasurable) ?_
    (integrable_toReal_of_lintegral_ne_top hGm.aemeasurable hGint) ?_
  · filter_upwards [eventually_mem_nhdsWithin] with Δ hΔ
    filter_upwards [hGfin] with t ht
    rw [← toReal_enorm]
    exact ENNReal.toReal_mono ht.ne (enorm_envPhi_le f c θ Δ ω t hΔ)
  · refine ae_of_all _ fun t => ?_
    have : Continuous fun Δ : ℝ => envPhi f c θ Δ ω t := by
      unfold envPhi
      have h3 : Continuous fun Δ : ℝ => swBMAt (t + Δ) ω :=
        hc.comp (continuous_const.add continuous_id)
      have h5 : Continuous fun Δ : ℝ => swBMAt (t + Δ) ω - θ * Δ :=
        h3.sub (continuous_const.mul continuous_id)
      exact continuous_const.mul (h5.mul continuous_const)
    exact this.continuousAt.tendsto.mono_left nhdsWithin_le_nhds


theorem aemeasurable_integral_envPhi {f : ℂ → ℝ} (hf : Continuous f) (c θ Δ : ℝ) :
    AEMeasurable (fun ω => ∫ t in Ioi (0 : ℝ), envPhi f c θ Δ ω t) stdP := by
  have hw : Measurable (envWeight f) := (continuous_envWeight hf).measurable
  have h1 := aemeasurable_swBMAt_shift Δ
  have h3 : AEMeasurable (fun q : (ℕ → ℝ) × ℝ => envPhi f c θ Δ q.1 q.2)
      (stdP.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    unfold envPhi
    exact ((h1.sub_const _).mul (hw.comp measurable_snd).aemeasurable).const_mul c
  exact h3.aestronglyMeasurable.integral_prod_right'.aemeasurable

theorem envDeltaSet_subset (N : ℕ) : envDeltaSet N ⊆ envDeltaSet 1 := by
  rintro Δ ⟨h0, h1, q⟩
  refine ⟨h0, ?_, q⟩
  refine h1.trans ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    simpa using div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
      (by norm_num : (0 : ℝ) < 1) hN1

theorem eventually_envDeltaSet_lt (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ Δ ∈ envDeltaSet N, Δ < δ := by
  have h := tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)
  filter_upwards [h.eventually (gt_mem_nhds hδ)] with N hN Δ hΔ
  exact lt_of_le_of_lt hΔ.2.1 hN

theorem tendsto_biSup_biInf (Y : ℝ → ℝ) (hY : Tendsto Y (𝓝[envDeltaSet 1] 0) (𝓝 (Y 0))) :
    Tendsto (fun N : ℕ => ⨆ Δ ∈ envDeltaSet N, ENNReal.ofReal (Real.exp (Y Δ))) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (Y 0)))) ∧
    Tendsto (fun N : ℕ => ⨅ Δ ∈ envDeltaSet N, ENNReal.ofReal (Real.exp (Y Δ))) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (Y 0)))) := by
  have hg : ∀ ε > 0, ∃ δ > 0, ∀ Δ ∈ envDeltaSet 1, Δ < δ → |Y Δ - Y 0| < ε := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.1 hY ε hε
    refine ⟨δ, hδ, fun Δ hΔ hlt => ?_⟩
    have := h hΔ (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hΔ.1]; exact hlt)
    rwa [Real.dist_eq] at this
  have hcont : ∀ s : ℝ, Tendsto (fun ε : ℝ => ENNReal.ofReal (Real.exp (Y 0 + s * ε)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (Real.exp (Y 0)))) := by
    intro s
    have : Continuous fun ε : ℝ => ENNReal.ofReal (Real.exp (Y 0 + s * ε)) :=
      ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.add (continuous_const.mul continuous_id)))
    have h := (this.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using h
  constructor
  · refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun N => lt_of_lt_of_le ha
      (le_iSup₂_of_le 0 (zero_mem_envDeltaSet N) le_rfl), fun a ha => ?_⟩
    obtain ⟨ε, hεa, hε⟩ := (((hcont 1).eventually (gt_mem_nhds ha)).and
      self_mem_nhdsWithin).exists
    obtain ⟨δ, hδ, hδ'⟩ := hg ε hε
    filter_upwards [eventually_envDeltaSet_lt δ hδ] with N hN
    refine lt_of_le_of_lt (iSup₂_le fun Δ hΔ => ?_) (by simpa using hεa)
    have := hδ' Δ (envDeltaSet_subset N hΔ) (hN Δ hΔ)
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [(abs_lt.1 this).2]))
  · refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun N =>
      lt_of_le_of_lt (iInf₂_le_of_le 0 (zero_mem_envDeltaSet N) le_rfl) ha⟩
    obtain ⟨ε, hεa, hε⟩ := (((hcont (-1)).eventually (lt_mem_nhds ha)).and
      self_mem_nhdsWithin).exists
    obtain ⟨δ, hδ, hδ'⟩ := hg ε hε
    filter_upwards [eventually_envDeltaSet_lt δ hδ] with N hN
    refine lt_of_lt_of_le (by simpa [neg_one_mul, ← sub_eq_add_neg] using hεa)
      (le_iInf₂ fun Δ hΔ => ?_)
    have := hδ' Δ (envDeltaSet_subset N hΔ) (hN Δ hΔ)
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [(abs_lt.1 this).1]))

theorem envNum_eq (γ : ℝ) (f : ℂ → ℝ) : envNum γ f = ∫⁻ ω, ENNReal.ofReal (Real.exp
    (∫ t in Ioi (0 : ℝ), envPhi f (2 * π * γ) (γ / 2) 0 ω t)) ∂stdP := by
  unfold envNum
  congr 1; ext ω
  rw [integral_envPhi_zero]

theorem tendsto_envDen {f : ℂ → ℝ} (hfc : Continuous f) (hfk : HasCompactSupport f) (γ : ℝ)
    (b : Bool) : Tendsto (fun N : ℕ => envDen γ f N b) atTop (𝓝 (envNum γ f)) := by
  obtain ⟨F, hF⟩ := exists_abs_bound_of_hasCompactSupport hfc hfk
  obtain ⟨hn0, hnt⟩ := envNum_bounds hfc hfk γ
  have hS := envDeltaSet_countable 1
  have hσ : (0 : ℝ) ≤ Real.log 2 / (1 : ℕ) := by
    simpa using Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have hS0 : ∀ Δ ∈ envDeltaSet 1, 0 ≤ Δ ∧ Δ ≤ Real.log 2 / (1 : ℕ) := fun Δ h => ⟨h.1, h.2.1⟩
  have hden : ∀ N, envDen γ f N b = ∫⁻ ω, (if b then ⨆ Δ ∈ envDeltaSet N, ENNReal.ofReal (Real.exp
      (∫ t in Ioi (0 : ℝ), envPhi f (2 * π * γ) (γ / 2) Δ ω t))
      else ⨅ Δ ∈ envDeltaSet N, ENNReal.ofReal (Real.exp
      (∫ t in Ioi (0 : ℝ), envPhi f (2 * π * γ) (γ / 2) Δ ω t))) ∂stdP := by
    intro N
    unfold envDen
    congr 1; ext ω
    simp only [envFun_eq]
  have hgood : ∀ᵐ ω ∂stdP, Continuous (fun t : ℝ => swBMAt t ω) ∧
      envVMom f (2 * π * γ) (γ / 2) (envDeltaSet 1) ω < ⊤ ∧
      envVMom f (-(2 * π * γ)) (γ / 2) (envDeltaSet 1) ω < ⊤ := by
    filter_upwards [continuous_swBMAt_ae, ae_envVMom_lt_top hfc hF (2 * π * γ) (γ / 2) _ hσ hS hS0,
      ae_envVMom_lt_top hfc hF (-(2 * π * γ)) (γ / 2) _ hσ hS hS0] with ω h1 h2 h3 using ⟨h1, h2, h3⟩
  have hmeas : ∀ Δ, AEMeasurable (fun ω => ENNReal.ofReal (Real.exp
      (∫ t in Ioi (0 : ℝ), envPhi f (2 * π * γ) (γ / 2) Δ ω t))) stdP := fun Δ =>
    (ENNReal.measurable_ofReal.comp Real.measurable_exp).comp_aemeasurable
      (aemeasurable_integral_envPhi hfc _ _ Δ)
  have hlim : ∀ᵐ ω ∂stdP, Tendsto (fun N : ℕ => ⨆ Δ ∈ envDeltaSet N, ENNReal.ofReal (Real.exp
      (∫ t in Ioi (0 : ℝ), envPhi f (2 * π * γ) (γ / 2) Δ ω t))) atTop (𝓝 (ENNReal.ofReal (Real.exp
      (∫ t in Ioi (0 : ℝ), envPhi f (2 * π * γ) (γ / 2) 0 ω t)))) ∧
      Tendsto (fun N : ℕ => ⨅ Δ ∈ envDeltaSet N, ENNReal.ofReal (Real.exp
      (∫ t in Ioi (0 : ℝ), envPhi f (2 * π * γ) (γ / 2) Δ ω t))) atTop (𝓝 (ENNReal.ofReal (Real.exp
      (∫ t in Ioi (0 : ℝ), envPhi f (2 * π * γ) (γ / 2) 0 ω t)))) := by
    filter_upwards [hgood] with ω ⟨h1, h2, h3⟩
    exact tendsto_biSup_biInf (fun Δ => ∫ t in Ioi (0 : ℝ), envPhi f (2 * π * γ) (γ / 2) Δ ω t)
      (tendsto_integral_envPhi hfc _ _ ω h1 h2 h3)
  simp only [hden]
  rw [envNum_eq]
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    refine tendsto_lintegral_of_dominated_convergence' (fun ω => ENNReal.ofReal (Real.exp
      (∫ t in Ioi (0 : ℝ), envPhi f (2 * π * γ) (γ / 2) 0 ω t)))
      (fun N => AEMeasurable.biInf _ (envDeltaSet_countable N) fun Δ _ => hmeas Δ)
      (fun N => ae_of_all _ fun ω => iInf₂_le_of_le 0 (zero_mem_envDeltaSet N) le_rfl) ?_
      (hlim.mono fun ω h => h.2)
    rw [← envNum_eq]; exact hnt.ne
  · simp only [ite_true]
    refine tendsto_lintegral_of_dominated_convergence' (fun ω => ⨆ Δ ∈ envDeltaSet 1,
      ENNReal.ofReal (Real.exp (∫ t in Ioi (0 : ℝ), envPhi f (2 * π * γ) (γ / 2) Δ ω t)))
      (fun N => AEMeasurable.biSup _ (envDeltaSet_countable N) fun Δ _ => hmeas Δ)
      (fun N => ae_of_all _ fun ω => iSup₂_le fun Δ hΔ =>
        le_iSup₂_of_le Δ (envDeltaSet_subset N hΔ) le_rfl) ?_ (hlim.mono fun ω h => h.1)
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono_ae
      (ae_sup_le hfc hF (2 * π * γ) (γ / 2) _ hσ hS hS0))
      ((lintegral_envVMom_le hfc hF (2 * π * γ) (γ / 2) _ hσ hS hS0).trans_lt
        (envMomConst_lt_top _ _ _)))

/-- The envelope constants tend to `1`. -/
theorem tendsto_envConst {γ : ℝ} {f : ℂ → ℝ} (hfc : Continuous f) (hfk : HasCompactSupport f)
    (b : Bool) : Tendsto (fun N : ℕ => envConst γ f N b) atTop (𝓝 1) := by
  obtain ⟨h1, h2⟩ := envNum_bounds hfc hfk γ
  have heq : ∀ N : ℕ, envConst γ f N b = (envNum γ f).toReal / (envDen γ f N b).toReal :=
    fun N => ENNReal.toReal_div _ _
  simp_rw [heq]
  have hd : Tendsto (fun N : ℕ => (envDen γ f N b).toReal) atTop (𝓝 (envNum γ f).toReal) :=
    (ENNReal.tendsto_toReal h2.ne).comp (tendsto_envDen hfc hfk γ b)
  have hne : (envNum γ f).toReal ≠ 0 := (ENNReal.toReal_pos h1.ne' h2.ne).ne'
  have := (tendsto_const_nhds (x := (envNum γ f).toReal)).div hd hne
  rwa [div_self hne] at this

end SheffieldWang
end MatedCRT
