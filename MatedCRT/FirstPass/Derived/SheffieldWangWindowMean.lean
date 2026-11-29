import MatedCRT.FirstPass.Derived.SheffieldWangWindowExponent
import LatticeProb.Gauss.CircleAverageRadialBrownian

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The mean of the window of the smooth approximations

Sheffield–Wang (2016), proof of Theorem 1.2, p. 10-11. For a whole-plane Gaussian free field with radial
pairings, the window `envWindow` at `z` and scale `ε₀` is, almost surely and with `ε = ε₀ e^{-Δ}`,
`e^{γ² C / 2}` times the supremum (or infimum) over `Δ ∈ [0, log 2 / N]` of `exp (radialInt γ f y Δ)`, where
`y(u) = h_{ε₀ e^{-u}}(z) − h_{ε₀}(z)` is a Brownian motion with continuous paths (Duplantier–Sheffield (2011),
§3.1). The supremum over the real window is the supremum over the rational window by continuity in `Δ`,
and its mean is `envDen` by the uniqueness of the law of the Brownian motion on the rational times.
Since `envNum = e^{-γ² C / 2}`, the mean of the window is `1 / envConst`.

* `window_eq_const_mul`: the almost sure form of the window.
* `lintegralEnvWindow_holds`: `LintegralEnvWindow`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function Real Metric
open scoped Topology NNReal ENNReal Interval
open LQGDimension.ExistAsm
open MatedCRT.LQGMeasureChart

namespace MatedCRT
namespace SheffieldWang

/-- The scales `ε ∈ [2^{-1/N} ε₀, ε₀]` are the points `ε₀ e^{-Δ}`, `Δ ∈ [0, log 2 / N]`. -/
theorem window_image_eq {N : ℕ} (hN : 1 ≤ N) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    Icc ((2 : ℝ) ^ (-(1 : ℝ) / N) * ε₀) ε₀ =
      (fun Δ : ℝ => ε₀ * Real.exp (-Δ)) '' Icc (0 : ℝ) (Real.log 2 / N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : (2 : ℝ) ^ (-(1 : ℝ) / N) = Real.exp (-(Real.log 2 / N)) := by
    rw [Real.rpow_def_of_pos two_pos]; congr 1; ring
  ext ε
  constructor
  · rintro ⟨h1, h3⟩
    have hεpos : 0 < ε := lt_of_lt_of_le (mul_pos (by rw [h2]; exact Real.exp_pos _) hε₀) h1
    refine ⟨-Real.log (ε / ε₀), ⟨?_, ?_⟩, ?_⟩
    · have : ε / ε₀ ≤ 1 := (div_le_one hε₀).2 h3
      have := Real.log_nonpos (div_pos hεpos hε₀).le this
      linarith
    · rw [h2] at h1
      have h4 : Real.exp (-(Real.log 2 / N)) ≤ ε / ε₀ := by rw [le_div_iff₀ hε₀]; exact h1
      have := Real.log_le_log (Real.exp_pos _) h4
      rw [Real.log_exp] at this
      linarith
    · simp only [neg_neg, Real.exp_log (div_pos hεpos hε₀)]
      field_simp
  · rintro ⟨Δ, ⟨h0, hb⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [h2]
      have : Real.exp (-(Real.log 2 / N)) ≤ Real.exp (-Δ) := Real.exp_le_exp.2 (by linarith)
      nlinarith
    · have : Real.exp (-Δ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      nlinarith

theorem iSup_window_eq {N : ℕ} (hN : 1 ≤ N) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (φ : ℝ → ℝ≥0∞) :
    ⨆ ε ∈ Icc ((2 : ℝ) ^ (-(1 : ℝ) / N) * ε₀) ε₀, φ ε =
      ⨆ Δ ∈ Icc (0 : ℝ) (Real.log 2 / N), φ (ε₀ * Real.exp (-Δ)) := by
  rw [window_image_eq hN hε₀, iSup_image]

theorem iInf_window_eq {N : ℕ} (hN : 1 ≤ N) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (φ : ℝ → ℝ≥0∞) :
    ⨅ ε ∈ Icc ((2 : ℝ) ^ (-(1 : ℝ) / N) * ε₀) ε₀, φ ε =
      ⨅ Δ ∈ Icc (0 : ℝ) (Real.log 2 / N), φ (ε₀ * Real.exp (-Δ)) := by
  rw [window_image_eq hN hε₀, iInf_image]

/-- The rational window `envDeltaSet N` as a union over the rationals of the real window. -/
theorem iSup_envDeltaSet_eq (N : ℕ) (φ : ℝ → ℝ≥0∞) :
    ⨆ Δ ∈ envDeltaSet N, φ Δ =
      ⨆ (q : ℚ) (_ : (q : ℝ) ∈ Icc (0 : ℝ) (Real.log 2 / N)), φ q := by
  refine le_antisymm (iSup₂_le fun Δ hΔ => ?_) (iSup₂_le fun q hq => ?_)
  · obtain ⟨h0, hb, q, hq⟩ := hΔ
    subst hq
    exact le_iSup₂_of_le (f := fun (q : ℚ) (_ : (q : ℝ) ∈ Icc (0 : ℝ) (Real.log 2 / N)) => φ q) q
      ⟨h0, hb⟩ le_rfl
  · exact le_iSup₂_of_le (f := fun Δ (_ : Δ ∈ envDeltaSet N) => φ Δ) (q : ℝ) ⟨hq.1, hq.2, q, rfl⟩ le_rfl

theorem iInf_envDeltaSet_eq (N : ℕ) (φ : ℝ → ℝ≥0∞) :
    ⨅ Δ ∈ envDeltaSet N, φ Δ =
      ⨅ (q : ℚ) (_ : (q : ℝ) ∈ Icc (0 : ℝ) (Real.log 2 / N)), φ q := by
  refine le_antisymm (le_iInf₂ fun q hq => ?_) (le_iInf₂ fun Δ hΔ => ?_)
  · exact iInf₂_le_of_le (f := fun Δ (_ : Δ ∈ envDeltaSet N) => φ Δ) (q : ℝ) ⟨hq.1, hq.2, q, rfl⟩ le_rfl
  · obtain ⟨h0, hb, q, hq⟩ := hΔ
    subst hq
    exact iInf₂_le_of_le (f := fun (q : ℚ) (_ : (q : ℝ) ∈ Icc (0 : ℝ) (Real.log 2 / N)) => φ q) q
      ⟨h0, hb⟩ le_rfl

/-- **The window in terms of the radial Brownian motion.** If the pairings are the radial integrals of the
circle averages `Hc`, and `y(u) = Hc(ε₀ e^{-u}) − Hc(ε₀)` is a good path, then the window is `e^{γ² C / 2}` times the
supremum (or infimum) of `exp (radialInt γ f y Δ)` over the rational window. -/
theorem envWindow_eq {f : ℂ → ℝ} (hf : IsMollifier f) (γ : ℝ) (G : (ℂ → ℝ) → ℝ) (Hc : ℝ → ℂ → ℝ) (z : ℂ)
    (hrp : ∀ ε : ℝ, 0 < ε → G (fun x => mollScale f ε (z - x)) =
      2 * Real.pi * ∫ s in (0 : ℝ)..ε, Hc s z * mollScale f ε (s : ℂ) * s)
    {N : ℕ} (hN : 1 ≤ N) (b : Bool) {ε₀ : ℝ} (hε₀ : 0 < ε₀) {y : ℝ → ℝ} (hy : GoodPath y)
    (hyc : ∀ u : ℝ, 0 ≤ u → y u = Hc (ε₀ * Real.exp (-u)) z - Hc ε₀ z) :
    envWindow γ f G Hc N b ε₀ z = ENNReal.ofReal (Real.exp (γ ^ 2 / 2 * mollConst f)) *
      (if b then ⨆ Δ ∈ envDeltaSet N, ENNReal.ofReal (Real.exp (radialInt γ f y Δ))
        else ⨅ Δ ∈ envDeltaSet N, ENNReal.ofReal (Real.exp (radialInt γ f y Δ))) := by
  have hab : 0 < Real.log 2 / N := div_pos (Real.log_pos one_lt_two) (Nat.cast_pos.2 hN)
  have hF : ContinuousOn (radialInt γ f y) (Icc (0 : ℝ) (Real.log 2 / N)) :=
    (continuousOn_radialInt hf hy γ).mono Icc_subset_Ici_self
  have hexp : ∀ Δ ∈ Icc (0 : ℝ) (Real.log 2 / N),
      ENNReal.ofReal (Real.exp (smoothExponent γ f G (ε₀ * Real.exp (-Δ)) z -
        (γ * Hc ε₀ z + γ ^ 2 / 2 * Real.log ε₀))) =
      ENNReal.ofReal (Real.exp (γ ^ 2 / 2 * mollConst f)) *
        ENNReal.ofReal (Real.exp (radialInt γ f y Δ)) := by
    intro Δ hΔ
    rw [smoothExponent_window_eq hf G (fun s => Hc s z) z hrp hε₀ hy hyc γ hΔ.1, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hC0 : ENNReal.ofReal (Real.exp (γ ^ 2 / 2 * mollConst f)) ≠ 0 := by
    simp [Real.exp_pos]
  have hCt : ENNReal.ofReal (Real.exp (γ ^ 2 / 2 * mollConst f)) ≠ ⊤ := ENNReal.ofReal_ne_top
  unfold envWindow
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    rw [iInf_window_eq hN hε₀, iInf_envDeltaSet_eq,
      show (⨅ (q : ℚ) (_ : (q : ℝ) ∈ Icc (0 : ℝ) (Real.log 2 / N)),
        ENNReal.ofReal (Real.exp (radialInt γ f y q))) = ⨅ Δ ∈ Icc (0 : ℝ) (Real.log 2 / N),
        ENNReal.ofReal (Real.exp (radialInt γ f y Δ)) from
        (iInf_Icc_ofReal_exp_eq_iInf_rat hab hF).symm]
    simp only [ENNReal.mul_iInf_of_ne hC0 hCt]
    exact iInf_congr fun Δ => iInf_congr fun hΔ => hexp Δ hΔ
  · simp only [ite_true]
    rw [iSup_window_eq hN hε₀, iSup_envDeltaSet_eq,
      show (⨆ (q : ℚ) (_ : (q : ℝ) ∈ Icc (0 : ℝ) (Real.log 2 / N)),
        ENNReal.ofReal (Real.exp (radialInt γ f y q))) = ⨆ Δ ∈ Icc (0 : ℝ) (Real.log 2 / N),
        ENNReal.ofReal (Real.exp (radialInt γ f y Δ)) from
        (iSup_Icc_ofReal_exp_eq_iSup_rat hab hF).symm]
    simp only [ENNReal.mul_iSup]
    exact iSup_congr fun Δ => iSup_congr fun hΔ => hexp Δ hΔ

/-- **The window is almost surely a measurable functional of the rational coordinates of the radial Brownian
motion**: `envWindow = e^{γ² C / 2} · windowFun (y)`. -/
theorem envWindow_ae_eq {γ : ℝ} {f : ℂ → ℝ} (hf : IsMollifier f) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {hC : Ω → (ℂ → ℝ) → ℝ} {Hc : Ω → ℝ → ℂ → ℝ}
    (hGFF : LatticeProb.Gauss.IsWholePlaneGFF P hC Hc) (hrad : RadialPairing f hC Hc P) {N : ℕ} (hN : 1 ≤ N)
    (b : Bool) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (z : ℂ) :
    ∀ᵐ ω ∂P, envWindow γ f (hC ω) (Hc ω) N b ε₀ z =
      ENNReal.ofReal (Real.exp (γ ^ 2 / 2 * mollConst f)) *
        windowFun γ f N b (yx fun d : ratTimes => LatticeProb.Gauss.radialCircleProcess Hc ε₀ z d ω) := by
  have hfc : Continuous f := hf.contDiff.continuous
  have hfk : HasCompactSupport f := hf.hasCompactSupport
  have hB := hGFF.isPreBrownianReal_radialCircleProcess hε₀ z
  have hcont : ∀ᵐ ω ∂P, Continuous fun t : ℝ => LatticeProb.Gauss.radialCircleProcess Hc ε₀ z t.toNNReal ω :=
    (hGFF.ae_continuous_radialCircleProcess hε₀ z).mono fun ω h => h.comp continuous_real_toNNReal
  filter_upwards [ae_goodPath hB hcont, hrad] with ω hω hr
  rw [envWindow_eq hf γ (hC ω) (Hc ω) z (fun ε hε => hr z ε hε) hN b hε₀ hω (fun u hu => by
    unfold LatticeProb.Gauss.radialCircleProcess
    rw [Real.coe_toNNReal _ hu]), windowFun_yx_eq, windowFun_eq_of_good hfc hfk hω]

/-- **The window in terms of the radial Brownian motion, almost surely**: `envWindow = e^{γ² C / 2}` times the
supremum or infimum over the rational window of `exp (radialInt)` of the path `u ↦ h_{ε₀ e^{-u}}(z) − h_{ε₀}(z)`. -/
theorem envWindow_ae_eq_sform {γ : ℝ} {f : ℂ → ℝ} (hf : IsMollifier f) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {hC : Ω → (ℂ → ℝ) → ℝ} {Hc : Ω → ℝ → ℂ → ℝ}
    (hGFF : LatticeProb.Gauss.IsWholePlaneGFF P hC Hc) (hrad : RadialPairing f hC Hc P) {N : ℕ} (hN : 1 ≤ N)
    (b : Bool) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (z : ℂ) :
    ∀ᵐ ω ∂P, envWindow γ f (hC ω) (Hc ω) N b ε₀ z =
      ENNReal.ofReal (Real.exp (γ ^ 2 / 2 * mollConst f)) *
        (if b then ⨆ Δ ∈ envDeltaSet N, ENNReal.ofReal (Real.exp (radialInt γ f
            (fun t : ℝ => LatticeProb.Gauss.radialCircleProcess Hc ε₀ z t.toNNReal ω) Δ))
          else ⨅ Δ ∈ envDeltaSet N, ENNReal.ofReal (Real.exp (radialInt γ f
            (fun t : ℝ => LatticeProb.Gauss.radialCircleProcess Hc ε₀ z t.toNNReal ω) Δ))) := by
  have hB := hGFF.isPreBrownianReal_radialCircleProcess hε₀ z
  have hcont : ∀ᵐ ω ∂P, Continuous fun t : ℝ => LatticeProb.Gauss.radialCircleProcess Hc ε₀ z t.toNNReal ω :=
    (hGFF.ae_continuous_radialCircleProcess hε₀ z).mono fun ω h => h.comp continuous_real_toNNReal
  filter_upwards [ae_goodPath hB hcont, hrad] with ω hω hr
  refine envWindow_eq hf γ (hC ω) (Hc ω) z (fun ε hε => hr z ε hε) hN b hε₀ hω ?_
  intro u hu
  unfold LatticeProb.Gauss.radialCircleProcess
  rw [Real.coe_toNNReal _ hu]

/-- **The mean of the window, for every `γ`** (Sheffield–Wang (2016), p. 11): for a whole-plane Gaussian free
field with radial pairings, `E[envWindow] = 1 / envConst γ f N b`. -/
theorem lintegral_envWindow_eq {γ : ℝ} {f : ℂ → ℝ} (hf : IsMollifier f) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {hC : Ω → (ℂ → ℝ) → ℝ} {Hc : Ω → ℝ → ℂ → ℝ}
    (hGFF : LatticeProb.Gauss.IsWholePlaneGFF P hC Hc) (hrad : RadialPairing f hC Hc P) {N : ℕ} (hN : 1 ≤ N)
    (b : Bool) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (z : ℂ) :
    ∫⁻ ω, envWindow γ f (hC ω) (Hc ω) N b ε₀ z ∂P = ENNReal.ofReal (envConst γ f N b)⁻¹ := by
  have hfc : Continuous f := hf.contDiff.continuous
  have hfk : HasCompactSupport f := hf.hasCompactSupport
  have hB := hGFF.isPreBrownianReal_radialCircleProcess hε₀ z
  have hcont : ∀ᵐ ω ∂P, Continuous fun t : ℝ => LatticeProb.Gauss.radialCircleProcess Hc ε₀ z t.toNNReal ω :=
    (hGFF.ae_continuous_radialCircleProcess hε₀ z).mono fun ω h => h.comp continuous_real_toNNReal
  have hae := envWindow_ae_eq_sform (γ := γ) hf hGFF hrad hN b hε₀ z
  have hd := envDen_bounds hfc hfk γ N b
  have hdpos : 0 < (envDen γ f N b).toReal := ENNReal.toReal_pos hd.1.ne' hd.2.ne
  have hconst := envConst_eq_exp_div hfc hfk γ N b
  have h1 : Real.exp (-(γ ^ 2 * mollConst f) / 2) = (Real.exp (γ ^ 2 / 2 * mollConst f))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  calc ∫⁻ ω, envWindow γ f (hC ω) (Hc ω) N b ε₀ z ∂P
      = ∫⁻ ω, ENNReal.ofReal (Real.exp (γ ^ 2 / 2 * mollConst f)) *
        (if b then ⨆ Δ ∈ envDeltaSet N, ENNReal.ofReal (Real.exp (radialInt γ f
            (fun t : ℝ => LatticeProb.Gauss.radialCircleProcess Hc ε₀ z t.toNNReal ω) Δ))
          else ⨅ Δ ∈ envDeltaSet N, ENNReal.ofReal (Real.exp (radialInt γ f
            (fun t : ℝ => LatticeProb.Gauss.radialCircleProcess Hc ε₀ z t.toNNReal ω) Δ))) ∂P :=
        lintegral_congr_ae hae
    _ = ENNReal.ofReal (Real.exp (γ ^ 2 / 2 * mollConst f)) * envDen γ f N b := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_windowFun_path hB hcont hfc hfk γ N b]
    _ = ENNReal.ofReal (envConst γ f N b)⁻¹ := by
        rw [hconst, h1, inv_div, div_inv_eq_mul,
          ENNReal.ofReal_mul hdpos.le, ENNReal.ofReal_toReal hd.2.ne, mul_comm]

/-- **The mean of the window** (Sheffield–Wang (2016), p. 11): for a whole-plane Gaussian free field with radial
pairings, `E[envWindow] = 1 / envConst γ f N b`. -/
theorem lintegralEnvWindow_holds : LintegralEnvWindow := by
  intro γ _ _ f hf Ω _ P hP hC Hc hGFF hrad N hN b ε₀ hε₀ z
  have := hP
  exact lintegral_envWindow_eq hf hGFF hrad hN b hε₀ z

end SheffieldWang
end MatedCRT
