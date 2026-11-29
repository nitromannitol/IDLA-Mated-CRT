import MatedCRT.FirstPass.Derived.SheffieldWangSplitFin
import MatedCRT.FirstPass.Derived.SheffieldWangSplitMassId
import MatedCRT.FirstPass.Derived.SheffieldWangSplitThick

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Expectations of the thick and thin masses

For the jointly measurable model `(ω, z) ↦ (Am, Wm)` of the recentred circle average and the window, put
`thickMass k ω = ∫ g κ 1{Am > a} e^{γ Am} (c Wm + 1) dz` and `thinMass k ω = ∫ g κ 1{Am ≤ a} e^{γ Am} c Wm dz`
(extended nonnegative integrals). By Tonelli and the independence of the window from the recentred circle average,
`E[thickMass] ≤ 2 κ e^{L (γ²/2 − (α − γ)²/2)} ∫ g` and `E[thinMass] ≤ κ e^{γ α L} ∫ g`.

* `thickMass`, `thinMass`.
* `lintegral_thickMass_le`, `lintegral_thinMass_lt_top`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function Real Metric
open scoped Topology NNReal ENNReal Interval
open LQGDimension.ExistAsm
open MatedCRT.LQGMeasureChart

set_option linter.unusedSectionVars false

namespace MatedCRT
namespace SheffieldWang

/-- The thick mass at the scale `2^{-k/N}`. -/
def thickMass {Ω : Type} (γ α : ℝ) (f : ℂ → ℝ) (N : ℕ) (b : Bool) (g : ℂ → ℝ) (H : Ω → ℝ → ℂ → ℝ) (R : ℝ)
    (k : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (g z * scaleK N k ^ (γ ^ 2 / 2) *
    thickF γ (α * Real.log (R / scaleK N k)) (H ω (scaleK N k) z - H ω R 0) *
    (envConst γ f N b * (winModel γ f N b H (scaleK N k) z ω).toReal + 1))

/-- The thin mass at the scale `2^{-k/N}`. -/
def thinMass {Ω : Type} (γ α : ℝ) (f : ℂ → ℝ) (N : ℕ) (b : Bool) (g : ℂ → ℝ) (H : Ω → ℝ → ℂ → ℝ) (R : ℝ)
    (k : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (g z * scaleK N k ^ (γ ^ 2 / 2) *
    thinF γ (α * Real.log (R / scaleK N k)) (H ω (scaleK N k) z - H ω R 0) *
    (envConst γ f N b * (winModel γ f N b H (scaleK N k) z ω).toReal))

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {hC : Ω → (ℂ → ℝ) → ℝ}
  {Hc : Ω → ℝ → ℂ → ℝ} {γ : ℝ} {f : ℂ → ℝ} {N : ℕ}

/-- The thin integrand times the window: `E[1{A ≤ a} e^{γ A} c W] ≤ e^{γ a}`. -/
theorem integral_thinF_mul_win_le (hγ0 : 0 < γ) (hγ2 : γ < 2) (hf : IsMollifier f)
    (hGFF : LatticeProb.Gauss.IsWholePlaneGFF P hC Hc) (hrad : RadialPairing f hC Hc P) (hN : 1 ≤ N) (b : Bool)
    {ε R : ℝ} (hε : 0 < ε) {z : ℂ} (hz : ‖z‖ + ε ≤ R) (a : ℝ) :
    Integrable (fun ω => thinF γ a (Hc ω ε z - Hc ω R 0) *
        (envConst γ f N b * (envWindow γ f (hC ω) (Hc ω) N b ε z).toReal)) P ∧
      ∫ ω, thinF γ a (Hc ω ε z - Hc ω R 0) *
        (envConst γ f N b * (envWindow γ f (hC ω) (Hc ω) N b ε z).toReal) ∂P ≤ Real.exp (γ * a) := by
  have hR : 0 < R := by linarith [norm_nonneg z]
  set c := envConst γ f N b with hc
  have hcpos : 0 < c := envConst_pos_of_isMollifier hf N b
  set W : Ω → ℝ := fun ω => (envWindow γ f (hC ω) (Hc ω) N b ε z).toReal with hW
  set A : Ω → ℝ := fun ω => Hc ω ε z - Hc ω R 0 with hA
  have hWint : Integrable W P := integrable_winReal (γ := γ) hf hGFF hrad hN b hε z
  have hWmean : ∫ ω, W ω ∂P = c⁻¹ := integral_winReal (γ := γ) hf hGFF hrad hN b hε z
  have hind : IndepFun (fun ω => c * W ω) (fun ω => thinF γ a (A ω)) P := by
    have h := indep_winReal_outside hγ0 hγ2 hf hGFF hrad hN b hε z hz (∅ : Set (ℝ × ℂ)) (by simp)
    exact h.comp (φ := fun x : ℝ => c * x)
      (ψ := fun p : ℝ × ((∅ : Set (ℝ × ℂ)) → ℝ) => thinF γ a p.1) (by fun_prop)
      ((measurable_thinF γ a).comp measurable_fst)
  have hXint : Integrable (fun ω => c * W ω) P := hWint.const_mul c
  have hYint : Integrable (fun ω => thinF γ a (A ω)) P :=
    Integrable.mono' (integrable_const (Real.exp (γ * a)))
      ((measurable_thinF γ a).comp (measurable_recentred hGFF hε hR z)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (thinF_nonneg _ _ _)]; exact thinF_le hγ0.le a _)
  have hprod : (fun ω => thinF γ a (Hc ω ε z - Hc ω R 0) * (c * (envWindow γ f (hC ω) (Hc ω) N b ε z).toReal)) =
      fun ω => (c * W ω) * thinF γ a (A ω) := funext fun ω => by simp only [hA, hW]; ring
  have hXmean : ∫ ω, c * W ω ∂P = 1 := by
    rw [integral_const_mul, hWmean]; field_simp
  have hYle : ∫ ω, thinF γ a (A ω) ∂P ≤ Real.exp (γ * a) := by
    have : ∫ ω, thinF γ a (A ω) ∂P ≤ ∫ ω, Real.exp (γ * a) ∂P :=
      integral_mono hYint (integrable_const _) fun ω => thinF_le hγ0.le a _
    simpa using this
  refine ⟨?_, ?_⟩
  · rw [hprod]; exact hind.integrable_mul hXint hYint
  · rw [hprod, hind.integral_fun_mul_eq_mul_integral hXint.aestronglyMeasurable hYint.aestronglyMeasurable, hXmean, one_mul]
    exact hYle

/-- Tonelli: the expectation of a weighted integral over the plane. -/
theorem lintegral_lintegral_le {Φ : Ω → ℂ → ℝ} (hΦm : Measurable fun q : Ω × ℂ => Φ q.1 q.2) {g : ℂ → ℝ}
    (hgm : Measurable g) (hg0 : ∀ z, 0 ≤ g z) {B : ℝ}
    (hB : ∀ z, g z ≠ 0 → ∫⁻ ω, ENNReal.ofReal (Φ ω z) ∂P ≤ ENNReal.ofReal B) :
    ∫⁻ ω, (∫⁻ z, ENNReal.ofReal (g z * Φ ω z)) ∂P ≤ ENNReal.ofReal B * ∫⁻ z, ENNReal.ofReal (g z) := by
  have hm : Measurable fun q : Ω × ℂ => ENNReal.ofReal (g q.2) * ENNReal.ofReal (Φ q.1 q.2) :=
    (ENNReal.measurable_ofReal.comp (hgm.comp measurable_snd)).mul (ENNReal.measurable_ofReal.comp hΦm)
  have e : ∀ ω z, ENNReal.ofReal (g z * Φ ω z) = ENNReal.ofReal (g z) * ENNReal.ofReal (Φ ω z) :=
    fun ω z => ENNReal.ofReal_mul (hg0 z)
  simp_rw [e]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  calc ∫⁻ z, (∫⁻ ω, ENNReal.ofReal (g z) * ENNReal.ofReal (Φ ω z) ∂P)
      ≤ ∫⁻ z, ENNReal.ofReal (g z) * ENNReal.ofReal B := by
        refine lintegral_mono fun z => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        by_cases hz : g z = 0
        · simp [hz]
        · exact mul_le_mul_right (hB z hz) _
    _ = ENNReal.ofReal B * ∫⁻ z, ENNReal.ofReal (g z) := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]

/-- The measurability of the integrand of the thick and thin masses. -/
theorem measurable_massIntegrand (γ : ℝ) (f : ℂ → ℝ) (N : ℕ) (b : Bool) {H : Ω → ℝ → ℂ → ℝ}
    (hHm : ∀ r, 0 < r → Measurable fun p : ℂ × Ω => H p.2 r p.1) {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R)
    {F : ℝ → ℝ} (hF : Measurable F) {s : ℝ} :
    Measurable fun q : Ω × ℂ => F (H q.1 ε q.2 - H q.1 R 0) *
      (envConst γ f N b * (winModel γ f N b H ε q.2 q.1).toReal + s) := by
  have hm1 : Measurable fun q : Ω × ℂ => H q.1 ε q.2 := (hHm ε hε).comp measurable_swap
  have hm3 : Measurable fun q : Ω × ℂ => H q.1 R 0 := (hHm R hR).comp (measurable_const.prodMk measurable_fst)
  exact (hF.comp (hm1.sub hm3)).mul ((measurable_const.mul
    (ENNReal.measurable_toReal.comp (measurable_winModel γ f N b hHm hε))).add measurable_const)

/-- **The first moment of the thick mass.** -/
theorem lintegral_thickMass_le (hγ0 : 0 < γ) (hγ2 : γ < 2) (hf : IsMollifier f)
    (hGFF : LatticeProb.Gauss.IsWholePlaneGFF P hC Hc) (hrad : RadialPairing f hC Hc P) (hN : 1 ≤ N) (b : Bool)
    {R : ℝ} (hR : 0 < R) {H : Ω → ℝ → ℂ → ℝ} (hHm : ∀ r, 0 < r → Measurable fun p : ℂ × Ω => H p.2 r p.1)
    (hHae : ∀ᵐ ω ∂P, ∀ r z, H ω r z = Hc ω r z) {g : ℂ → ℝ} (hgm : Measurable g) (hg0 : ∀ z, 0 ≤ g z) (k : ℕ)
    (hgR : ∀ z, g z ≠ 0 → ‖z‖ + scaleK N k ≤ R) {α : ℝ} (hα : γ ≤ α) :
    ∫⁻ ω, thickMass γ α f N b g H R k ω ∂P ≤
      ENNReal.ofReal (scaleK N k ^ (γ ^ 2 / 2) * (2 * Real.exp (Real.log (R / scaleK N k) *
        (γ ^ 2 / 2 - (α - γ) ^ 2 / 2)))) * ∫⁻ z, ENNReal.ofReal (g z) := by
  have hε := scaleK_pos N k
  set κ := scaleK N k ^ (γ ^ 2 / 2) with hκ
  have hκ0 : 0 ≤ κ := (Real.rpow_pos_of_pos hε _).le
  set Φ : Ω → ℂ → ℝ := fun ω z => κ * (thickF γ (α * Real.log (R / scaleK N k))
    (H ω (scaleK N k) z - H ω R 0) * (envConst γ f N b * (winModel γ f N b H (scaleK N k) z ω).toReal + 1))
    with hΦ
  have hΦm : Measurable fun q : Ω × ℂ => Φ q.1 q.2 :=
    measurable_const.mul (measurable_massIntegrand γ f N b hHm hε hR (measurable_thickF _ _))
  have hmod := ae_envWindow_eq_winModel (γ := γ) hf hGFF hrad hN b hε (H := H) hHae
  have e : ∀ ω, thickMass γ α f N b g H R k ω = ∫⁻ z, ENNReal.ofReal (g z * Φ ω z) := fun ω => by
    unfold thickMass
    refine lintegral_congr fun z => ?_
    simp only [hΦ]
    congr 1
    ring
  simp_rw [e]
  refine lintegral_lintegral_le hΦm hgm hg0 (B := κ * (2 * Real.exp (Real.log (R / scaleK N k) *
    (γ ^ 2 / 2 - (α - γ) ^ 2 / 2)))) fun z hz => ?_
  have hzR := hgR z hz
  obtain ⟨hint, hle⟩ := integrable_thickT hγ0 hγ2 hf hGFF hrad hN b hε hzR hα
  have hae : ∀ᵐ ω ∂P, Φ ω z = κ * thickT γ α (scaleK N k) R f N b hC Hc z ω := by
    filter_upwards [hmod, hHae] with ω h1 h2
    simp only [hΦ, thickT, ← h1 z, h2 (scaleK N k) z, h2 R 0]
  rw [lintegral_congr_ae (hae.mono fun ω hω => by rw [hω]),
    ← ofReal_integral_eq_lintegral_ofReal (hint.const_mul κ)
      (Eventually.of_forall fun ω => mul_nonneg hκ0 (mul_nonneg (thickF_nonneg _ _ _) (by
        have := integrable_winReal_sq (γ := γ) hf hGFF hrad hN b hε z
        exact add_nonneg (mul_nonneg (envConst_pos_of_isMollifier hf N b).le ENNReal.toReal_nonneg) zero_le_one)))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hle hκ0

/-- **The first moment of the thin mass is finite.** -/
theorem lintegral_thinMass_le (hγ0 : 0 < γ) (hγ2 : γ < 2) (hf : IsMollifier f)
    (hGFF : LatticeProb.Gauss.IsWholePlaneGFF P hC Hc) (hrad : RadialPairing f hC Hc P) (hN : 1 ≤ N) (b : Bool)
    {R : ℝ} (hR : 0 < R) {H : Ω → ℝ → ℂ → ℝ} (hHm : ∀ r, 0 < r → Measurable fun p : ℂ × Ω => H p.2 r p.1)
    (hHae : ∀ᵐ ω ∂P, ∀ r z, H ω r z = Hc ω r z) {g : ℂ → ℝ} (hgm : Measurable g) (hg0 : ∀ z, 0 ≤ g z) (k : ℕ)
    (hgR : ∀ z, g z ≠ 0 → ‖z‖ + scaleK N k ≤ R) (α : ℝ) :
    ∫⁻ ω, thinMass γ α f N b g H R k ω ∂P ≤
      ENNReal.ofReal (scaleK N k ^ (γ ^ 2 / 2) * Real.exp (γ * (α * Real.log (R / scaleK N k)))) *
        ∫⁻ z, ENNReal.ofReal (g z) := by
  have hε := scaleK_pos N k
  set κ := scaleK N k ^ (γ ^ 2 / 2) with hκ
  have hκ0 : 0 ≤ κ := (Real.rpow_pos_of_pos hε _).le
  set Φ : Ω → ℂ → ℝ := fun ω z => κ * (thinF γ (α * Real.log (R / scaleK N k))
    (H ω (scaleK N k) z - H ω R 0) * (envConst γ f N b * (winModel γ f N b H (scaleK N k) z ω).toReal + 0))
    with hΦ
  have hΦm : Measurable fun q : Ω × ℂ => Φ q.1 q.2 :=
    measurable_const.mul (measurable_massIntegrand γ f N b hHm hε hR (measurable_thinF _ _))
  have hmod := ae_envWindow_eq_winModel (γ := γ) hf hGFF hrad hN b hε (H := H) hHae
  have e : ∀ ω, thinMass γ α f N b g H R k ω = ∫⁻ z, ENNReal.ofReal (g z * Φ ω z) := fun ω => by
    unfold thinMass
    refine lintegral_congr fun z => ?_
    simp only [hΦ]
    congr 1
    ring
  simp_rw [e]
  refine lintegral_lintegral_le hΦm hgm hg0 (B := κ * Real.exp (γ * (α * Real.log (R / scaleK N k)))) fun z hz => ?_
  have hzR := hgR z hz
  obtain ⟨hint, hle⟩ := integral_thinF_mul_win_le hγ0 hγ2 hf hGFF hrad hN b hε hzR (α * Real.log (R / scaleK N k))
  have hae : ∀ᵐ ω ∂P, Φ ω z = κ * (thinF γ (α * Real.log (R / scaleK N k)) (Hc ω (scaleK N k) z - Hc ω R 0) *
      (envConst γ f N b * (envWindow γ f (hC ω) (Hc ω) N b (scaleK N k) z).toReal)) := by
    filter_upwards [hmod, hHae] with ω h1 h2
    simp only [hΦ, ← h1 z, h2 (scaleK N k) z, h2 R 0, add_zero]
  rw [lintegral_congr_ae (hae.mono fun ω hω => by rw [hω]),
    ← ofReal_integral_eq_lintegral_ofReal (hint.const_mul κ)
      (Eventually.of_forall fun ω => mul_nonneg hκ0 (mul_nonneg (thinF_nonneg _ _ _)
        (mul_nonneg (envConst_pos_of_isMollifier hf N b).le ENNReal.toReal_nonneg)))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hle hκ0

end SheffieldWang
end MatedCRT
