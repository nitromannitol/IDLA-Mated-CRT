import MatedCRT.FirstPass.Derived.SheffieldWangSplitThin

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Thin points integrated over the plane

The thin integrand `T_z = e^{γ A_z} 1{A_z ≤ α L} (c W_z − 1)` has a modification `TH`, jointly measurable in `(ω, z)`
(the circle averages are replaced by a version `H` jointly measurable in the centre and the sample point, and the window by
its model `winModel`), equal to `T_z` almost surely at all centres simultaneously. By `E[T_z²] ≤ B` and the orthogonality
of `T_z` and `T_w` for `|z − w| ≥ 2ε`, the second moment of the integral is
`E[(∫ g TH dz)²] ≤ B ∬_{|z − w| < 2ε} |g(z)| |g(w)| dz dw ≤ B C π (2ε)² ∫ |g|`
(`LatticeProb.FiniteRange.integral_sq_integral_le`).

* `exists_thinTH`: the jointly measurable modification and the second moment bound of its integral.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function Real Metric
open scoped Topology NNReal ENNReal Interval
open LQGDimension.ExistAsm
open MatedCRT.LQGMeasureChart

set_option linter.unusedSectionVars false

namespace MatedCRT
namespace SheffieldWang

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {hC : Ω → (ℂ → ℝ) → ℝ}
  {Hc : Ω → ℝ → ℂ → ℝ} {γ : ℝ} {f : ℂ → ℝ} {N : ℕ}

/-- The jointly measurable model of the thin integrand. -/
def thinTH {Ω : Type} (γ α ε R : ℝ) (f : ℂ → ℝ) (N : ℕ) (b : Bool) (H : Ω → ℝ → ℂ → ℝ) (ω : Ω) (z : ℂ) : ℝ :=
  thinF γ (α * Real.log (R / ε)) (H ω ε z - H ω R 0) *
    (envConst γ f N b * (winModel γ f N b H ε z ω).toReal - 1)

/-- **The thin part, integrated over the plane.** -/
theorem thinTH_facts (hγ0 : 0 < γ) (hγ2 : γ < 2) (hf : IsMollifier f)
    (hGFF : LatticeProb.Gauss.IsWholePlaneGFF P hC Hc) (hrad : RadialPairing f hC Hc P) (hN : 1 ≤ N) (b : Bool)
    {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) {H : Ω → ℝ → ℂ → ℝ}
    (hHm : ∀ r, 0 < r → Measurable fun p : ℂ × Ω => H p.2 r p.1) (hHae : ∀ᵐ ω ∂P, ∀ r z, H ω r z = Hc ω r z)
    {g : ℂ → ℝ} (hgc : Continuous g) (hgs : HasCompactSupport g)
    (hgR : ∀ z, g z ≠ 0 → ‖z‖ + ε ≤ R) {α : ℝ} (hα : α ≤ 2 * γ) {C : ℝ} (hC0 : ∀ z, |g z| ≤ C) :
    (Measurable fun q : Ω × ℂ => thinTH γ α ε R f N b H q.1 q.2) ∧
      (∀ᵐ ω ∂P, ∀ z, thinTH γ α ε R f N b H ω z = thinT γ α ε R f N b hC Hc z ω) ∧
      Integrable (fun ω => (∫ z, g z * thinTH γ α ε R f N b H ω z) ^ 2) P ∧
      ∫ ω, (∫ z, g z * thinTH γ α ε R f N b H ω z) ^ 2 ∂P ≤
        thinBound γ α ε R f N b * (C * (volume : Measure ℂ).real (ball (0 : ℂ) (2 * ε)) * ∫ z, |g z|) := by
  set a : ℝ := α * Real.log (R / ε) with ha
  set c := envConst γ f N b with hc
  set TH : Ω → ℂ → ℝ := fun ω z => thinTH γ α ε R f N b H ω z with hTH
  have hmod := ae_envWindow_eq_winModel (γ := γ) hf hGFF hrad hN b hε hHae
  have hae : ∀ᵐ ω ∂P, ∀ z, TH ω z = thinT γ α ε R f N b hC Hc z ω := by
    filter_upwards [hmod, hHae] with ω h1 h2 z
    simp only [hTH, thinTH, thinT, ← h1 z, h2 ε z, h2 R 0]
  have hTm : Measurable fun q : Ω × ℂ => TH q.1 q.2 := by
    have hm1 : Measurable fun q : Ω × ℂ => H q.1 ε q.2 := (hHm ε hε).comp measurable_swap
    have hm3 : Measurable fun q : Ω × ℂ => H q.1 R 0 :=
      (hHm R hR).comp (measurable_const.prodMk measurable_fst)
    exact ((measurable_thinF γ a).comp (hm1.sub hm3)).mul
      ((measurable_const.mul (ENNReal.measurable_toReal.comp (measurable_winModel γ f N b hHm hε))).sub
        measurable_const)
  have hTae : ∀ z, ∀ᵐ ω ∂P, TH ω z = thinT γ α ε R f N b hC Hc z ω :=
    fun z => hae.mono fun ω hω => hω z
  have hgm : Measurable g := hgc.measurable
  have hgint : Integrable g := hgc.integrable_of_hasCompactSupport hgs
  have hS : MeasurableSet {p : ℂ × ℂ | ‖p.1 - p.2‖ < 2 * ε} :=
    measurableSet_lt (continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable measurable_const
  have hsq : ∀ z, g z ≠ 0 → Integrable (fun ω => TH ω z ^ 2) P := fun z hz =>
    ((integrable_thinT_sq hγ0 hγ2 hf hGFF hrad hN b hε (hgR z hz) hα).1).congr
      ((hTae z).mono fun ω hω => by beta_reduce; rw [hω])
  have hB : ∀ z, g z ≠ 0 → ∫ ω, TH ω z ^ 2 ∂P ≤ thinBound γ α ε R f N b := fun z hz => by
    rw [integral_congr_ae ((hTae z).mono fun ω hω => by rw [hω])]
    exact (integrable_thinT_sq hγ0 hγ2 hf hGFF hrad hN b hε (hgR z hz) hα).2
  have horth : ∀ z w, g z ≠ 0 → g w ≠ 0 → (z, w) ∉ {p : ℂ × ℂ | ‖p.1 - p.2‖ < 2 * ε} →
      ∫ ω, TH ω z * TH ω w ∂P = 0 := fun z w hz hw hzw => by
    have h2 : 2 * ε ≤ ‖z - w‖ := by simpa [not_lt] using hzw
    rw [integral_congr_ae ((hTae z).mp ((hTae w).mono fun ω h1 h2 => by rw [h1, h2]))]
    exact integral_thinT_mul_eq_zero hγ0 hγ2 hf hGFF hrad hN b hε (hgR z hz) (hgR w hw) h2 α
  refine ⟨hTm, hae, LatticeProb.FiniteRange.integrable_sq_integral hTm hgm hgint hsq hB, ?_⟩
  refine (LatticeProb.FiniteRange.integral_sq_integral_le hTm hgm hgint hS hsq hB horth).trans ?_
  have hbound := LatticeProb.Gauss.integral_indicator_norm_sub_lt_le hgint hC0 (2 * ε)
  exact mul_le_mul_of_nonneg_left hbound (by
    have hBn : 0 ≤ thinBound γ α ε R f N b := by
      have := hB
      unfold thinBound
      have hcpos : 0 < envConst γ f N b := envConst_pos_of_isMollifier hf N b
      positivity
    exact hBn)

end SheffieldWang
end MatedCRT
