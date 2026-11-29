import MatedCRT.FirstPass.Derived.SheffieldWangSplitModel

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Finiteness of the window at all centres

On a good path, `radialInt` is continuous in `Δ` on the compact window `[0, log 2 / N]`, hence bounded, so the
supremum and the infimum over the window of `exp (radialInt)` are finite. Almost surely all radial paths are good,
so the window of the field is finite at every centre.

* `windowFun_lt_top`: finiteness of the functional of a good path.
* `ae_envWindow_lt_top_all`: almost surely the window is finite at every centre.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function Real Metric
open scoped Topology NNReal ENNReal Interval
open LQGDimension.ExistAsm
open MatedCRT.LQGMeasureChart

namespace MatedCRT
namespace SheffieldWang

theorem windowFun_lt_top {f : ℂ → ℝ} (hf : IsMollifier f) {y : ℝ → ℝ} (hy : GoodPath y) (γ : ℝ) (N : ℕ) (b : Bool) :
    windowFun γ f N b y < ⊤ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Real.log 2 / N)).exists_bound_of_continuousOn
    ((continuousOn_radialInt hf hy γ).mono Icc_subset_Ici_self)
  have hle : ∀ Δ ∈ envDeltaSet N, ENNReal.ofReal (Real.exp (radialInt γ f y Δ)) ≤ ENNReal.ofReal (Real.exp M) := by
    intro Δ hΔ
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := hM Δ ⟨hΔ.1, hΔ.2.1⟩
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := Real.exp M))
  rw [windowFun_eq_of_good hf.contDiff.continuous hf.hasCompactSupport hy γ N b]
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    exact (iInf₂_le_of_le 0 (zero_mem_envDeltaSet N) le_rfl).trans (hle 0 (zero_mem_envDeltaSet N))
  · simp only [ite_true]
    exact iSup₂_le fun Δ hΔ => hle Δ hΔ

/-- Almost surely, the window of the field is finite at every centre. -/
theorem ae_envWindow_lt_top_all {γ : ℝ} {f : ℂ → ℝ} (hf : IsMollifier f) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {hC : Ω → (ℂ → ℝ) → ℝ} {Hc : Ω → ℝ → ℂ → ℝ}
    (hGFF : LatticeProb.Gauss.IsWholePlaneGFF P hC Hc) (hrad : RadialPairing f hC Hc P) {N : ℕ} (hN : 1 ≤ N)
    (b : Bool) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∀ᵐ ω ∂P, ∀ z : ℂ, envWindow γ f (hC ω) (Hc ω) N b ε₀ z < ⊤ := by
  filter_upwards [ae_abs_circle_le_log hGFF, hrad, hGFF.ae_continuousOn_circle] with ω hlog hr hcc z
  obtain ⟨C, hCb⟩ := hlog (⌈‖z‖⌉₊ + 1)
  have hz : z ∈ ball (0 : ℂ) ((⌈‖z‖⌉₊ + 1 : ℕ) : ℝ) := by
    rw [mem_ball_zero_iff]; push_cast; linarith [Nat.le_ceil ‖z‖]
  have hgood := goodPath_of_log_bound (Hc := Hc ω) (z := z) (C := C) (fun ρ hρ => hCb ρ hρ z hz) hcc hε₀
  rw [envWindow_eq hf γ (hC ω) (Hc ω) z (fun ε hε => hr z ε hε) hN b hε₀ hgood
    (fun u hu => by rw [Real.coe_toNNReal _ hu]),
    ← windowFun_eq_of_good hf.contDiff.continuous hf.hasCompactSupport hgood γ N b]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (windowFun_lt_top hf hgood γ N b)

end SheffieldWang
end MatedCRT
