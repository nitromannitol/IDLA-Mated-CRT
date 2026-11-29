import MatedCRT.FirstPass.Derived.SheffieldWangSplitLog
import MatedCRT.FirstPass.Derived.SheffieldWangSplitDensity
import MatedCRT.FirstPass.Derived.SheffieldWangSplitMoments

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# A jointly measurable model of the window

Replacing the circle averages by a version `H` which is jointly measurable in the centre and the sample point, the
window at `(ω, z)` of scale `ε` is the explicit measurable functional `winModel` of the rational coordinates
`d ↦ H(ε e^{-d}, z) − H(ε, z)` of the radial Brownian motion. Almost surely, for all centres `z` simultaneously, the window
of the field equals this model (`ae_envWindow_eq_winModel`): this uses the logarithmic growth of the circle averages
(`ae_abs_circle_le_log`), which makes all radial paths good.

* `coordH`, `winModel`, `measurable_winModel`.
* `ae_envWindow_eq_winModel`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function Real Metric
open scoped Topology NNReal ENNReal Interval
open LQGDimension.ExistAsm
open MatedCRT.LQGMeasureChart

namespace MatedCRT
namespace SheffieldWang

/-- The rational coordinates of the radial Brownian motion at `z` of the circle averages `H`. -/
def coordH {Ω : Type*} (H : Ω → ℝ → ℂ → ℝ) (ε : ℝ) (z : ℂ) (ω : Ω) : ratTimes → ℝ :=
  fun d => H ω (ε * Real.exp (-((d : ℝ≥0) : ℝ))) z - H ω ε z

/-- The model of the window of scale `ε` at `z`. -/
def winModel {Ω : Type*} (γ : ℝ) (f : ℂ → ℝ) (N : ℕ) (b : Bool) (H : Ω → ℝ → ℂ → ℝ) (ε : ℝ) (z : ℂ)
    (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (γ ^ 2 / 2 * mollConst f)) * windowFun γ f N b (yx (coordH H ε z ω))

theorem measurable_winModel {Ω : Type*} [MeasurableSpace Ω] (γ : ℝ) (f : ℂ → ℝ) (N : ℕ) (b : Bool)
    {H : Ω → ℝ → ℂ → ℝ} (hH : ∀ r, 0 < r → Measurable fun p : ℂ × Ω => H p.2 r p.1) {ε : ℝ} (hε : 0 < ε) :
    Measurable fun q : Ω × ℂ => winModel γ f N b H ε q.2 q.1 := by
  have hc : Measurable fun q : Ω × ℂ => coordH H ε q.2 q.1 := by
    refine Measurable.of_eval fun d => ?_
    have h1 := (hH (ε * Real.exp (-((d : ℝ≥0) : ℝ))) (mul_pos hε (Real.exp_pos _))).comp
      (measurable_swap : Measurable fun q : Ω × ℂ => (q.2, q.1))
    have h2 := (hH ε hε).comp (measurable_swap : Measurable fun q : Ω × ℂ => (q.2, q.1))
    exact h1.sub h2
  exact ((measurable_windowFun γ f N b).comp hc).const_mul _

/-- **The window of the field is almost surely the model, for all centres simultaneously.** -/
theorem ae_envWindow_eq_winModel {γ : ℝ} {f : ℂ → ℝ} (hf : IsMollifier f) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {hC : Ω → (ℂ → ℝ) → ℝ} {Hc : Ω → ℝ → ℂ → ℝ}
    (hGFF : LatticeProb.Gauss.IsWholePlaneGFF P hC Hc) (hrad : RadialPairing f hC Hc P) {N : ℕ} (hN : 1 ≤ N)
    (b : Bool) {ε₀ : ℝ} (hε₀ : 0 < ε₀) {H : Ω → ℝ → ℂ → ℝ} (hHae : ∀ᵐ ω ∂P, ∀ r z, H ω r z = Hc ω r z) :
    ∀ᵐ ω ∂P, ∀ z : ℂ, envWindow γ f (hC ω) (Hc ω) N b ε₀ z = winModel γ f N b H ε₀ z ω := by
  filter_upwards [ae_abs_circle_le_log hGFF, hrad, hHae, hGFF.ae_continuousOn_circle] with ω hlog hr hH hcc z
  obtain ⟨C, hCb⟩ := hlog (⌈‖z‖⌉₊ + 1)
  have hz : z ∈ ball (0 : ℂ) ((⌈‖z‖⌉₊ + 1 : ℕ) : ℝ) := by
    rw [mem_ball_zero_iff]; push_cast; linarith [Nat.le_ceil ‖z‖]
  have hgood := goodPath_of_log_bound (Hc := Hc ω) (z := z) (C := C) (fun ρ hρ => hCb ρ hρ z hz) hcc hε₀
  refine (envWindow_eq hf γ (hC ω) (Hc ω) z (fun ε hε => hr z ε hε) hN b hε₀ hgood
    (fun u hu => by rw [Real.coe_toNNReal _ hu])).trans ?_
  unfold winModel
  congr 1
  rw [← windowFun_eq_of_good hf.contDiff.continuous hf.hasCompactSupport hgood γ N b]
  have e : (yx (coordH H ε₀ z ω)) =
      yx fun d : ratTimes => LatticeProb.Gauss.radialCircleProcess Hc ε₀ z d ω := by
    congr 1
    funext d
    simp only [coordH, LatticeProb.Gauss.radialCircleProcess, hH]
  rw [e, windowFun_yx_eq]
  rfl

end SheffieldWang
end MatedCRT
