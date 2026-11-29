import MatedCRT.FirstPass.Derived.SheffieldWangSplitMass
import MatedCRT.FirstPass.Derived.SheffieldWangSplitThinInt

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The masses of the envelope and of the circle approximation at the scale `2^{-k/N}`

Fix a sample point at which the circle averages `Hc` agree with a version `H`, continuous in the centre, and the window of every
centre equals its finite model. Then, with `κ = ε^{γ²/2}`, `ε = 2^{-k/N}`, `A_z = H(ε, z) − H(R, 0)`, `W_z` the model window,
`V = e^{γ Hc(R, 0)}` and `c = envConst γ f N b`,
`c · ∫ g d(envelope) = V ∫ g κ e^{γ A_z} (c W_z) dz`, `∫ g d(lqgApprox) = V ∫ g κ e^{γ A_z} dz`.

* `mass_env_eq`, `mass_lqg_eq`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function Real Metric
open scoped Topology NNReal ENNReal Interval
open LQGDimension.ExistAsm
open MatedCRT.LQGMeasureChart

set_option linter.unusedSectionVars false

namespace MatedCRT
namespace SheffieldWang

variable {Ω : Type} [MeasurableSpace Ω]

/-- The density of an envelope is the density of the circle approximation times the window. -/
theorem envMeasure_eq (γ : ℝ) (f : ℂ → ℝ) (G : (ℂ → ℝ) → ℝ) (Hc : ℝ → ℂ → ℝ) (N k : ℕ) (b : Bool) :
    (if b then envSup γ f Set.univ G N k else envInf γ f Set.univ G N k) =
      volume.withDensity fun z => ENNReal.ofReal (Real.exp (γ * Hc (scaleK N k) z +
        γ ^ 2 / 2 * Real.log (scaleK N k))) * envWindow γ f G Hc N b (scaleK N k) z := by
  cases b
  · simp only [Bool.false_eq_true, ite_false, envInf]
    congr 1
    funext z
    simp only [subset_univ, ite_true]
    exact envInf_density_eq γ f G Hc N k z
  · simp only [ite_true, envSup]
    congr 1
    funext z
    simp only [subset_univ, ite_true]
    exact envSup_density_eq γ f G Hc N k z

theorem exp_decomp (γ ε x y : ℝ) (hε : 0 < ε) :
    Real.exp (γ * x + γ ^ 2 / 2 * Real.log ε) =
      Real.exp (γ * y) * (ε ^ (γ ^ 2 / 2) * Real.exp (γ * (x - y))) := by
  rw [Real.rpow_def_of_pos hε, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- **The mass of the envelope.** -/
theorem mass_env_eq {γ : ℝ} {f : ℂ → ℝ} {N : ℕ} (b : Bool) (k : ℕ) (R : ℝ) {g : ℂ → ℝ} (hgm : Measurable g)
    (hg0 : ∀ z, 0 ≤ g z) (hc0 : 0 ≤ envConst γ f N b) {hC : Ω → (ℂ → ℝ) → ℝ} {Hc H : Ω → ℝ → ℂ → ℝ} (ω : Ω)
    (hH : ∀ r z, H ω r z = Hc ω r z) (hHc : Measurable (H ω (scaleK N k)))
    (hWm : Measurable fun z => winModel γ f N b H (scaleK N k) z ω)
    (hW : ∀ z, envWindow γ f (hC ω) (Hc ω) N b (scaleK N k) z = winModel γ f N b H (scaleK N k) z ω)
    (hfin : ∀ z, winModel γ f N b H (scaleK N k) z ω < ⊤) :
    ENNReal.ofReal (envConst γ f N b) *
        ∫⁻ z, ENNReal.ofReal (g z) ∂(if b then envSup γ f Set.univ (hC ω) N k else envInf γ f Set.univ (hC ω) N k) =
      ENNReal.ofReal (Real.exp (γ * Hc ω R 0)) *
        ∫⁻ z, ENNReal.ofReal (g z * scaleK N k ^ (γ ^ 2 / 2) * Real.exp (γ * (H ω (scaleK N k) z - H ω R 0)) *
          (envConst γ f N b * (winModel γ f N b H (scaleK N k) z ω).toReal)) := by
  have hε := scaleK_pos N k
  have hgam : AEMeasurable (fun z => ENNReal.ofReal (g z)) volume := (ENNReal.measurable_ofReal.comp hgm).aemeasurable
  have hρ : (fun z => ENNReal.ofReal (Real.exp (γ * Hc ω (scaleK N k) z + γ ^ 2 / 2 * Real.log (scaleK N k))) *
      envWindow γ f (hC ω) (Hc ω) N b (scaleK N k) z) =
      fun z => ENNReal.ofReal (Real.exp (γ * H ω (scaleK N k) z + γ ^ 2 / 2 * Real.log (scaleK N k))) *
        winModel γ f N b H (scaleK N k) z ω := funext fun z => by rw [hW z, hH]
  rw [envMeasure_eq γ f (hC ω) (Hc ω) N k b]
  have hρm : AEMeasurable (fun z => ENNReal.ofReal (Real.exp (γ * Hc ω (scaleK N k) z +
      γ ^ 2 / 2 * Real.log (scaleK N k))) * envWindow γ f (hC ω) (Hc ω) N b (scaleK N k) z) volume := by
    rw [hρ]
    exact ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.mul hHc).add measurable_const))).mul hWm).aemeasurable
  rw [lintegral_withDensity_eq_lintegral_mul₀ hρm hgam,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply]
  have hgz := hg0 z
  have hκ : 0 ≤ scaleK N k ^ (γ ^ 2 / 2) := (Real.rpow_pos_of_pos hε _).le
  have he1 : 0 < Real.exp (γ * Hc ω R 0) := Real.exp_pos _
  have he2 : 0 < Real.exp (γ * (Hc ω (scaleK N k) z - Hc ω R 0)) := Real.exp_pos _
  have hW0 : 0 ≤ (winModel γ f N b H (scaleK N k) z ω).toReal := ENNReal.toReal_nonneg
  have hdec := exp_decomp γ (scaleK N k) (Hc ω (scaleK N k) z) (Hc ω R 0) hε
  rw [hW z]
  conv_lhs => rw [← ENNReal.ofReal_toReal (hfin z).ne]
  simp only [hH]
  rw [hdec]
  simp only [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hgz hκ) he2.le), ENNReal.ofReal_mul hκ, ENNReal.ofReal_mul hgz,
    ENNReal.ofReal_mul he1.le, ENNReal.ofReal_mul hc0, ENNReal.ofReal_mul (mul_nonneg hgz hκ)]
  ring

/-- **The mass of the circle approximation.** -/
theorem mass_lqg_eq {γ : ℝ} {N : ℕ} (k : ℕ) (R : ℝ) {g : ℂ → ℝ} (hgm : Measurable g) (hg0 : ∀ z, 0 ≤ g z)
    {Hc H : Ω → ℝ → ℂ → ℝ} (ω : Ω) (hH : ∀ r z, H ω r z = Hc ω r z) (hHc : Measurable (H ω (scaleK N k))) :
    ∫⁻ z, ENNReal.ofReal (g z) ∂(LatticeProb.LQG.lqgApprox γ (Hc ω) (scaleK N k)) =
      ENNReal.ofReal (Real.exp (γ * Hc ω R 0)) *
        ∫⁻ z, ENNReal.ofReal (g z * scaleK N k ^ (γ ^ 2 / 2) * Real.exp (γ * (H ω (scaleK N k) z - H ω R 0))) := by
  have hε := scaleK_pos N k
  have hgam : AEMeasurable (fun z => ENNReal.ofReal (g z)) volume := (ENNReal.measurable_ofReal.comp hgm).aemeasurable
  unfold LatticeProb.LQG.lqgApprox
  have hρm : AEMeasurable (fun z => ENNReal.ofReal (scaleK N k ^ (γ ^ 2 / 2) * Real.exp (γ * Hc ω (scaleK N k) z)))
      volume := by
    have : (fun z => ENNReal.ofReal (scaleK N k ^ (γ ^ 2 / 2) * Real.exp (γ * Hc ω (scaleK N k) z))) =
        fun z => ENNReal.ofReal (scaleK N k ^ (γ ^ 2 / 2) * Real.exp (γ * H ω (scaleK N k) z)) :=
      funext fun z => by rw [hH]
    rw [this]
    exact (ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul hHc)))).aemeasurable
  rw [lintegral_withDensity_eq_lintegral_mul₀ hρm hgam,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply]
  have hgz := hg0 z
  have hκ : 0 ≤ scaleK N k ^ (γ ^ 2 / 2) := (Real.rpow_pos_of_pos hε _).le
  have he1 : 0 < Real.exp (γ * Hc ω R 0) := Real.exp_pos _
  have he2 : 0 < Real.exp (γ * (Hc ω (scaleK N k) z - Hc ω R 0)) := Real.exp_pos _
  have hdec : Real.exp (γ * Hc ω (scaleK N k) z) = Real.exp (γ * Hc ω R 0) *
      Real.exp (γ * (Hc ω (scaleK N k) z - Hc ω R 0)) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [hH]
  rw [hdec]
  simp only [ENNReal.ofReal_mul (mul_nonneg hgz hκ), ENNReal.ofReal_mul hκ, ENNReal.ofReal_mul hgz,
    ENNReal.ofReal_mul he1.le]
  ring

end SheffieldWang
end MatedCRT
