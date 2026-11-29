-- Adapted from Leonardo Bonanno's lean-formalizations (QuantumZipper/Proofs/Zipper/AreaWinSWConst.lean:
-- `swBM` and `isBrownianReal_swBM`)
import LatticeProb.Bonanno.QuantumZipper.Proofs.Probability.BMExistence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The Brownian constants of the Sheffield--Wang envelope

Source: S. Sheffield, M. Wang, *Field-measure correspondence in Liouville quantum gravity almost
surely commutes with all conformal maps simultaneously*, arXiv:1605.06171v2, p. 10 (the
constants `C̃(N)` and `C(N)`).

For a standard Brownian motion `B` on the Wiener space `(ℕ → ℝ, stdP)`, a radial profile
`f : ℂ → ℝ` and `γ : ℝ`, put `w(t) = f(e^{-t}) e^{-2t}`. The numerator is
`E exp(2πγ ∫₀^∞ B_t w(t) dt)`. The denominator is the expectation of the supremum
(`b = true`) or infimum (otherwise) over the rational `Δ ∈ [0, log 2 / N]` of
`exp(2πγ ∫₀^∞ (B_{t+Δ} − γΔ/2) w(t) dt)`. The envelope constant is their ratio.

* `swBM`, `isBrownianReal_swBM`: the fixed Wiener law.
* `envConst`: the ratio of the numerator `envNum` and the denominator `envDen`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function Real
open scoped Topology NNReal ENNReal
open LQGDimension.ExistAsm

namespace MatedCRT
namespace SheffieldWang

/-- The standard Brownian motion on the Wiener space `(ℕ → ℝ, stdP)`. -/
def swBM : ℝ≥0 → (ℕ → ℝ) → ℝ := Classical.choose QuantumZipper.BMExist.exists_isBrownianReal_stdP

theorem isBrownianReal_swBM : IsBrownianReal swBM stdP :=
  Classical.choose_spec QuantumZipper.BMExist.exists_isBrownianReal_stdP

/-- The Brownian motion at a real time (times below `0` are sent to `0`). -/
def swBMAt (t : ℝ) (ω : ℕ → ℝ) : ℝ := swBM t.toNNReal ω

/-- The radial weight `f(e^{-t}) e^{-2t}`. -/
def envWeight (f : ℂ → ℝ) (t : ℝ) : ℝ := f ((Real.exp (-t) : ℝ) : ℂ) * Real.exp (-2 * t)

/-- The rational times of the window `[0, log 2 / N]`. -/
def envDeltaSet (N : ℕ) : Set ℝ := {Δ | 0 ≤ Δ ∧ Δ ≤ Real.log 2 / N ∧ ∃ q : ℚ, (q : ℝ) = Δ}

/-- The exponent `2πγ ∫₀^∞ (B_{t+Δ} − γΔ/2) f(e^{-t}) e^{-2t} dt`. -/
def envFun (γ : ℝ) (f : ℂ → ℝ) (Δ : ℝ) (ω : ℕ → ℝ) : ℝ :=
  2 * π * γ * ∫ t in Ioi (0 : ℝ), (swBMAt (t + Δ) ω - γ * Δ / 2) * envWeight f t

/-- The numerator `E exp(2πγ ∫₀^∞ B_t f(e^{-t}) e^{-2t} dt)`. -/
def envNum (γ : ℝ) (f : ℂ → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal
    (Real.exp (2 * π * γ * ∫ t in Ioi (0 : ℝ), swBMAt t ω * envWeight f t)) ∂stdP

/-- The denominator: the expectation of the supremum (`b = true`) or infimum (otherwise) over
the rational window of `exp(2πγ ∫₀^∞ (B_{t+Δ} − γΔ/2) f(e^{-t}) e^{-2t} dt)`. -/
def envDen (γ : ℝ) (f : ℂ → ℝ) (N : ℕ) (b : Bool) : ℝ≥0∞ :=
  ∫⁻ ω, (if b then ⨆ Δ ∈ envDeltaSet N, ENNReal.ofReal (Real.exp (envFun γ f Δ ω))
    else ⨅ Δ ∈ envDeltaSet N, ENNReal.ofReal (Real.exp (envFun γ f Δ ω))) ∂stdP

/-- The envelope constant of Sheffield--Wang. -/
def envConst (γ : ℝ) (f : ℂ → ℝ) (N : ℕ) (b : Bool) : ℝ :=
  (envNum γ f / envDen γ f N b).toReal

end SheffieldWang
end MatedCRT
