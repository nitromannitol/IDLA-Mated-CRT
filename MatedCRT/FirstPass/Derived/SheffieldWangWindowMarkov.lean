import MatedCRT.FirstPass.Derived.SheffieldWangConstants
import MatedCRT.FirstPass.Derived.LQGMeasureChartSmooth
import LatticeProb.Gauss.GFF

/-!
# The window of smooth approximations at one point: its mean and its Markov property

For a whole-plane Gaussian free field with pairings `hC` and circle averages `Hc`, a mollifier `f`, a point `z` and a
scale `ε₀ > 0`, the window `envWindow` is the supremum (`b = true`) or infimum (otherwise) over the scales
`ε ∈ [2^{-1/N} ε₀, ε₀]` of `exp(h̃_ε(z) − γ h_{ε₀}(z) − (γ²/2) log ε₀)`, where `h̃_ε` is the exponent of the smooth
approximation of Sheffield–Wang (2016), §3.2. Two properties of the window are used in the proof of the envelope bounds
(Sheffield–Wang (2016), proof of Theorem 1.2, p. 11), and are stated here as the interface of that proof:

* `LintegralEnvWindow`: its expectation is `1 / envConst γ f N b` (the display on p. 11 of Sheffield–Wang (2016):
  in log radius the circle averages around `z` are a Brownian motion (Proposition 2.4 (4)), and the smooth average is the
  radial integral of the circle averages);
* `IndepEnvWindowOutside`: it is independent of the circle average on `∂B_{ε₀}(z)` and of the circle averages off
  `B_{ε₀}(z)`, all recentred at the circle average on `∂B_R(0)` for `B_{ε₀}(z) ⊆ B_R(0)` (the Markov property,
  Sheffield–Wang (2016), Proposition 2.1: the window depends only on the zero-boundary part of the field in `B_{ε₀}(z)`).

Both are stated for fields whose pairings with the mollifiers are the radial integrals of the circle averages
(`RadialPairing`), the version of the field in which the pairings are determined by the circle averages for all
centres and scales at once.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open MatedCRT.LQGMeasureChart
open scoped ENNReal

namespace MatedCRT.SheffieldWang

/-- **Radial pairings**: almost surely, for every centre `z` and scale `ε > 0`, the pairing of the field with the
mollifier `f_ε(z − ·)` is the radial integral `2π ∫₀^ε h_s(z) f_ε(s) s ds` of the circle averages. -/
def RadialPairing {Ω : Type*} [MeasurableSpace Ω] (f : ℂ → ℝ) (hC : Ω → (ℂ → ℝ) → ℝ)
    (Hc : Ω → ℝ → ℂ → ℝ) (P : Measure Ω) : Prop :=
  ∀ᵐ ω ∂P, ∀ z : ℂ, ∀ ε : ℝ, 0 < ε →
    hC ω (fun x => mollScale f ε (z - x)) =
      2 * Real.pi * ∫ s in (0 : ℝ)..ε, Hc ω s z * mollScale f ε (s : ℂ) * s

/-- **The window at `z` of scale `ε₀`**: the supremum (`b = true`) or infimum (otherwise) over
`ε ∈ [2^{-1/N} ε₀, ε₀]` of `exp(h̃_ε(z) − γ h_{ε₀}(z) − (γ²/2) log ε₀)`. -/
noncomputable def envWindow (γ : ℝ) (f : ℂ → ℝ) (G : (ℂ → ℝ) → ℝ) (Hc : ℝ → ℂ → ℝ) (N : ℕ) (b : Bool)
    (ε₀ : ℝ) (z : ℂ) : ℝ≥0∞ :=
  if b then
    ⨆ ε ∈ Icc ((2 : ℝ) ^ (-(1 : ℝ) / N) * ε₀) ε₀,
      ENNReal.ofReal (Real.exp (smoothExponent γ f G ε z - (γ * Hc ε₀ z + γ ^ 2 / 2 * Real.log ε₀)))
  else
    ⨅ ε ∈ Icc ((2 : ℝ) ^ (-(1 : ℝ) / N) * ε₀) ε₀,
      ENNReal.ofReal (Real.exp (smoothExponent γ f G ε z - (γ * Hc ε₀ z + γ ^ 2 / 2 * Real.log ε₀)))

/-- **The mean of the window** (Sheffield–Wang (2016), p. 11): `E[envWindow] = 1 / envConst γ f N b`. -/
def LintegralEnvWindow : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 2 → ∀ f : ℂ → ℝ, IsMollifier f →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (hC : Ω → (ℂ → ℝ) → ℝ) (Hc : Ω → ℝ → ℂ → ℝ), LatticeProb.Gauss.IsWholePlaneGFF P hC Hc →
    RadialPairing f hC Hc P → ∀ N : ℕ, 1 ≤ N → ∀ b : Bool, ∀ ε₀ : ℝ, 0 < ε₀ → ∀ z : ℂ,
      ∫⁻ ω, envWindow γ f (hC ω) (Hc ω) N b ε₀ z ∂P = ENNReal.ofReal (envConst γ f N b)⁻¹

/-- **The Markov property of the window** (Sheffield–Wang (2016), Proposition 2.1): for `B_{ε₀}(z) ⊆ B_R(0)` and a
family `O` of circles contained in `B_R(0)` and disjoint from `B_{ε₀}(z)`, the window is independent of the circle
average on `∂B_{ε₀}(z)` and of the circle averages of `O`, all recentred at the circle average on `∂B_R(0)`. -/
def IndepEnvWindowOutside : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 2 → ∀ f : ℂ → ℝ, IsMollifier f →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (hC : Ω → (ℂ → ℝ) → ℝ) (Hc : Ω → ℝ → ℂ → ℝ), LatticeProb.Gauss.IsWholePlaneGFF P hC Hc →
    RadialPairing f hC Hc P → ∀ N : ℕ, 1 ≤ N → ∀ b : Bool, ∀ ε₀ : ℝ, 0 < ε₀ →
    ∀ (z : ℂ) (R : ℝ), ‖z‖ + ε₀ ≤ R → ∀ O : Set (ℝ × ℂ),
      (∀ p ∈ O, 0 < p.1 ∧ ‖p.2‖ + p.1 ≤ R ∧ ε₀ + p.1 ≤ ‖z - p.2‖) →
      IndepFun (fun ω => envWindow γ f (hC ω) (Hc ω) N b ε₀ z)
        (fun ω => (Hc ω ε₀ z - Hc ω R 0, fun p : O => Hc ω p.1.1 p.1.2 - Hc ω R 0)) P

end MatedCRT.SheffieldWang
