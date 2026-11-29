import MatedCRT.FirstPass.Derived.SheffieldWangWindowMarkov
import HarmonicBalls.Defs.LQG

/-!
# Window limits of the whole-plane Gaussian free field

The statement from which the envelope bounds of Sheffield–Wang (2016, proof of Theorem 1.2, pp. 10-11) on a disc
are deduced by the Markov property and the mean value property of harmonic functions: for a whole-plane Gaussian
free field with pairings `hC` and circle averages `Hc`, almost surely the circle approximations of the LQG measure
converge vaguely along `2^{-k}` to a measure `μ`, and for every `N ≥ 1` the measures
`C̃(N) sup_{ε ∈ [2^{-(k+1)/N}, 2^{-k/N}]} e^{h̃_ε(z)} dz` (resp. with `inf` and `C(N)`) converge to `μ` when tested
against nonnegative continuous functions with compact support. The test functions are compared as lower integrals,
so that no integrability is needed.

* `WholePlaneWindowLimits`: the statement, for `0 < γ < 2` and a mollifier `f`, for every field with the pairings
  `hC` the radial integrals of the circle averages `Hc` (`RadialPairing`).
-/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MatedCRT.SheffieldWang

/-- **Whole-plane window limits** (Sheffield–Wang (2016), proof of Theorem 1.2, p. 11, "as in the proof of
Theorem 1.1"): for `0 < γ < 2` and a mollifier `f`, every whole-plane Gaussian free field with pairings `hC`
and circle averages `Hc` such that `hC` is the radial integral of `Hc` has almost surely a measure `μ`, the
vague limit of the circle approximations, such that for every `N ≥ 1` and `b : Bool` the envelope measures
(`b = true`: supremum, otherwise infimum), multiplied by `envConst γ f N b`, converge to `μ` against every
nonnegative continuous function with compact support. -/
def WholePlaneWindowLimits : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 2 → ∀ f : ℂ → ℝ, LQGMeasureChart.IsMollifier f →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (hC : Ω → (ℂ → ℝ) → ℝ) (Hc : Ω → ℝ → ℂ → ℝ), LatticeProb.Gauss.IsWholePlaneGFF P hC Hc →
    RadialPairing f hC Hc P →
    ∀ᵐ ω ∂P, ∃ μ : Measure ℂ, HarmonicBalls.IsLQGLimit γ (Hc ω) μ ∧
      ∀ N : ℕ, 1 ≤ N → ∀ b : Bool, ∀ g : ℂ → ℝ, Continuous g → HasCompactSupport g → (∀ z, 0 ≤ g z) →
        Tendsto (fun k : ℕ => ENNReal.ofReal (envConst γ f N b) *
            ∫⁻ z, ENNReal.ofReal (g z) ∂(cond b (LQGMeasureChart.envSup γ f Set.univ (hC ω) N k)
              (LQGMeasureChart.envInf γ f Set.univ (hC ω) N k)))
          atTop (𝓝 (∫⁻ z, ENNReal.ofReal (g z) ∂μ))

end MatedCRT.SheffieldWang
