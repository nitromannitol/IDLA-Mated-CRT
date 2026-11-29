import MatedCRT.FirstPass.Derived.SheffieldWangWindowMean
import LatticeProb.Gauss.CircleAverageCovariance
import LatticeProb.Gauss.UncorrelatedIndependence

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The window is independent of the field outside the disc

Sheffield–Wang (2016), proof of Theorem 1.2, p. 11, and Proposition 2.1 (the Markov property). The window
at `z` of scale `ε₀` is almost surely a measurable functional of the radial Brownian motion
`u ↦ h_{ε₀ e^{-u}}(z) − h_{ε₀}(z)` at the rational times (`envWindow_ae_eq`). The circle averages recentred at
`∂B_R(0)` form a centred Gaussian family; the increments `h_r(z) − h_{ε₀}(z)`, `r ≤ ε₀`, are uncorrelated with
the recentred average on `∂B_{ε₀}(z)` and with the recentred averages on circles in `B_R(0)` disjoint from
`B_{ε₀}(z)`, since the averaged logarithmic potential is constant in the radius `r ≤ ε₀`
(`covariance_recentred_circle`). Uncorrelated Gaussian families are independent.

* `indepEnvWindowOutside_holds`: `IndepEnvWindowOutside`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function Real Metric
open scoped Topology NNReal ENNReal Interval
open LQGDimension.ExistAsm
open MatedCRT.LQGMeasureChart
open LatticeProb.Gauss

namespace MatedCRT
namespace SheffieldWang

/-- **The Markov property of the window** (Sheffield–Wang (2016), Proposition 2.1): the window is independent of
the circle average on `∂B_{ε₀}(z)` and of the circle averages of `O`, all recentred at the circle average on
`∂B_R(0)`. -/
theorem indepEnvWindowOutside_holds : IndepEnvWindowOutside := by
  intro γ _ _ f hf Ω _ P hP hC Hc hGFF hrad N hN b ε₀ hε₀ z R hzR O hO
  have := hP
  have hR : 0 < R := by linarith [norm_nonneg z]
  have hz0 : ‖z‖ + ε₀ ≤ R := hzR
  -- the inner increments and the outer recentred averages
  set A : ratTimes → Ω → ℝ := fun d => radialCircleProcess Hc ε₀ z d with hA
  set Bf : Unit ⊕ O → Ω → ℝ := Sum.elim (fun _ ω => Hc ω ε₀ z - Hc ω R 0)
    (fun p ω => Hc ω p.1.1 p.1.2 - Hc ω R 0) with hBf
  have hAspan : ∀ d, A d ∈ Submodule.span ℝ (Set.range fun (o : GFFObservable.Admissible) ω =>
      o.1.eval (hC ω) (Hc ω)) := fun d =>
    hGFF.circle_sub_mem_span (mul_pos hε₀ (Real.exp_pos _)) hε₀ z z
  have hBspan : ∀ t, Bf t ∈ Submodule.span ℝ (Set.range fun (o : GFFObservable.Admissible) ω =>
      o.1.eval (hC ω) (Hc ω)) := by
    rintro (t | p)
    · exact hGFF.circle_sub_mem_span hε₀ hR z 0
    · exact hGFF.circle_sub_mem_span (hO p p.2).1 hR p.1.2 0
  have hcov : ∀ d t, cov[A d, Bf t; P] = 0 := by
    intro d t
    have hr0 : 0 < ε₀ * Real.exp (-(d : ℝ)) := mul_pos hε₀ (Real.exp_pos _)
    have hrle : ε₀ * Real.exp (-(d : ℝ)) ≤ ε₀ :=
      mul_le_of_le_one_right hε₀.le (Real.exp_le_one_iff.2 (by simp))
    have hz1 : ‖z‖ + ε₀ * Real.exp (-(d : ℝ)) ≤ R := by linarith
    have hAeq : A d = fun ω => (Hc ω (ε₀ * Real.exp (-(d : ℝ))) z - Hc ω R 0) - (Hc ω ε₀ z - Hc ω R 0) := by
      funext ω; simp only [hA, radialCircleProcess]; ring
    have m1 := hGFF.memLp_two_circle_sub hr0 hR z 0
    have m0 := hGFF.memLp_two_circle_sub hε₀ hR z 0
    rcases t with t | p
    · show cov[A d, fun ω => Hc ω ε₀ z - Hc ω R 0; P] = 0
      rw [hAeq, covariance_fun_sub_left m1 m0 m0, hGFF.covariance_recentred_circle hr0 hε₀ hz1 hz0,
        hGFF.covariance_recentred_circle hε₀ hε₀ hz0 hz0, circlePairPotential_self_center hr0.le,
        circlePairPotential_self_center hε₀.le, max_eq_left hrle, max_self]
      ring
    · obtain ⟨hs, hw, hzw⟩ := hO p p.2
      have mp := hGFF.memLp_two_circle_sub hs hR p.1.2 0
      show cov[A d, fun ω => Hc ω p.1.1 p.1.2 - Hc ω R 0; P] = 0
      rw [hAeq, covariance_fun_sub_left m1 m0 mp, hGFF.covariance_recentred_circle hr0 hs hz1 (by linarith),
        hGFF.covariance_recentred_circle hε₀ hs hz0 (by linarith),
        circlePairPotential_of_add_le hr0 hs.le (by linarith),
        circlePairPotential_of_add_le hε₀ hs.le hzw]
      ring
  have key := LatticeProb.GaussIndep.indepFun_of_mem_span_of_covariance_eq_zero hGFF.isGaussianProcess hAspan hBspan hcov
  have key2 := key.comp (φ := id) (ψ := fun g : Unit ⊕ O → ℝ => (g (Sum.inl ()), fun p : O => g (Sum.inr p)))
    measurable_id (by fun_prop)
  have hg : Measurable fun x : ratTimes → ℝ =>
      ENNReal.ofReal (Real.exp (γ ^ 2 / 2 * mollConst f)) * windowFun γ f N b (yx x) :=
    (measurable_windowFun γ f N b).const_mul _
  have key3 := key2.comp (φ := fun x : ratTimes → ℝ =>
      ENNReal.ofReal (Real.exp (γ ^ 2 / 2 * mollConst f)) * windowFun γ f N b (yx x)) hg measurable_id
  refine key3.congr ?_ Filter.EventuallyEq.rfl
  exact (envWindow_ae_eq hf hGFF hrad hN b hε₀ z).mono fun ω hω => hω.symm

end SheffieldWang
end MatedCRT
