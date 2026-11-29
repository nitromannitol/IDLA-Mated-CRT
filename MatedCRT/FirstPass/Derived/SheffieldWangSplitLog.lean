import MatedCRT.FirstPass.Derived.LQGMeasureChartMarkovCircle
import MatedCRT.FirstPass.Derived.SheffieldWangWindowIndep
import HarmonicBalls.Proofs.GFF.BonannoNormalizedVersion
import HarmonicBalls.FirstPass.LPBridge.M1

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Logarithmic growth of the circle averages, and good paths for every centre

For a whole-plane Gaussian free field with circle averages `Hc`, almost surely, for every `R`, there is `C`
with `|Hc ρ w| ≤ C (1 + |log ρ|)` for all `ρ > 0` and `|w| < R` (Dubédat–Falconet–Gwynne–Pfeffer–Sun,
arXiv:1905.00380, Lemma 2.2, through the Bonanno model of the field). Hence almost surely, for every centre
`z` and every scale `ε₀`, the radial Brownian motion `y(u) = Hc(ε₀ e^{-u}, z) − Hc(ε₀, z)` is a good path
(`GoodPath`), so the window at `z` is the functional `windowFun` of this path at all centres simultaneously.

* `ae_abs_circle_le_log`: the logarithmic bound.
* `goodPath_of_log_bound`: good paths.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function Real Metric
open scoped Topology NNReal ENNReal Interval

namespace MatedCRT
namespace SheffieldWang

/-- **Logarithmic growth of the circle averages of a whole-plane Gaussian free field**, uniformly on bounded
sets of centres. -/
theorem ae_abs_circle_le_log {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {hC : Ω → (ℂ → ℝ) → ℝ}
    {Hc : Ω → ℝ → ℂ → ℝ} (hh : LatticeProb.Gauss.IsWholePlaneGFF P hC Hc) :
    ∀ᵐ ω ∂P, ∀ R : ℕ, ∃ C : ℝ, ∀ ρ : ℝ, 0 < ρ → ∀ w ∈ ball (0 : ℂ) R,
      |Hc ω ρ w| ≤ C * (1 + |Real.log ρ|) := by
  have hHB := (HarmonicBalls.LPBridge.isWholePlaneGFF_iff P hC Hc).2 hh
  have hN := hHB.reconstructedGFF_normalized
  have hX : LQGMetric.IsWholePlaneGFF (HarmonicBalls.reconstructedGFF hC) P := hN.1
  have h1 := LQGMeasureChart.ae_abs_circleAvg_le_log hX
  have hsr := MatedCRT.ConeAreaCovariance.ae_scaleRegular_wp hX
  have h2 : ∀ᵐ ω ∂P, EqOn (fun p : ℝ × ℂ => Hc ω p.1 p.2)
      (fun p : ℝ × ℂ => LQGMetric.circleAvg (HarmonicBalls.reconstructedGFF hC ω) p.1 p.2)
      (Ioi 0 ×ˢ univ) :=
    LQGMeasureChart.ae_eqOn_of_continuousOn (isOpen_Ioi.prod isOpen_univ) hh.ae_continuousOn_circle
      (hsr.mono fun ω h => MatedCRT.ConeAreaCovariance.continuousOn_circleAvg_of_scaleRegular h)
      (fun p hp => hHB.ae_circleAvg_reconstructedGFF (show 0 < p.1 from hp.1) p.2)
  filter_upwards [h1, h2] with ω hω1 hω2 R
  obtain ⟨C, hC'⟩ := hω1 R
  refine ⟨C, fun ρ hρ w hw => ?_⟩
  have : Hc ω ρ w = LQGMetric.circleAvg (HarmonicBalls.reconstructedGFF hC ω) ρ w := hω2 (show ((ρ, w) : ℝ × ℂ) ∈ Ioi 0 ×ˢ univ from ⟨hρ, mem_univ w⟩)
  rw [this]
  exact hC' ρ hρ w hw

/-- **Good paths from the logarithmic bound.** If `|Hc ρ z| ≤ C (1 + |log ρ|)` for all `ρ > 0` and `Hc` is continuous
on `(0, ∞) × ℂ`, then `u ↦ Hc(ε₀ e^{-u}, z) − Hc(ε₀, z)` is a good path. -/
theorem goodPath_of_log_bound {Hc : ℝ → ℂ → ℝ} {z : ℂ} {C : ℝ}
    (hbound : ∀ ρ : ℝ, 0 < ρ → |Hc ρ z| ≤ C * (1 + |Real.log ρ|))
    (hcont : ContinuousOn (fun p : ℝ × ℂ => Hc p.1 p.2) (Ioi 0 ×ˢ univ)) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    GoodPath fun t : ℝ => Hc (ε₀ * Real.exp (-(t.toNNReal : ℝ))) z - Hc ε₀ z := by
  have hC0 : 0 ≤ C := by
    have h := hbound 1 one_pos
    simp only [Real.log_one, abs_zero, add_zero, mul_one] at h
    exact (abs_nonneg _).trans h
  have hpos : ∀ t : ℝ, 0 < ε₀ * Real.exp (-(t.toNNReal : ℝ)) := fun t => mul_pos hε₀ (Real.exp_pos _)
  have hcy : Continuous fun t : ℝ => Hc (ε₀ * Real.exp (-(t.toNNReal : ℝ))) z - Hc ε₀ z := by
    have h1 : Continuous fun t : ℝ => ((ε₀ * Real.exp (-(t.toNNReal : ℝ)), z) : ℝ × ℂ) := by fun_prop
    exact (hcont.comp_continuous h1 fun t => ⟨hpos t, mem_univ z⟩).sub continuous_const
  refine ⟨hcy, ?_⟩
  set C₁ : ℝ := C * (2 + 2 * |Real.log ε₀|) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hbd : ∀ u : ℝ, 0 < u →
      ‖(Hc (ε₀ * Real.exp (-(u.toNNReal : ℝ))) z - Hc ε₀ z) * Real.exp (-2 * u)‖ ≤ (C₁ + C) * Real.exp (-1 * u) := by
    intro u hu
    rw [Real.coe_toNNReal _ hu.le, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hlog : |Real.log (ε₀ * Real.exp (-u))| ≤ |Real.log ε₀| + u := by
      rw [Real.log_mul hε₀.ne' (Real.exp_pos _).ne', Real.log_exp]
      exact (abs_add_le _ _).trans (by rw [abs_neg, abs_of_pos hu])
    have h1 : |Hc (ε₀ * Real.exp (-u)) z - Hc ε₀ z| ≤ C₁ + C * u := by
      calc |Hc (ε₀ * Real.exp (-u)) z - Hc ε₀ z| ≤ |Hc (ε₀ * Real.exp (-u)) z| + |Hc ε₀ z| := abs_sub _ _
        _ ≤ C * (1 + |Real.log (ε₀ * Real.exp (-u))|) + C * (1 + |Real.log ε₀|) :=
            add_le_add (hbound _ (mul_pos hε₀ (Real.exp_pos _))) (hbound _ hε₀)
        _ ≤ C * (1 + (|Real.log ε₀| + u)) + C * (1 + |Real.log ε₀|) := by
            gcongr
        _ = C₁ + C * u := by rw [hC₁]; ring
    have h2 : (1 + u) * Real.exp (-2 * u) ≤ Real.exp (-1 * u) := by
      have h3 := Real.add_one_le_exp u
      have e : Real.exp (-2 * u) = Real.exp (-1 * u) * Real.exp (-u) := by
        rw [← Real.exp_add]; congr 1; ring
      have e2 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
      rw [e]
      nlinarith [Real.exp_pos (-1 * u), Real.exp_pos (-u), mul_pos (Real.exp_pos (-1 * u)) (Real.exp_pos (-u))]
    calc |Hc (ε₀ * Real.exp (-u)) z - Hc ε₀ z| * Real.exp (-2 * u) ≤ (C₁ + C * u) * Real.exp (-2 * u) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ (C₁ + C) * ((1 + u) * Real.exp (-2 * u)) := by
          have : C₁ + C * u ≤ (C₁ + C) * (1 + u) := by nlinarith [mul_nonneg hC₁0 hu.le]
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ ≤ (C₁ + C) * Real.exp (-1 * u) := mul_le_mul_of_nonneg_left h2 (by positivity)
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 (b := 1) one_pos).const_mul (C₁ + C))
    (hcy.mul (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact hbd u hu

end SheffieldWang
end MatedCRT
