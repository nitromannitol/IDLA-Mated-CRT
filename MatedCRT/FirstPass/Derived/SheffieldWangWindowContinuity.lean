import MatedCRT.FirstPass.Derived.LQGMeasureChartSmooth
import Mathlib

/-!
# Continuity in the scale of the smoothed field, and reduction of a window supremum to rational scales

For a bump function `f` and a function `c` of the radius (the circle average of a field about a fixed centre), the
radial integral `2π ∫₀^ε c(s) f_ε(s) s ds` of Sheffield–Wang (2016), p. 10, is, after the substitution `s = ε t`,
`2π ∫₀¹ c(ε t) f(t) t dt`; it is continuous in `ε > 0` when `c` is continuous on `(0, ∞)` and grows at most
logarithmically near `0` (dominated convergence).

* `integral_mollScale_radial_eq`: the substitution `∫₀^ε c(s) f_ε(s) s ds = ∫₀¹ c(ε t) f(t) t dt`.
* `continuousOn_radialMollIntegral`: continuity of `ε ↦ 2π ∫₀^ε c(s) f_ε(s) s ds` on `(0, ∞)`.
* `iSup_Icc_ofReal_exp_eq_iSup_rat`, `iInf_Icc_ofReal_exp_eq_iInf_rat`: the supremum and infimum over a compact
  interval of `e^{F(ε)}`, `F` continuous there, are attained along the rational points of the interval.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal Interval

namespace MatedCRT

namespace SheffieldWang

open LQGMeasureChart

/-- **The substitution `s = ε t`.** For `ε > 0`,
`∫₀^ε c(s) f_ε(s) s ds = ∫₀¹ c(ε t) f(t) t dt`. -/
theorem integral_mollScale_radial_eq (f : ℂ → ℝ) (c : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ s in (0 : ℝ)..ε, c s * mollScale f ε (s : ℂ) * s = ∫ t in (0 : ℝ)..1, c (ε * t) * f (t : ℂ) * t := by
  have h := intervalIntegral.integral_comp_mul_left
    (fun s : ℝ => c s * mollScale f ε (s : ℂ) * s) (a := 0) (b := 1) hε.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at h
  have e : ∀ t : ℝ, c (ε * t) * mollScale f ε ((ε * t : ℝ) : ℂ) * (ε * t) =
      ε⁻¹ * (c (ε * t) * f (t : ℂ) * t) := by
    intro t
    have hc : (((ε * t : ℝ) : ℂ) / (ε : ℂ)) = (t : ℂ) := by
      have : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
      push_cast
      field_simp
    simp only [mollScale, hc]
    field_simp
  simp only [e, intervalIntegral.integral_const_mul] at h
  have h2 : ε * (ε⁻¹ * ∫ t in (0 : ℝ)..1, c (ε * t) * f (t : ℂ) * t) =
      ε * ((ε⁻¹) * ∫ s in (0 : ℝ)..ε, c s * mollScale f ε (s : ℂ) * s) := by rw [h]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul, one_mul] at h2
  exact h2.symm

/-- **Continuity in the scale of the radial integral.** If `c` is continuous on `(0, ∞)` and
`|c s| ≤ C (1 + |log s|)` for `s > 0`, then `ε ↦ 2π ∫₀^ε c(s) f_ε(s) s ds` is continuous on `(0, ∞)`. -/
theorem continuousOn_radialMollIntegral {f : ℂ → ℝ} (hf : IsMollifier f) {c : ℝ → ℝ}
    (hc : ContinuousOn c (Ioi 0)) {C : ℝ} (hb : ∀ s : ℝ, 0 < s → |c s| ≤ C * (1 + |Real.log s|)) :
    ContinuousOn (fun ε : ℝ => 2 * Real.pi * ∫ s in (0 : ℝ)..ε, c s * mollScale f ε (s : ℂ) * s)
      (Ioi 0) := by
  have hfc : Continuous fun t : ℝ => f (t : ℂ) := hf.contDiff.continuous.comp Complex.continuous_ofReal
  obtain ⟨M, hM⟩ := hfc.bounded_above_of_compact_support
    (hf.hasCompactSupport.comp_isClosedEmbedding Complex.isometry_ofReal.isClosedEmbedding)
  have hM' : ∀ t : ℝ, |f (t : ℂ)| ≤ M := fun t => by simpa [Real.norm_eq_abs] using hM t
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM' 0)
  have hC0 : 0 ≤ C := by
    have := hb 1 one_pos
    simp at this
    exact (abs_nonneg _).trans this
  intro ε₀ hε₀
  have hε₀' : (0 : ℝ) < ε₀ := hε₀
  set F : ℝ → ℝ → ℝ := fun ε t => c (ε * t) * f (t : ℂ) * t with hF
  have hmeas : ∀ ε : ℝ, 0 < ε → AEStronglyMeasurable (F ε) (volume.restrict (Ι (0 : ℝ) 1)) := by
    intro ε hε
    rw [uIoc_of_le zero_le_one]
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    have h1 : ContinuousOn (fun t : ℝ => c (ε * t)) (Ioc 0 1) :=
      hc.comp (by fun_prop) fun t ht => mul_pos hε ht.1
    exact (h1.mul hfc.continuousOn).mul continuousOn_id
  have hlog : ∀ ε : ℝ, ε ∈ Ioo (ε₀ / 2) (2 * ε₀) → |Real.log ε| ≤ |Real.log ε₀| + Real.log 2 := by
    intro ε hε
    have hε0 : 0 < ε := lt_trans (half_pos hε₀') hε.1
    have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h1 : Real.log ε ≤ Real.log (2 * ε₀) := Real.log_le_log hε0 hε.2.le
    have h3 : Real.log (ε₀ / 2) ≤ Real.log ε := Real.log_le_log (half_pos hε₀') hε.1.le
    rw [Real.log_mul two_ne_zero hε₀'.ne'] at h1
    rw [Real.log_div hε₀'.ne' two_ne_zero] at h3
    rw [abs_le]
    constructor <;> cases abs_cases (Real.log ε₀) <;> linarith
  set bound : ℝ → ℝ := fun t => C * (1 + |Real.log ε₀| + Real.log 2 + |Real.log t|) * M with hbound
  have key : ContinuousAt (fun ε : ℝ => ∫ t in (0 : ℝ)..1, F ε t) ε₀ := by
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := bound) ?_ ?_ ?_ ?_
    · filter_upwards [Ioi_mem_nhds hε₀'] with ε hε using hmeas ε hε
    · filter_upwards [Ioo_mem_nhds (half_lt_self hε₀') (lt_two_mul_self hε₀')] with ε hε
      refine Filter.Eventually.of_forall fun t ht => ?_
      rw [uIoc_of_le zero_le_one] at ht
      have hε0 : 0 < ε := lt_trans (half_pos hε₀') hε.1
      have ht0 : 0 < t := ht.1
      have hl : |Real.log (ε * t)| ≤ |Real.log ε₀| + Real.log 2 + |Real.log t| := by
        rw [Real.log_mul hε0.ne' ht0.ne']
        exact (abs_add_le _ _).trans (by linarith [hlog ε hε])
      have h1 : |c (ε * t)| ≤ C * (1 + |Real.log ε₀| + Real.log 2 + |Real.log t|) :=
        (hb _ (mul_pos hε0 ht0)).trans (mul_le_mul_of_nonneg_left (by linarith) hC0)
      have h3 : |t| ≤ 1 := by rw [abs_of_pos ht0]; exact ht.2
      have hK : 0 ≤ C * (1 + |Real.log ε₀| + Real.log 2 + |Real.log t|) :=
        mul_nonneg hC0 (by positivity)
      rw [Real.norm_eq_abs, hF]
      simp only [abs_mul]
      have := mul_le_mul (mul_le_mul h1 (hM' t) (abs_nonneg _) hK) h3 (abs_nonneg _)
        (mul_nonneg hK hM0)
      simpa only [hbound, mul_one] using this
    · have hl : IntervalIntegrable (fun t : ℝ => |Real.log t|) volume 0 1 :=
        intervalIntegral.intervalIntegrable_log'.abs
      exact (((intervalIntegrable_const (c := 1 + |Real.log ε₀| + Real.log 2)).add hl).const_mul C).mul_const M
    · refine Filter.Eventually.of_forall fun t ht => ?_
      rw [uIoc_of_le zero_le_one] at ht
      have ht0 : 0 < t := ht.1
      have hcat : ContinuousAt c (ε₀ * t) := hc.continuousAt (Ioi_mem_nhds (mul_pos hε₀' ht0))
      have h1 : ContinuousAt (fun ε : ℝ => c (ε * t)) ε₀ :=
        ContinuousAt.comp (g := c) (f := fun ε : ℝ => ε * t) hcat (by fun_prop)
      exact (h1.mul continuousAt_const).mul continuousAt_const
  have hcont : ContinuousAt (fun ε : ℝ => 2 * Real.pi * ∫ t in (0 : ℝ)..1, F ε t) ε₀ :=
    continuousAt_const.mul key
  refine hcont.continuousWithinAt.congr (fun ε hε => ?_) ?_
  · show 2 * Real.pi * _ = 2 * Real.pi * _
    rw [integral_mollScale_radial_eq f c hε]
  · show 2 * Real.pi * _ = 2 * Real.pi * _
    rw [integral_mollScale_radial_eq f c hε₀']

/-- A function continuous on `[a, b]`, `a < b`, whose values at the rational points of `[a, b]` lie in a closed
set has all its values on `[a, b]` in that set. -/
theorem mem_of_rat_mem_of_continuousOn {g : ℝ → ℝ≥0∞} {a b : ℝ} (hab : a < b) (hg : ContinuousOn g (Icc a b))
    {t : Set ℝ≥0∞} (ht : IsClosed t) (hq : ∀ q : ℚ, (q : ℝ) ∈ Icc a b → g q ∈ t) {ε : ℝ} (hε : ε ∈ Icc a b) :
    g ε ∈ t := by
  have hcl : IsClosed (Icc a b ∩ g ⁻¹' t) := hg.preimage_isClosed_of_isClosed isClosed_Icc ht
  have hsub : Ioo a b ∩ range ((↑) : ℚ → ℝ) ⊆ Icc a b ∩ g ⁻¹' t := by
    rintro x ⟨hx, q, rfl⟩
    exact ⟨Ioo_subset_Icc_self hx, hq q (Ioo_subset_Icc_self hx)⟩
  have h0 : Ioo a b ⊆ closure (Ioo a b ∩ range ((↑) : ℚ → ℝ)) :=
    Dense.open_subset_closure_inter Rat.denseRange_cast isOpen_Ioo
  have h1 : Icc a b ⊆ closure (Ioo a b ∩ range ((↑) : ℚ → ℝ)) := by
    rw [← closure_Ioo hab.ne]
    exact closure_minimal h0 isClosed_closure
  exact (closure_minimal hsub hcl (h1 hε)).2

/-- The supremum over the interval `[a, b]`, `a < b`, of `e^{F ε}`, `F` continuous on `[a, b]`, is the supremum over
the rational points of the interval. -/
theorem iSup_Icc_ofReal_exp_eq_iSup_rat {F : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hF : ContinuousOn F (Icc a b)) :
    ⨆ ε ∈ Icc a b, ENNReal.ofReal (Real.exp (F ε)) =
      ⨆ (q : ℚ) (_ : (q : ℝ) ∈ Icc a b), ENNReal.ofReal (Real.exp (F q)) := by
  have hg : ContinuousOn (fun ε => ENNReal.ofReal (Real.exp (F ε))) (Icc a b) :=
    ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hF)
  refine le_antisymm (iSup₂_le fun ε hε => ?_) (iSup₂_le fun q hq => le_iSup₂ (f := fun ε (_ : ε ∈ Icc a b) =>
    ENNReal.ofReal (Real.exp (F ε))) (q : ℝ) hq)
  exact mem_of_rat_mem_of_continuousOn hab hg (isClosed_Iic (a := ⨆ (q : ℚ) (_ : (q : ℝ) ∈ Icc a b),
    ENNReal.ofReal (Real.exp (F q))))
    (fun q hq => le_iSup₂ (f := fun (q : ℚ) (_ : (q : ℝ) ∈ Icc a b) => ENNReal.ofReal (Real.exp (F q))) q hq) hε

/-- The infimum over the interval `[a, b]`, `a < b`, of `e^{F ε}`, `F` continuous on `[a, b]`, is the infimum over
the rational points of the interval. -/
theorem iInf_Icc_ofReal_exp_eq_iInf_rat {F : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hF : ContinuousOn F (Icc a b)) :
    ⨅ ε ∈ Icc a b, ENNReal.ofReal (Real.exp (F ε)) =
      ⨅ (q : ℚ) (_ : (q : ℝ) ∈ Icc a b), ENNReal.ofReal (Real.exp (F q)) := by
  have hg : ContinuousOn (fun ε => ENNReal.ofReal (Real.exp (F ε))) (Icc a b) :=
    ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hF)
  refine le_antisymm (le_iInf₂ fun q hq => iInf₂_le (f := fun ε (_ : ε ∈ Icc a b) =>
    ENNReal.ofReal (Real.exp (F ε))) (q : ℝ) hq) (le_iInf₂ fun ε hε => ?_)
  exact mem_of_rat_mem_of_continuousOn hab hg (isClosed_Ici (a := ⨅ (q : ℚ) (_ : (q : ℝ) ∈ Icc a b),
    ENNReal.ofReal (Real.exp (F q))))
    (fun q hq => iInf₂_le (f := fun (q : ℚ) (_ : (q : ℝ) ∈ Icc a b) => ENNReal.ofReal (Real.exp (F q))) q hq) hε

end SheffieldWang

end MatedCRT
