import MatedCRT.FirstPass.Derived.LQGMeasureChartMarkovCircle
import MatedCRT.FirstPass.Derived.LQGMeasureChartPerturb
import MatedCRT.FirstPass.Derived.SheffieldWangWindowMarkov

/-!
# The pairings of a whole-plane field with the mollifiers are radial integrals of its circle averages

For a whole-plane Gaussian free field `X` valued in distributions, with pairings `hC` and circle averages `Hc` given
as functions of the sample, the identity `RadialPairing` of the window estimates (the pairing with `f_ε(z - ·)` is
`2π ∫₀^ε Hc(s, z) f_ε(s) s ds`, for all centres and scales at once) holds almost surely as soon as `hC` is the
pairing of `X` and `Hc(r, z)` is almost surely the circle average of `X` for each `(r, z)` and continuous in
`(r, z)`. The proof compares the continuous version `Hc` with the circle average of `X`, a continuous function of
`(r, z)` for a scale regular field, and uses the radial identity `pairing_eq_setIntegral_circleAvg`.

* `MatedCRT.SheffieldWang.radialPairing_of_wholePlaneGFF`: the statement.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric
open scoped Real

namespace MatedCRT.SheffieldWang

open LQGMetric LQGMeasureChart ConeAreaCovariance

/-- **The pairings of a whole-plane field with the mollifiers are the radial integrals of its circle averages.** -/
theorem radialPairing_of_wholePlaneGFF {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → DistC} (hX : LQGMetric.IsWholePlaneGFF X P) {hC : Ω → (ℂ → ℝ) → ℝ}
    {Hc : Ω → ℝ → ℂ → ℝ} (hpair : ∀ (ω : Ω) (φ : TestC), hC ω φ = X ω φ)
    (hcirc : ∀ r : ℝ, 0 < r → ∀ z : ℂ, (fun ω => Hc ω r z) =ᵐ[P] fun ω => circleAvg (X ω) r z)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun p : ℝ × ℂ => Hc ω p.1 p.2) (Ioi 0 ×ˢ univ))
    {f : ℂ → ℝ} (hf : IsMollifier f) : RadialPairing f hC Hc P := by
  have hHc : ∀ᵐ ω ∂P, EqOn (fun p : ℝ × ℂ => Hc ω p.1 p.2)
      (fun p : ℝ × ℂ => circleAvg (X ω) p.1 p.2) (Ioi 0 ×ˢ univ) := by
    refine ae_eqOn_of_continuousOn (isOpen_Ioi.prod isOpen_univ) hcont ?_ fun p hp => hcirc p.1 hp.1 p.2
    filter_upwards [ae_scaleRegular_wp hX] with ω hω
    exact continuousOn_circleAvg_of_scaleRegular hω
  filter_upwards [hHc, ae_scaleRegular_wp hX, ae_abs_circleAvg_le_log hX] with ω h1 h2 h3
  intro z ε hε
  set φ : ℂ → ℝ := fun x => mollScale f ε (z - x) with hφ
  have hφd : ContDiff ℝ (⊤ : ℕ∞) φ :=
    contDiff_const.mul (hf.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hφc : HasCompactSupport φ := hasCompactSupport_mollScale_sub hf hε z
  let T : TestC := ⟨φ, hφd, hφc, subset_univ _⟩
  have hT : ∀ x, T x = φ x := fun _ => rfl
  have hrad : ∀ w : ℂ, T w = T (z + ((‖w - z‖ : ℝ) : ℂ)) := by
    intro w
    rw [hT, hT]
    simp only [hφ, mollScale]
    congr 1
    refine hf.radial _ _ ?_
    simp [norm_sub_rev]
  have hsupp : ∀ x, ε ≤ ‖x - z‖ → φ x = 0 := by
    intro x hx
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have := tsupport_mollScale_sub_subset hf hε z h
    rw [mem_ball, dist_eq_norm] at this
    linarith
  have hsuppr : ∀ r : ℝ, ε ≤ r → T (z + (r : ℂ)) = 0 := by
    intro r hr
    rw [hT]
    refine hsupp _ ?_
    simpa [Complex.norm_real, abs_of_nonneg (hε.le.trans hr)] using hr
  obtain ⟨C, hCb⟩ := h3 (⌈‖z‖⌉₊ + 2)
  have hb : ∀ ρ : ℝ, 0 < ρ → ∀ w ∈ closedBall z 1, |circleAvg (X ω) ρ w| ≤ C * (1 + |Real.log ρ|) := by
    intro ρ hρ w hw
    refine hCb ρ hρ w ?_
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball_zero_iff]
    have h4 : ‖z‖ ≤ ⌈‖z‖⌉₊ := Nat.le_ceil _
    have h5 : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
      have := norm_add_le (w - z) z
      simpa using this
    push_cast
    linarith
  have h4 := (pairing_eq_setIntegral_circleAvg h2 hb T hrad (fun r hr => hsuppr r hr)).2
  have e0 : hC ω φ = X ω T := hpair ω T
  rw [e0, h4]
  have hzero : ∀ r ∈ Ioi (0 : ℝ) \ Ioc 0 ε, 2 * π * r * T (z + (r : ℂ)) * circleAvg (X ω) r z = 0 := by
    intro r hr
    rw [hsuppr r (not_lt.1 fun hlt => hr.2 ⟨hr.1, hlt.le⟩)]
    ring
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self hzero,
    ← intervalIntegral.integral_of_le hε.le, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le hε.le] at hr
  rcases hr.1.eq_or_lt with h0 | hpos
  · rw [← h0]
    simp
  · have hH : Hc ω r z = circleAvg (X ω) r z :=
      h1 (show (r, z) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℂ) from ⟨hpos, mem_univ _⟩)
    have hTm : T (z + (r : ℂ)) = mollScale f ε (r : ℂ) := by
      rw [hT]
      simp only [hφ, mollScale]
      congr 1
      refine hf.radial _ _ ?_
      simp
    simp only [hH, hTm]
    ring

end MatedCRT.SheffieldWang
