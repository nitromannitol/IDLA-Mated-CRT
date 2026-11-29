import MatedCRT.FirstPass.Derived.LQGMeasureChartMarkovCircle

/-!
# Uniqueness of the continuous circle-average process

A continuous circle-average process of a distribution on a disc (`IsCircleProcess`, Sheffield–Wang (2016),
Proposition 2.4 and p. 10) is determined by the distribution: two such processes agree at every pair `(s, z)`
with `B̄_s(z)` inside the disc. The pairings against the radial test functions supported in an annulus around `z`
determine `s ↦ hc(s, z)` as a continuous function on `(0, ε)`.

* `MatedCRT.LQGMeasureChart.isCircleProcess_unique`: the uniqueness statement.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric

namespace MatedCRT

namespace LQGMeasureChart

/-- A smooth function of the radius, vanishing near `0`, is a smooth function on the plane. -/
theorem contDiff_comp_norm {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : tsupport φ ⊆ Ioi 0) :
    ContDiff ℝ (⊤ : ℕ∞) fun w : ℂ => φ ‖w‖ := by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : w = 0
  · subst hw
    have h0 : (0 : ℝ) ∉ tsupport φ := fun h => lt_irrefl (0 : ℝ) (show (0 : ℝ) < 0 from hs h)
    have hmem : (tsupport φ)ᶜ ∈ 𝓝 ‖(0 : ℂ)‖ :=
      (isClosed_tsupport φ).isOpen_compl.mem_nhds (by simpa using h0)
    have hev : ∀ᶠ x : ℂ in 𝓝 0, ‖x‖ ∈ (tsupport φ)ᶜ := (continuous_norm.tendsto (0 : ℂ)).eventually_mem hmem
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hev] with x hx
    exact image_eq_zero_of_notMem_tsupport hx
  · exact hφ.contDiffAt.comp w (contDiffAt_norm ℝ hw)

/-- **Uniqueness of the circle-average process of a distribution on a disc.** -/
theorem isCircleProcess_unique {c : ℂ} {r : ℝ} {g : LQGMetric.DistOn (disc c r)}
    {hc hc' : ℝ → ℂ → ℝ} (h : IsCircleProcess c r g hc) (h' : IsCircleProcess c r g hc') {s : ℝ}
    {z : ℂ} (hs : 0 < s) (hz : closedBall z s ⊆ ball c r) : hc s z = hc' s z := by
  have hd : dist z c + s < r := (closedBall_subset_ball_iff_dist_add_lt hs.le).1 hz
  set ε : ℝ := (r - dist z c + s) / 2 with hε
  have hsε : s < ε := by rw [hε]; linarith
  have hε0 : 0 < ε := hs.trans hsε
  have hzε : closedBall z ε ⊆ ball c r :=
    (closedBall_subset_ball_iff_dist_add_lt hε0.le).2 (by rw [hε]; linarith)
  -- continuity in the radius
  have hcont : ∀ k : ℝ → ℂ → ℝ, IsCircleProcess c r g k → ContinuousOn (fun t => k t z) (Ioc 0 ε) := by
    intro k hk
    have hm : MapsTo (fun t : ℝ => (t, z)) (Ioc 0 ε) {p : ℝ × ℂ | 0 < p.1 ∧ closedBall p.2 p.1 ⊆ ball c r} :=
      fun t ht => ⟨ht.1, (closedBall_subset_closedBall ht.2).trans hzε⟩
    exact hk.1.comp (by fun_prop) hm
  set G : ℝ → ℝ := fun t => (hc t z - hc' t z) * t with hG
  have hGc : ContinuousOn G (Ioo 0 ε) :=
    (((hcont hc h).sub (hcont hc' h')).mul continuousOn_id).mono Ioo_subset_Ioc_self
  -- testing against radial functions
  have htest : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 ε →
      ∫ x, φ x • G x = 0 := by
    intro φ hφ hφc hφs
    have hv : ContDiff ℝ (⊤ : ℕ∞) fun w : ℂ => φ ‖w‖ :=
      contDiff_comp_norm hφ (hφs.trans Ioo_subset_Ioi_self)
    have hvs : tsupport (fun w : ℂ => φ ‖w‖) ⊆ ball 0 ε := by
      have h1 : tsupport (fun w : ℂ => φ ‖w‖) ⊆ norm ⁻¹' tsupport φ :=
        closure_minimal (fun w hw => subset_closure hw) (isClosed_tsupport φ |>.preimage continuous_norm)
      intro w hw
      have := hφs (h1 hw)
      rw [mem_ball_zero_iff]
      exact this.2
    have hrad : ∀ w w' : ℂ, ‖w‖ = ‖w'‖ → (fun w : ℂ => φ ‖w‖) w = (fun w : ℂ => φ ‖w‖) w' := by
      intro w w' hww
      simp only [hww]
    have e1 := h.2 z ε hε0 hzε _ hv hrad hvs
    have e2 := h'.2 z ε hε0 hzε _ hv hrad hvs
    set K := tsupport φ with hK
    have hKc : IsCompact K := hφc.isCompact
    have hint : ∀ k : ℝ → ℂ → ℝ, IsCircleProcess c r g k →
        IntegrableOn (fun t => k t z * φ t * t) (Ioc 0 ε) := by
      intro k hk
      have hk1 : ContinuousOn (fun t => k t z * φ t * t) (Ioc 0 ε) :=
        ((hcont k hk).mul hφ.continuous.continuousOn).mul continuousOn_id
      have hmem : K ⊆ Ioc 0 ε := fun t ht => ⟨(hφs ht).1, (hφs ht).2.le⟩
      refine IntegrableOn.of_forall_sdiff_eq_zero (s := K) ((hk1.mono hmem).integrableOn_compact hKc)
        measurableSet_Ioc fun t ht => ?_
      rw [image_eq_zero_of_notMem_tsupport (f := φ) ht.2]; ring
    have hsub : 2 * Real.pi * ∫ t in (0 : ℝ)..ε, (hc t z - hc' t z) * φ t * t = 0 := by
      have e3 : ∀ k : ℝ → ℂ → ℝ, ∫ t in (0 : ℝ)..ε, k t z * (fun w : ℂ => φ ‖w‖) (t : ℂ) * t =
          ∫ t in (0 : ℝ)..ε, k t z * φ t * t := by
        intro k
        rw [intervalIntegral.integral_of_le hε0.le, intervalIntegral.integral_of_le hε0.le]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
      rw [e3 hc] at e1
      rw [e3 hc'] at e2
      have e4 : ∫ t in (0 : ℝ)..ε, (hc t z - hc' t z) * φ t * t =
          (∫ t in (0 : ℝ)..ε, hc t z * φ t * t) - ∫ t in (0 : ℝ)..ε, hc' t z * φ t * t := by
        rw [← intervalIntegral.integral_sub
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hε0.le).2 (hint hc h))
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hε0.le).2 (hint hc' h'))]
        congr 1
        funext t
        ring
      rw [e4, mul_sub, ← e1, ← e2, sub_self]
    have hI : ∫ t in Ioc 0 ε, φ t * G t = 0 := by
      rw [intervalIntegral.integral_of_le hε0.le] at hsub
      have hp : (2 * Real.pi) ≠ 0 := by positivity
      have h2 := (mul_eq_zero.1 hsub).resolve_left hp
      calc ∫ t in Ioc 0 ε, φ t * G t = ∫ t in Ioc 0 ε, (hc t z - hc' t z) * φ t * t :=
            setIntegral_congr_fun measurableSet_Ioc fun t _ => by simp only [hG]; ring
        _ = 0 := h2
    rw [← hI]
    symm
    simp only [smul_eq_mul]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    have : t ∉ tsupport φ := fun htt => ht ⟨(hφs htt).1, (hφs htt).2.le⟩
    rw [image_eq_zero_of_notMem_tsupport this, zero_mul]
  have hae : ∀ᵐ x ∂volume, x ∈ Ioo 0 ε → G x = 0 :=
    isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hGc.locallyIntegrableOn measurableSet_Ioo) fun φ hφ hφc hφs => htest φ hφ hφc hφs
  have hzero : EqOn G 0 (Ioo 0 ε) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioo hGc continuousOn_const
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae] with x hx hxU
    exact hx hxU
  have := hzero ⟨hs, hsε⟩
  simp only [hG, Pi.zero_apply] at this
  have h2 := (mul_eq_zero.1 this).resolve_right hs.ne'
  linarith

end LQGMeasureChart

end MatedCRT
