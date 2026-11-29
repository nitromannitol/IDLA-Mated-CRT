import LatticeProb.Bonanno.QuantumZipper.LQG.Measures

/-!
# Vague convergence from convergence of lower integrals of nonnegative test functions

If the masses `c · ∫⁻ ofReal g dν_k` of the nonnegative continuous functions `g` with compact support in an open set
`U` converge to `∫⁻ ofReal g dμ`, with `μ` locally finite and `c > 0`, then `ν_k` converges vaguely in `U` to
`c⁻¹ μ|_U`: the signed test functions are split in positive and negative parts, and the masses are eventually finite
because their limits are.

* `MatedCRT.SheffieldWang.isVagueLimitOn_of_lintegral_tendsto`: the statement.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace MatedCRT.SheffieldWang

/-- The integral of a function with finite positive and negative lower integrals. -/
theorem integral_eq_toReal_sub {ν : Measure ℂ} {g : ℂ → ℝ} (hg : Continuous g)
    (hA : ∫⁻ z, ENNReal.ofReal (max (g z) 0) ∂ν ≠ ⊤) (hB : ∫⁻ z, ENNReal.ofReal (max (-g z) 0) ∂ν ≠ ⊤) :
    ∫ z, g z ∂ν = (∫⁻ z, ENNReal.ofReal (max (g z) 0) ∂ν).toReal -
      (∫⁻ z, ENNReal.ofReal (max (-g z) 0) ∂ν).toReal := by
  have hpc : Continuous fun z => max (g z) 0 := hg.max continuous_const
  have hnc : Continuous fun z => max (-g z) 0 := hg.neg.max continuous_const
  have hpi : Integrable (fun z => max (g z) 0) ν :=
    (lintegral_ofReal_ne_top_iff_integrable hpc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => le_max_right _ _)).1 hA
  have hni : Integrable (fun z => max (-g z) 0) ν :=
    (lintegral_ofReal_ne_top_iff_integrable hnc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => le_max_right _ _)).1 hB
  have e : g = fun z => max (g z) 0 - max (-g z) 0 := by
    funext z
    rcases le_total (g z) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring
  have e1 : ∫ z, max (g z) 0 ∂ν = (∫⁻ z, ENNReal.ofReal (max (g z) 0) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (f := fun z => max (g z) 0)
      (Filter.Eventually.of_forall fun z => le_max_right _ _) hpc.aestronglyMeasurable
  have e2 : ∫ z, max (-g z) 0 ∂ν = (∫⁻ z, ENNReal.ofReal (max (-g z) 0) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (f := fun z => max (-g z) 0)
      (Filter.Eventually.of_forall fun z => le_max_right _ _) hnc.aestronglyMeasurable
  have e3 : ∫ z, g z ∂ν = ∫ z, (max (g z) 0 - max (-g z) 0) ∂ν := by rw [← e]
  rw [e3, integral_sub hpi hni, e1, e2]

/-- **Vague convergence from convergence of the masses of nonnegative test functions.** -/
theorem isVagueLimitOn_of_lintegral_tendsto {U : Set ℂ} (hU : IsOpen U) {νs : ℕ → Measure ℂ}
    {μ : Measure ℂ} [IsLocallyFiniteMeasure μ] {K : ℝ} (hK : 0 < K)
    (h : ∀ g : ℂ → ℝ, Continuous g → HasCompactSupport g → tsupport g ⊆ U → (∀ z, 0 ≤ g z) →
      Tendsto (fun k => ENNReal.ofReal K * ∫⁻ z, ENNReal.ofReal (g z) ∂νs k) atTop
        (𝓝 (∫⁻ z, ENNReal.ofReal (g z) ∂μ))) :
    QuantumZipper.IsVagueLimitOn U νs (ENNReal.ofReal K⁻¹ • μ.restrict U) := by
  have hc0 : ENNReal.ofReal K ≠ 0 := by simpa using hK
  have hct : ENNReal.ofReal K ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨?_, fun K' hK' _ => ?_, fun g hg hgc hgU => ?_⟩
  · rw [Measure.smul_apply, Measure.restrict_apply hU.measurableSet.compl, compl_inter_self]
    simp
  · rw [Measure.smul_apply]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((Measure.restrict_apply_le U K').trans_lt hK'.measure_lt_top)
  · set gp : ℂ → ℝ := fun z => max (g z) 0 with hgp
    set gn : ℂ → ℝ := fun z => max (-g z) 0 with hgn
    have hpc : Continuous gp := hg.max continuous_const
    have hnc : Continuous gn := hg.neg.max continuous_const
    have hpk : HasCompactSupport gp := hgc.comp_left (g := fun x => max x 0) (by simp)
    have hnk : HasCompactSupport gn := hgc.neg.comp_left (g := fun x => max x 0) (by simp)
    have hps : tsupport gp ⊆ U := (tsupport_comp_subset (g := fun x : ℝ => max x 0) (by simp) g).trans hgU
    have hns : tsupport gn ⊆ U := by
      refine (tsupport_comp_subset (g := fun x : ℝ => max x 0) (by simp) (fun z => -g z)).trans ?_
      rw [show (fun z => -g z) = -g from rfl, tsupport_neg]
      exact hgU
    have hp := h gp hpc hpk hps fun z => le_max_right _ _
    have hn := h gn hnc hnk hns fun z => le_max_right _ _
    have ha : ∫⁻ z, ENNReal.ofReal (gp z) ∂μ ≠ ⊤ :=
      ((lintegral_ofReal_ne_top_iff_integrable hpc.aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => le_max_right _ _)).2
        (hpc.integrable_of_hasCompactSupport hpk))
    have hb : ∫⁻ z, ENNReal.ofReal (gn z) ∂μ ≠ ⊤ :=
      ((lintegral_ofReal_ne_top_iff_integrable hnc.aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => le_max_right _ _)).2
        (hnc.integrable_of_hasCompactSupport hnk))
    have hinvt : (ENNReal.ofReal K)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hc0
    have hp' : Tendsto (fun k => ∫⁻ z, ENNReal.ofReal (gp z) ∂νs k) atTop
        (𝓝 ((ENNReal.ofReal K)⁻¹ * ∫⁻ z, ENNReal.ofReal (gp z) ∂μ)) := by
      refine (ENNReal.Tendsto.const_mul hp (Or.inr hinvt)).congr fun k => ?_
      rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul]
    have hn' : Tendsto (fun k => ∫⁻ z, ENNReal.ofReal (gn z) ∂νs k) atTop
        (𝓝 ((ENNReal.ofReal K)⁻¹ * ∫⁻ z, ENNReal.ofReal (gn z) ∂μ)) := by
      refine (ENNReal.Tendsto.const_mul hn (Or.inr hinvt)).congr fun k => ?_
      rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul]
    have hlt1 : (ENNReal.ofReal K)⁻¹ * ∫⁻ z, ENNReal.ofReal (gp z) ∂μ < ⊤ :=
      ENNReal.mul_lt_top hinvt.lt_top ha.lt_top
    have hlt2 : (ENNReal.ofReal K)⁻¹ * ∫⁻ z, ENNReal.ofReal (gn z) ∂μ < ⊤ :=
      ENNReal.mul_lt_top hinvt.lt_top hb.lt_top
    have hev : ∀ᶠ k in atTop, ∫⁻ z, ENNReal.ofReal (gp z) ∂νs k ≠ ⊤ ∧
        ∫⁻ z, ENNReal.ofReal (gn z) ∂νs k ≠ ⊤ := by
      filter_upwards [hp'.eventually (gt_mem_nhds hlt1), hn'.eventually (gt_mem_nhds hlt2)] with k h1 h2
      exact ⟨h1.ne, h2.ne⟩
    have hp'' := (ENNReal.tendsto_toReal (ENNReal.mul_ne_top hinvt ha)).comp hp'
    have hn'' := (ENNReal.tendsto_toReal (ENNReal.mul_ne_top hinvt hb)).comp hn'
    have hlim := hp''.sub hn''
    -- the limit integral
    have hint : ∫ z, g z ∂(ENNReal.ofReal K⁻¹ • μ.restrict U) =
        K⁻¹ * ((∫⁻ z, ENNReal.ofReal (gp z) ∂μ).toReal - (∫⁻ z, ENNReal.ofReal (gn z) ∂μ).toReal) := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 hK.le), smul_eq_mul,
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => image_eq_zero_of_notMem_tsupport
          fun h => hz (hgU h))]
      rw [integral_eq_toReal_sub hg ha hb]
    rw [hint]
    have e1 : ((ENNReal.ofReal K)⁻¹ * ∫⁻ z, ENNReal.ofReal (gp z) ∂μ).toReal =
        K⁻¹ * (∫⁻ z, ENNReal.ofReal (gp z) ∂μ).toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hK.le]
    have e2 : ((ENNReal.ofReal K)⁻¹ * ∫⁻ z, ENNReal.ofReal (gn z) ∂μ).toReal =
        K⁻¹ * (∫⁻ z, ENNReal.ofReal (gn z) ∂μ).toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hK.le]
    have hlim2 : Tendsto (fun k => (∫⁻ z, ENNReal.ofReal (gp z) ∂νs k).toReal -
        (∫⁻ z, ENNReal.ofReal (gn z) ∂νs k).toReal) atTop
        (𝓝 (K⁻¹ * ((∫⁻ z, ENNReal.ofReal (gp z) ∂μ).toReal -
          (∫⁻ z, ENNReal.ofReal (gn z) ∂μ).toReal))) := by
      rw [mul_sub, ← e1, ← e2]
      exact hlim
    refine hlim2.congr' ?_
    filter_upwards [hev] with k hk
    exact (integral_eq_toReal_sub hg hk.1 hk.2).symm

end MatedCRT.SheffieldWang
