import MatedCRT.FirstPass.Derived.SheffieldWangSplitThick

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The thick and thin decomposition of the difference of two masses

For measurable `Am`, `Wr ≥ 0` on the plane, a weight `g ≥ 0` and constants `κ, c ≥ 0`, `γ > 0`, put
`Θ(z) = g(z) κ e^{γ Am(z)}`. The extended distance between the masses `∫ Θ c Wr` and `∫ Θ` is at most the thick part
`∫ g κ 1{Am > a} e^{γ Am} (c Wr + 1)` plus the absolute value of the integral over the thin part,
`κ |∫ g 1{Am ≤ a} e^{γ Am} (c Wr − 1)|`, provided the thin part of `∫ Θ c Wr` is finite.

* `edist_ofReal_ofReal`: the extended distance of two nonnegative reals.
* `edist_split_le`: the decomposition.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function Real Metric
open scoped Topology NNReal ENNReal Interval

namespace MatedCRT
namespace SheffieldWang

theorem edist_ofReal_ofReal {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    edist (ENNReal.ofReal x) (ENNReal.ofReal y) = ENNReal.ofReal |x - y| := by
  rw [ENNReal.edist_eq_max]
  rcases le_total x y with h | h
  · rw [tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal h), ← ENNReal.ofReal_sub y hx,
      max_eq_right zero_le, abs_of_nonpos (sub_nonpos.2 h), neg_sub]
  · rw [tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal h), ← ENNReal.ofReal_sub x hy,
      max_eq_left zero_le, abs_of_nonneg (sub_nonneg.2 h)]

/-- **The thick and thin decomposition of the difference of two masses.** -/
theorem edist_split_le {g Am Wr : ℂ → ℝ} {γ κ c a : ℝ} (hγ : 0 < γ) (hκ : 0 ≤ κ) (hc : 0 ≤ c)
    (hgm : Measurable g) (hg0 : ∀ z, 0 ≤ g z) (hgint : Integrable g) (hAm : Measurable Am)
    (hWm : Measurable Wr) (hW0 : ∀ z, 0 ≤ Wr z)
    (hfin : ∫⁻ z, ENNReal.ofReal (g z * κ * thinF γ a (Am z) * (c * Wr z)) < ⊤) :
    edist (∫⁻ z, ENNReal.ofReal (g z * κ * Real.exp (γ * Am z) * (c * Wr z)))
        (∫⁻ z, ENNReal.ofReal (g z * κ * Real.exp (γ * Am z))) ≤
      (∫⁻ z, ENNReal.ofReal (g z * κ * thickF γ a (Am z) * (c * Wr z + 1))) +
        ENNReal.ofReal (κ * |∫ z, g z * (thinF γ a (Am z) * (c * Wr z - 1))|) := by
  have hthin := (measurable_thinF γ a).comp hAm
  have hthick := (measurable_thickF γ a).comp hAm
  have hcW : Measurable fun z => c * Wr z := measurable_const.mul hWm
  have hn1 : ∀ z, 0 ≤ g z * κ * thinF γ a (Am z) * (c * Wr z) := fun z => by
    have := thinF_nonneg γ a (Am z); have := hW0 z; have := hg0 z; positivity
  have hn2 : ∀ z, 0 ≤ g z * κ * thickF γ a (Am z) * (c * Wr z) := fun z => by
    have := thickF_nonneg γ a (Am z); have := hW0 z; have := hg0 z; positivity
  have hn3 : ∀ z, 0 ≤ g z * κ * thinF γ a (Am z) := fun z => by
    have := thinF_nonneg γ a (Am z); have := hg0 z; positivity
  have hn4 : ∀ z, 0 ≤ g z * κ * thickF γ a (Am z) := fun z => by
    have := thickF_nonneg γ a (Am z); have := hg0 z; positivity
  have m1 : Measurable fun z => ENNReal.ofReal (g z * κ * thinF γ a (Am z) * (c * Wr z)) :=
    ENNReal.measurable_ofReal.comp (((hgm.mul measurable_const).mul hthin).mul hcW)
  have m2 : Measurable fun z => ENNReal.ofReal (g z * κ * thickF γ a (Am z) * (c * Wr z)) :=
    ENNReal.measurable_ofReal.comp (((hgm.mul measurable_const).mul hthick).mul hcW)
  have m3 : Measurable fun z => ENNReal.ofReal (g z * κ * thinF γ a (Am z)) :=
    ENNReal.measurable_ofReal.comp ((hgm.mul measurable_const).mul hthin)
  have m4 : Measurable fun z => ENNReal.ofReal (g z * κ * thickF γ a (Am z)) :=
    ENNReal.measurable_ofReal.comp ((hgm.mul measurable_const).mul hthick)
  have e1 : ∀ z, ENNReal.ofReal (g z * κ * Real.exp (γ * Am z) * (c * Wr z)) =
      ENNReal.ofReal (g z * κ * thinF γ a (Am z) * (c * Wr z)) +
        ENNReal.ofReal (g z * κ * thickF γ a (Am z) * (c * Wr z)) := fun z => by
    rw [← ENNReal.ofReal_add (hn1 z) (hn2 z), ← thinF_add_thickF γ a (Am z)]; congr 1; ring
  have e2 : ∀ z, ENNReal.ofReal (g z * κ * Real.exp (γ * Am z)) =
      ENNReal.ofReal (g z * κ * thinF γ a (Am z)) + ENNReal.ofReal (g z * κ * thickF γ a (Am z)) := fun z => by
    rw [← ENNReal.ofReal_add (hn3 z) (hn4 z), ← thinF_add_thickF γ a (Am z)]; congr 1; ring
  have e3 : ∀ z, ENNReal.ofReal (g z * κ * thickF γ a (Am z) * (c * Wr z + 1)) =
      ENNReal.ofReal (g z * κ * thickF γ a (Am z) * (c * Wr z)) + ENNReal.ofReal (g z * κ * thickF γ a (Am z)) :=
    fun z => by rw [← ENNReal.ofReal_add (hn2 z) (hn4 z)]; congr 1; ring
  simp_rw [e1, e2, e3]
  rw [lintegral_add_left m1, lintegral_add_left m3, lintegral_add_left m2]
  set Ath := ∫⁻ z, ENNReal.ofReal (g z * κ * thinF γ a (Am z) * (c * Wr z)) with hAth
  set Ach := ∫⁻ z, ENNReal.ofReal (g z * κ * thickF γ a (Am z) * (c * Wr z)) with hAch
  set Bth := ∫⁻ z, ENNReal.ofReal (g z * κ * thinF γ a (Am z)) with hBth
  set Bch := ∫⁻ z, ENNReal.ofReal (g z * κ * thickF γ a (Am z)) with hBch
  -- the thin parts
  have h1m : Measurable fun z => g z * κ * thinF γ a (Am z) * (c * Wr z) :=
    ((hgm.mul measurable_const).mul hthin).mul hcW
  have h1int : Integrable fun z => g z * κ * thinF γ a (Am z) * (c * Wr z) :=
    ⟨h1m.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hn1)]; exact hfin⟩
  have h0int : Integrable fun z => g z * κ * thinF γ a (Am z) := by
    refine Integrable.mono' ((hgint.const_mul (κ * Real.exp (γ * a)))) (((hgm.mul measurable_const).mul hthin).aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hn3 z)]
    have := thinF_le hγ.le a (Am z)
    have := hg0 z
    nlinarith [mul_nonneg hκ (thinF_nonneg γ a (Am z)), mul_le_mul_of_nonneg_left (thinF_le hγ.le a (Am z)) (mul_nonneg (hg0 z) hκ)]
  have hAeq : Ath = ENNReal.ofReal (∫ z, g z * κ * thinF γ a (Am z) * (c * Wr z)) :=
    (ofReal_integral_eq_lintegral_ofReal h1int (Eventually.of_forall hn1)).symm
  have hBeq : Bth = ENNReal.ofReal (∫ z, g z * κ * thinF γ a (Am z)) :=
    (ofReal_integral_eq_lintegral_ofReal h0int (Eventually.of_forall hn3)).symm
  have hedist : edist Ath Bth ≤ ENNReal.ofReal (κ * |∫ z, g z * (thinF γ a (Am z) * (c * Wr z - 1))|) := by
    rw [hAeq, hBeq, edist_ofReal_ofReal (integral_nonneg hn1) (integral_nonneg hn3), ← integral_sub h1int h0int]
    refine le_of_eq (congrArg _ ?_)
    have : (fun z => g z * κ * thinF γ a (Am z) * (c * Wr z) - g z * κ * thinF γ a (Am z)) =
        fun z => κ * (g z * (thinF γ a (Am z) * (c * Wr z - 1))) := funext fun z => by ring
    rw [show (∫ z, (g z * κ * thinF γ a (Am z) * (c * Wr z) - g z * κ * thinF γ a (Am z))) =
      ∫ z, κ * (g z * (thinF γ a (Am z) * (c * Wr z - 1))) from congrArg _ this, integral_const_mul,
      abs_mul, abs_of_nonneg hκ]
  refine le_trans ?_ (add_le_add le_rfl hedist)
  rw [ENNReal.edist_le_iff_le_add_left]
  have k1 := ENNReal.le_add_edist Ath Bth
  have k2 := ENNReal.le_add_edist Bth Ath
  rw [edist_comm] at k2
  constructor
  · calc Ath + Ach ≤ (Bth + edist Ath Bth) + Ach := add_le_add k1 le_rfl
      _ ≤ ((Bth + edist Ath Bth) + Ach) + (Bch + Bch) := le_self_add
      _ = (Ach + Bch + edist Ath Bth) + (Bth + Bch) := by ring
  · calc Bth + Bch ≤ (Ath + edist Ath Bth) + Bch := add_le_add k2 le_rfl
      _ ≤ ((Ath + edist Ath Bth) + Bch) + (Ach + Ach) := le_self_add
      _ = (Ach + Bch + edist Ath Bth) + (Ath + Ach) := by ring

end SheffieldWang
end MatedCRT
