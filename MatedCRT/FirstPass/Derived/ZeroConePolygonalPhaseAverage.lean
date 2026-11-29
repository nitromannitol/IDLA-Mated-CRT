import Mathlib

/-!
# Averaging over the level of the root square

The comparison of the two quantum clocks of one Lebesgue-parametrized curve (Gwynne–Miller–Sheffield,
arXiv:1705.11161v5, proof of Proposition 3.1, p. 23) uses the root squares `S_m` of an independent uniform dyadic
system at the level `m` for the area measure `μ` and at the level `m + D` for the tilted measure, `D` the constant
by which the masses of the squares containing the bump differ. The level `m` of the identity at a uniform root is
deterministic, whereas `D` depends on the sample; the two levels are matched by averaging the level `m` uniformly over
`[A, 2A]`: the shift of the level by `D` changes the average by at most a multiple of `min 1 (D / A)`.

This file proves the abstract inequality that this averaging gives, for nonnegative measurable functions on a product
`S × U` of a sample space and a space of roots, and a good set of `(sample, level, root)` on which a deterministic
comparison `Y ≤ R_m + R'_{m + D}` holds.

* `lintegral_Icc_add_le`: the shift of a bounded function by `d ≥ 0` in the average over `[A, 2A]`.
* `abstract_average`: for `δ > 0`,
  `A ∫ Y dν ≤ δ⁻¹ (A (a + a') + B' ∫ min(A, D) dν) + B ∫_{[A, 2A]} ν {s | κ(good_{s,m}) < δ} dm`,
  where `a` and `a'` bound the integrals of `R_m` and `R'_m` for every level `m > 0`.
-/

set_option autoImplicit false

open MeasureTheory Set

open scoped ENNReal

noncomputable section

namespace MatedCRT.ZeroConePolygonal

/-- **The shift of the level by `d ≥ 0` in the average over `[A, 2A]`.** For a function `f ≤ B`,
`∫_{[A, 2A]} f(m + d) dm ≤ ∫_{[A, 2A]} f(m) dm + B min(A, d)`. -/
theorem lintegral_Icc_add_le {f : ℝ → ℝ≥0∞} {B : ℝ≥0∞} (hfB : ∀ x, f x ≤ B)
    {A d : ℝ} (hd : 0 ≤ d) :
    ∫⁻ m in Icc A (2 * A), f (m + d) ≤ (∫⁻ m in Icc A (2 * A), f m) + B * ENNReal.ofReal (min A d) := by
  have e : ∫⁻ m in Icc A (2 * A), f (m + d) = ∫⁻ m in Icc (A + d) (2 * A + d), f m := by
    rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
    rw [← lintegral_add_right_eq_self (fun m => (Icc (A + d) (2 * A + d)).indicator f m) d]
    refine lintegral_congr fun m => ?_
    by_cases hm : m ∈ Icc A (2 * A)
    · have hm' : m + d ∈ Icc (A + d) (2 * A + d) := ⟨by linarith [hm.1], by linarith [hm.2]⟩
      rw [indicator_of_mem hm, indicator_of_mem hm']
    · have hm' : m + d ∉ Icc (A + d) (2 * A + d) := fun h => hm ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [indicator_of_notMem hm, indicator_of_notMem hm']
  rw [e]
  have h1 : ∫⁻ m in Icc (A + d) (2 * A + d), f m ≤
      (∫⁻ m in Icc A (2 * A), f m) + B * ENNReal.ofReal d := by
    calc ∫⁻ m in Icc (A + d) (2 * A + d), f m
        ≤ ∫⁻ m in Icc A (2 * A) ∪ Icc (2 * A) (2 * A + d), f m := by
          refine lintegral_mono_set fun x hx => ?_
          by_cases h : x ≤ 2 * A
          · exact Or.inl ⟨by linarith [hx.1], h⟩
          · exact Or.inr ⟨le_of_not_ge h, hx.2⟩
      _ ≤ (∫⁻ m in Icc A (2 * A), f m) + ∫⁻ m in Icc (2 * A) (2 * A + d), f m :=
          lintegral_union_le f (Icc A (2 * A)) (Icc (2 * A) (2 * A + d))
      _ ≤ (∫⁻ m in Icc A (2 * A), f m) + B * ENNReal.ofReal d := by
          gcongr
          calc ∫⁻ m in Icc (2 * A) (2 * A + d), f m ≤ ∫⁻ m in Icc (2 * A) (2 * A + d), B :=
                lintegral_mono fun x => hfB x
            _ = B * ENNReal.ofReal d := by
                have e1 : 2 * A + d - 2 * A = d := by ring
                rw [setLIntegral_const, Real.volume_Icc, e1]
  have h2 : ∫⁻ m in Icc (A + d) (2 * A + d), f m ≤
      (∫⁻ m in Icc A (2 * A), f m) + B * ENNReal.ofReal A := by
    calc ∫⁻ m in Icc (A + d) (2 * A + d), f m ≤ ∫⁻ m in Icc (A + d) (2 * A + d), B :=
          lintegral_mono fun x => hfB x
      _ = B * ENNReal.ofReal A := by
          have e2 : 2 * A + d - (A + d) = A := by ring
          rw [setLIntegral_const, Real.volume_Icc, e2]
      _ ≤ (∫⁻ m in Icc A (2 * A), f m) + B * ENNReal.ofReal A := le_add_self
  rcases min_cases A d with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h]
    exact h2
  · rw [h]
    exact h1

/-- **The abstract average of the two-clock comparison.** Let `ν` and `κ` be probability measures on `S` and `U`,
`Y ≤ B` a measurable function on `S`, `R, R' ≤ B'` measurable functions of `((s, m), u)`, `D ≥ 0` measurable on `S`
and `good` a measurable set of triples. If `Y s ≤ R((s, m), u) + R'((s, m + D s), u)` on `good`, and for every level
`m > 0` the integrals of `R(·, m)` and `R'(·, m)` over `ν ⊗ κ` are at most `a` and `a'`, then for `δ > 0` and `A > 0`
`A ∫ Y dν ≤ δ⁻¹ (A (a + a') + B' ∫ min(A, D) dν) + B ∫_{[A, 2A]} ν {s | κ(good_{(s, m)}) < δ} dm`. -/
theorem abstract_average {S U : Type*} [MeasurableSpace S] [MeasurableSpace U] (ν : Measure S)
    [IsProbabilityMeasure ν] (κ : Measure U) [IsProbabilityMeasure κ] {Y : S → ℝ≥0∞} (hY : Measurable Y)
    {B : ℝ≥0∞} (hYB : ∀ s, Y s ≤ B) {R R' : (S × ℝ) × U → ℝ≥0∞} (hR : Measurable R) (hR' : Measurable R')
    {B' : ℝ≥0∞} (hR'B : ∀ x, R' x ≤ B') {D : S → ℝ} (hD : Measurable D)
    (hD0 : ∀ s, 0 ≤ D s) {good : Set ((S × ℝ) × U)} (hgood : MeasurableSet good)
    (H1 : ∀ s m u, ((s, m), u) ∈ good → Y s ≤ R ((s, m), u) + R' ((s, m + D s), u)) {a a' : ℝ≥0∞}
    (H2 : ∀ m : ℝ, 0 < m → ∫⁻ x, R ((x.1, m), x.2) ∂ν.prod κ ≤ a)
    (H2' : ∀ m : ℝ, 0 < m → ∫⁻ x, R' ((x.1, m), x.2) ∂ν.prod κ ≤ a') {δ : ℝ≥0∞} (hδ0 : δ ≠ 0) (hδ : δ ≠ ⊤)
    {A : ℝ} (hA : 0 < A) :
    ENNReal.ofReal A * ∫⁻ s, Y s ∂ν ≤
      δ⁻¹ * (ENNReal.ofReal A * (a + a') + B' * ∫⁻ s, ENNReal.ofReal (min A (D s)) ∂ν) +
        B * ∫⁻ m in Icc A (2 * A),
          ν {s | κ (Prod.mk (s, m) ⁻¹' good) < δ} := by
  classical
  -- the integrand `1_good(s, m, u) Y(s)`
  set G : ℝ × (S × U) → ℝ≥0∞ :=
    fun z => {x : S × U | ((x.1, z.1), x.2) ∈ good}.indicator (fun x => Y x.1) z.2 with hG
  have hgoodm : MeasurableSet {z : ℝ × (S × U) | ((z.2.1, z.1), z.2.2) ∈ good} :=
    hgood.preimage ((measurable_snd.fst.prodMk measurable_fst).prodMk measurable_snd.snd)
  have hGm : Measurable G := by
    have : G = {z : ℝ × (S × U) | ((z.2.1, z.1), z.2.2) ∈ good}.indicator fun z => Y z.2.1 := by
      funext z
      simp only [hG, indicator_apply, mem_ofPred_eq]
    rw [this]
    exact (hY.comp measurable_snd.fst).indicator hgoodm
  set J : ℝ → ℝ≥0∞ := fun m => ∫⁻ x, G (m, x) ∂ν.prod κ with hJ
  have hJm : Measurable J := hGm.lintegral_prod_right'
  have hshift : Measurable fun p : (S × ℝ) × U => ((p.1.1, p.1.2 + D p.1.1), p.2) :=
    ((measurable_fst.comp measurable_fst).prodMk
      (((measurable_snd.comp measurable_fst).add (hD.comp (measurable_fst.comp measurable_fst))))).prodMk
      measurable_snd
  -- (i) the level-`m` bound
  have claim1 : ∀ m : ℝ, ∫⁻ s, Y s ∂ν ≤ δ⁻¹ * J m +
      B * ν {s | κ (Prod.mk (s, m) ⁻¹' good) < δ} := by
    intro m
    set Tm : Set S := {s | κ (Prod.mk (s, m) ⁻¹' good) < δ} with hTm
    have hslm : Measurable fun s : S => κ (Prod.mk (s, m) ⁻¹' good) :=
      (measurable_measure_prodMk_left hgood).comp (measurable_id.prodMk measurable_const)
    have hTmm : MeasurableSet Tm := measurableSet_lt hslm measurable_const
    have hJeq : J m = ∫⁻ s, κ (Prod.mk (s, m) ⁻¹' good) * Y s ∂ν := by
      rw [hJ]
      simp only
      rw [lintegral_prod (fun x : S × U => G (m, x)) ((hGm.comp (measurable_const.prodMk measurable_id)).aemeasurable)]
      refine lintegral_congr fun s => ?_
      have hsl : MeasurableSet (Prod.mk (s, m) ⁻¹' good) := measurable_prodMk_left hgood
      have : (fun u => G (m, (s, u))) = (Prod.mk (s, m) ⁻¹' good).indicator (fun _ => Y s) := by
        funext u
        simp only [hG, indicator_apply, mem_ofPred_eq, mem_preimage]
      rw [this, lintegral_indicator_const hsl, mul_comm]
    have hpt : ∀ s, Y s ≤ δ⁻¹ * (κ (Prod.mk (s, m) ⁻¹' good) * Y s) + B * Tm.indicator 1 s := by
      intro s
      by_cases h : s ∈ Tm
      · rw [indicator_of_mem h, Pi.one_apply, mul_one]
        exact (hYB s).trans le_add_self
      · rw [indicator_of_notMem h, mul_zero, add_zero]
        have hδπ : δ ≤ κ (Prod.mk (s, m) ⁻¹' good) := not_lt.1 h
        calc Y s = 1 * Y s := (one_mul _).symm
          _ ≤ (δ⁻¹ * κ (Prod.mk (s, m) ⁻¹' good)) * Y s := by
              gcongr
              calc (1 : ℝ≥0∞) = δ⁻¹ * δ := (ENNReal.inv_mul_cancel hδ0 hδ).symm
                _ ≤ δ⁻¹ * κ (Prod.mk (s, m) ⁻¹' good) := by gcongr
          _ = δ⁻¹ * (κ (Prod.mk (s, m) ⁻¹' good) * Y s) := mul_assoc _ _ _
    calc ∫⁻ s, Y s ∂ν
        ≤ ∫⁻ s, (δ⁻¹ * (κ (Prod.mk (s, m) ⁻¹' good) * Y s) + B * Tm.indicator 1 s) ∂ν :=
          lintegral_mono hpt
      _ = δ⁻¹ * ∫⁻ s, κ (Prod.mk (s, m) ⁻¹' good) * Y s ∂ν + B * ν Tm := by
          have hm0 : Measurable fun s => κ (Prod.mk (s, m) ⁻¹' good) * Y s := hslm.mul hY
          have hm1 : Measurable fun s => δ⁻¹ * (κ (Prod.mk (s, m) ⁻¹' good) * Y s) := hm0.const_mul δ⁻¹
          rw [lintegral_add_left hm1, lintegral_const_mul _ hm0,
            lintegral_const_mul _ (measurable_one.indicator hTmm), lintegral_indicator_one hTmm]
      _ = δ⁻¹ * J m + B * ν Tm := by rw [hJeq]
  -- (ii) comparison with `R` and `R'`
  have claim2 : ∀ m : ℝ, 0 < m → J m ≤ a + ∫⁻ x, R' ((x.1, m + D x.1), x.2) ∂ν.prod κ := by
    intro m hm
    have hRm : Measurable fun x : S × U => R ((x.1, m), x.2) :=
      hR.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    calc J m ≤ ∫⁻ x, (R ((x.1, m), x.2) + R' ((x.1, m + D x.1), x.2)) ∂ν.prod κ := by
          refine lintegral_mono fun x => ?_
          simp only [hG, indicator_apply, mem_ofPred_eq]
          split_ifs with hx
          · exact H1 x.1 m x.2 hx
          · exact zero_le
      _ = ∫⁻ x, R ((x.1, m), x.2) ∂ν.prod κ + ∫⁻ x, R' ((x.1, m + D x.1), x.2) ∂ν.prod κ :=
          lintegral_add_left hRm _
      _ ≤ a + ∫⁻ x, R' ((x.1, m + D x.1), x.2) ∂ν.prod κ := by gcongr; exact H2 m hm
  -- (iii) the average over the level
  have hRshift : Measurable fun p : ((S × U) × ℝ) => R' ((p.1.1, p.2 + D p.1.1), p.1.2) :=
    hR'.comp (((measurable_fst.fst).prodMk
      ((measurable_snd).add (hD.comp measurable_fst.fst))).prodMk measurable_fst.snd)
  have hlevel : ∫⁻ m in Icc A (2 * A), ∫⁻ x, R' ((x.1, m + D x.1), x.2) ∂ν.prod κ ≤
      ENNReal.ofReal A * a' + B' * ∫⁻ s, ENNReal.ofReal (min A (D s)) ∂ν := by
    have hswap : ∫⁻ m in Icc A (2 * A), ∫⁻ x, R' ((x.1, m + D x.1), x.2) ∂ν.prod κ =
        ∫⁻ x, (∫⁻ m in Icc A (2 * A), R' ((x.1, m + D x.1), x.2)) ∂ν.prod κ := by
      refine lintegral_lintegral_swap ?_
      exact (hRshift.comp (measurable_swap)).aemeasurable
    rw [hswap]
    calc ∫⁻ x, (∫⁻ m in Icc A (2 * A), R' ((x.1, m + D x.1), x.2)) ∂ν.prod κ
        ≤ ∫⁻ x, ((∫⁻ m in Icc A (2 * A), R' ((x.1, m), x.2)) +
            B' * ENNReal.ofReal (min A (D x.1))) ∂ν.prod κ := by
          refine lintegral_mono fun x => ?_
          exact lintegral_Icc_add_le (f := fun m => R' ((x.1, m), x.2)) (fun m => hR'B _) (hD0 x.1)
      _ = (∫⁻ x, (∫⁻ m in Icc A (2 * A), R' ((x.1, m), x.2)) ∂ν.prod κ) +
            ∫⁻ x, B' * ENNReal.ofReal (min A (D x.1)) ∂ν.prod κ := by
          refine lintegral_add_left ?_ _
          have : Measurable fun p : (S × U) × ℝ => R' ((p.1.1, p.2), p.1.2) :=
            hR'.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)
          exact this.lintegral_prod_right'
      _ ≤ ENNReal.ofReal A * a' + B' * ∫⁻ s, ENNReal.ofReal (min A (D s)) ∂ν := by
          gcongr
          · have hswap2 : ∫⁻ x, (∫⁻ m in Icc A (2 * A), R' ((x.1, m), x.2)) ∂ν.prod κ =
                ∫⁻ m in Icc A (2 * A), ∫⁻ x, R' ((x.1, m), x.2) ∂ν.prod κ := by
              refine (lintegral_lintegral_swap ?_).symm
              exact (hR'.comp ((measurable_snd.fst.prodMk measurable_fst).prodMk measurable_snd.snd)).aemeasurable
            rw [hswap2]
            calc ∫⁻ m in Icc A (2 * A), ∫⁻ x, R' ((x.1, m), x.2) ∂ν.prod κ
                ≤ ∫⁻ m in Icc A (2 * A), a' := by
                  refine setLIntegral_mono measurable_const fun m hm => H2' m (lt_of_lt_of_le hA hm.1)
              _ = ENNReal.ofReal A * a' := by
                  have e3 : 2 * A - A = A := by ring
                  rw [setLIntegral_const, Real.volume_Icc, e3]
                  ring
          · have hmd : Measurable fun s : S => ENNReal.ofReal (min A (D s)) :=
              ENNReal.measurable_ofReal.comp (measurable_const.min hD)
            have hmd' : Measurable fun x : S × U => ENNReal.ofReal (min A (D x.1)) := hmd.comp measurable_fst
            rw [lintegral_const_mul _ hmd', lintegral_prod _ hmd'.aemeasurable]
            simp
  -- integrate the level bound
  have hA' : ENNReal.ofReal A * ∫⁻ s, Y s ∂ν = ∫⁻ m in Icc A (2 * A), ∫⁻ s, Y s ∂ν := by
    have e3 : 2 * A - A = A := by ring
    rw [setLIntegral_const, Real.volume_Icc, e3]
    ring
  have hTmeas : Measurable fun m : ℝ => ν {s | κ (Prod.mk (s, m) ⁻¹' good) < δ} := by
    have hTT : MeasurableSet {p : S × ℝ | κ (Prod.mk p ⁻¹' good) < δ} :=
      measurableSet_lt (measurable_measure_prodMk_left hgood) measurable_const
    exact measurable_measure_prodMk_right hTT
  calc ENNReal.ofReal A * ∫⁻ s, Y s ∂ν
      = ∫⁻ m in Icc A (2 * A), ∫⁻ s, Y s ∂ν := hA'
    _ ≤ ∫⁻ m in Icc A (2 * A), (δ⁻¹ * J m + B * ν {s | κ (Prod.mk (s, m) ⁻¹' good) < δ}) :=
        setLIntegral_mono' measurableSet_Icc fun m _ => claim1 m
    _ = δ⁻¹ * (∫⁻ m in Icc A (2 * A), J m) + B * ∫⁻ m in Icc A (2 * A),
          ν {s | κ (Prod.mk (s, m) ⁻¹' good) < δ} := by
        rw [lintegral_add_left (hJm.const_mul δ⁻¹), lintegral_const_mul _ hJm,
          lintegral_const_mul _ hTmeas]
    _ ≤ δ⁻¹ * (ENNReal.ofReal A * (a + a') + B' * ∫⁻ s, ENNReal.ofReal (min A (D s)) ∂ν) + B *
          ∫⁻ m in Icc A (2 * A), ν {s | κ (Prod.mk (s, m) ⁻¹' good) < δ} := by
        gcongr
        calc ∫⁻ m in Icc A (2 * A), J m
            ≤ ∫⁻ m in Icc A (2 * A), (a + ∫⁻ x, R' ((x.1, m + D x.1), x.2) ∂ν.prod κ) :=
              setLIntegral_mono' measurableSet_Icc fun m hm => claim2 m (lt_of_lt_of_le hA hm.1)
          _ = ENNReal.ofReal A * a + ∫⁻ m in Icc A (2 * A), ∫⁻ x, R' ((x.1, m + D x.1), x.2) ∂ν.prod κ := by
              have e3 : 2 * A - A = A := by ring
              rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Icc, e3]
              ring
          _ ≤ ENNReal.ofReal A * (a + a') + B' * ∫⁻ s, ENNReal.ofReal (min A (D s)) ∂ν := by
              calc ENNReal.ofReal A * a + ∫⁻ m in Icc A (2 * A), ∫⁻ x, R' ((x.1, m + D x.1), x.2) ∂ν.prod κ
                  ≤ ENNReal.ofReal A * a + (ENNReal.ofReal A * a' +
                      B' * ∫⁻ s, ENNReal.ofReal (min A (D s)) ∂ν) := add_le_add le_rfl hlevel
                _ = ENNReal.ofReal A * (a + a') + B' * ∫⁻ s, ENNReal.ofReal (min A (D s)) ∂ν := by ring

end MatedCRT.ZeroConePolygonal
