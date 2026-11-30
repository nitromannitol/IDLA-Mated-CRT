import LatticeProb.LQG.GaussianMultiplicativeChaos.GMCRatioLimit

/-!
# Circle approximations along the scales `2^{-k/N}`

For a whole-plane Gaussian free field, `0 < γ < 2` and a continuous compactly supported `g`, almost surely the integrals
`∫ g d(ε^{γ²/2} e^{γ h_ε(z)} dz)` converge along the dyadic scales `ε = 2^{-j}` and, simultaneously for every ratio
`r ∈ [1/2, 1]`, along `r 2^{-j}`. This is the proved Lattice-Probability theorem
`LatticeProb.Gauss.IsWholePlaneGFF.ae_tendsto_integral_lqgApprox_ratio` (module
`LatticeProb.LQG.GaussianMultiplicativeChaos.GMCRatioLimit`), which rests on the uniform dyadic-band estimate
`LatticeProb.Gauss.IsWholePlaneGFF.ae_exists_tendsto_zero_integral_lqgApprox_sub` of the same module. The nearby printed
results are Duplantier–Sheffield (2011), Proposition 1.1 (dyadic scales), Sheffield–Wang (2016), Theorem 1.1 (all radii
on a disc) and Lemma 3.1 (the scales `2^{-k/N}`).
Writing `k = N j + i` gives `2^{-k/N} = 2^{-i/N} 2^{-j}`, whence the convergence along the scales `2^{-k/N}` to the same limit.

* `scaleK_eq`: `2^{-k/N} = 2^{-(k mod N)/N} 2^{-(k / N)}`.
* `tendsto_scale_of_ratio`: from the convergence along `r 2^{-j}`, `r ∈ [1/2, 1]`, to the convergence along `2^{-k/N}`.
* `ae_tendsto_integral_lqgApprox_scaleK`: the almost sure statement for the circle approximations.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Set

namespace MatedCRT.SheffieldWang

/-- The scale `2^{-k/N}` is the product of `2^{-(k mod N)/N}` and the dyadic scale `2^{-(k / N)}`. -/
theorem scaleK_eq (N k : ℕ) :
    (2 : ℝ) ^ (-(k : ℝ) / N) =
      (2 : ℝ) ^ (-((k % N : ℕ) : ℝ) / N) * LatticeProb.LQG.dyadicScale (k / N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [LatticeProb.LQG.dyadicScale]
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hk : (k : ℝ) = N * ((k / N : ℕ) : ℝ) + ((k % N : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod k N).symm
  have hd : LatticeProb.LQG.dyadicScale (k / N) = (2 : ℝ) ^ (-((k / N : ℕ) : ℝ)) := by
    rw [LatticeProb.LQG.dyadicScale, Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_pow]
  rw [hd, ← Real.rpow_add two_pos]
  congr 1
  rw [hk]
  field_simp
  ring

theorem mem_Icc_scale_mod {N : ℕ} {i : ℕ} (hi : i < N) :
    (2 : ℝ) ^ (-(i : ℝ) / N) ∈ Icc (1 / 2 : ℝ) 1 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hi)
  have hiN : (i : ℝ) ≤ N := by exact_mod_cast hi.le
  refine ⟨?_, Real.rpow_le_one_of_one_le_of_nonpos one_le_two
    (div_nonpos_of_nonpos_of_nonneg (by simp) hN.le)⟩
  have : (2 : ℝ) ^ (-1 : ℝ) ≤ (2 : ℝ) ^ (-(i : ℝ) / N) := by
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    rw [le_div_iff₀ hN]
    linarith
  simpa [Real.rpow_neg_one] using this

/-- **From the ratios to the scales `2^{-k/N}`**: if `F (r 2^{-j}) → ℓ` for every `r ∈ [1/2, 1]`, then
`F (2^{-k/N}) → ℓ` for every `N ≥ 1`. -/
theorem tendsto_scale_of_ratio {F : ℝ → ℝ} {ℓ : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ r ∈ Icc (1 / 2 : ℝ) 1, Tendsto (fun j : ℕ => F (r * LatticeProb.LQG.dyadicScale j)) atTop (𝓝 ℓ)) :
    Tendsto (fun k : ℕ => F ((2 : ℝ) ^ (-(k : ℝ) / N))) atTop (𝓝 ℓ) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hj : ∀ᶠ j : ℕ in atTop, ∀ i ∈ Finset.range N,
      dist (F ((2 : ℝ) ^ (-(i : ℝ) / N) * LatticeProb.LQG.dyadicScale j)) ℓ < ε :=
    (Filter.eventually_all_finset _).2 fun i hi =>
      Metric.tendsto_nhds.1 (h _ (mem_Icc_scale_mod (Finset.mem_range.1 hi))) ε hε
  have hdiv : Tendsto (fun k : ℕ => k / N) atTop atTop := Nat.tendsto_div_const_atTop (by omega)
  filter_upwards [hdiv.eventually hj] with k hk
  rw [scaleK_eq N k]
  exact hk (k % N) (Finset.mem_range.2 (Nat.mod_lt _ (by omega)))

/-- **Almost sure convergence along the scales `2^{-k/N}`**, from the Lattice-Probability theorem
`LatticeProb.Gauss.IsWholePlaneGFF.ae_tendsto_integral_lqgApprox_ratio` (compare Sheffield–Wang (2016), Lemma 3.1): the
integrals of `g` against the circle approximations converge along the dyadic scales and along `2^{-k/N}`, `N ≥ 1`, to
the same limit. -/
theorem ae_tendsto_integral_lqgApprox_scaleK {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {hC : Ω → (ℂ → ℝ) → ℝ} {Hc : Ω → ℝ → ℂ → ℝ} (hh : LatticeProb.Gauss.IsWholePlaneGFF P hC Hc) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ2 : γ < 2) {g : ℂ → ℝ} (hgc : Continuous g) (hgs : HasCompactSupport g) :
    ∀ᵐ ω ∂P, ∃ ℓ : ℝ,
      Tendsto (fun j : ℕ => ∫ z, g z ∂(LatticeProb.LQG.lqgApprox γ (Hc ω) (LatticeProb.LQG.dyadicScale j)))
        atTop (𝓝 ℓ) ∧
      ∀ N : ℕ, 1 ≤ N →
        Tendsto (fun k : ℕ => ∫ z, g z ∂(LatticeProb.LQG.lqgApprox γ (Hc ω) ((2 : ℝ) ^ (-(k : ℝ) / N))))
          atTop (𝓝 ℓ) := by
  filter_upwards [hh.ae_tendsto_integral_lqgApprox_ratio hγ0 hγ2 hgc hgs] with ω hω
  obtain ⟨ℓ, h1, h2⟩ := hω
  exact ⟨ℓ, h1, fun N hN =>
    tendsto_scale_of_ratio (F := fun s => ∫ z, g z ∂(LatticeProb.LQG.lqgApprox γ (Hc ω) s)) hN h2⟩

end MatedCRT.SheffieldWang
