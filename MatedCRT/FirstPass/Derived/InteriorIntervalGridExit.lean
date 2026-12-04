import MatedCRT.FirstPass.S3i.StrongMarkov

/-!
# Convergence of grid exit times

The lower bound uses the part of the path strictly before exit. The upper
bound only needs an exterior time interval strictly before a proposed upper
bound, because a sufficiently fine grid visits that interval.
-/

set_option autoImplicit false

open Filter Set
open scoped ENNReal NNReal Topology

namespace MatedCRT

/-- A grid with positive step less than the interval length meets a closed time interval. -/
private theorem exists_gridTime_mem_Icc {u v d : ℝ≥0} (hd : 0 < d) (h : d < v - u) :
    ∃ k : ℕ, (k : ℝ≥0) * d ∈ Icc u v := by
  let k : ℕ := ⌈(u : ℝ) / (d : ℝ)⌉₊
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hlow : (u : ℝ) ≤ (k : ℝ) * (d : ℝ) :=
    (div_le_iff₀ hd').mp (Nat.le_ceil _)
  have hdiff := lt_tsub_iff_right.mp h
  have hhigh : (k : ℝ) * (d : ℝ) < v := by
    calc
      _ < ((u : ℝ) / (d : ℝ) + 1) * (d : ℝ) :=
        mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity)) hd'
      _ = (u : ℝ) + d := by rw [add_mul, div_mul_cancel₀ _ hd'.ne', one_mul]
      _ < v := by exact_mod_cast (add_comm d u ▸ hdiff)
  exact ⟨k, by exact_mod_cast hlow, by exact_mod_cast hhigh.le⟩

/-- The lifetime on grids with shrinking positive mesh converges when every strictly earlier
prefix is eventually inside and every strictly later bound contains an eventual exterior interval. -/
theorem tendsto_gridExitTime {A : ℕ → Set ℤ} {x : ℕ → ℕ → ℤ} {d : ℕ → ℝ≥0}
    (hd : ∀ n, 0 < d n) (hmesh : Tendsto d atTop (𝓝 0)) {τ : ℝ≥0}
    (hprefix : ∀ t : ℝ≥0, t < τ →
      ∀ᶠ n in atTop, ∀ k : ℕ, (k : ℝ≥0) * d n ≤ t → x n k ∈ A n)
    (hexterior : ∀ t : ℝ≥0, τ < t → ∃ u v : ℝ≥0, u < v ∧ v < t ∧
      ∀ᶠ n in atTop, ∀ k : ℕ, (k : ℝ≥0) * d n ∈ Icc u v → x n k ∉ A n) :
    Tendsto (fun n => (vExitTime (A n) (x n) : ℝ≥0∞) * (d n : ℝ≥0∞))
      atTop (𝓝 (τ : ℝ≥0∞)) := by
  classical
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro s hs
    obtain ⟨t, hst, ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hs
    filter_upwards [hprefix t (ENNReal.coe_lt_coe.mp ht)] with n hn
    apply hst.trans_le
    rcases eq_or_ne (vExitTime (A n) (x n)) ⊤ with hk | hk
    · simp [hk, (hd n).ne']
    · obtain ⟨k, hk'⟩ := ENat.ne_top_iff_exists.mp hk
      have hout := ((FirstPass36.H2.vExitTime_eq_coe_iff_spec (A n) (x n) k).mp hk'.symm).1
      have ht' : t ≤ (k : ℝ≥0) * d n := le_of_not_ge fun h => hout (hn k h)
      rw [← hk', ENat.toENNReal_coe, ← ENNReal.coe_natCast, ← ENNReal.coe_mul]
      exact ENNReal.coe_le_coe.2 ht'
  · intro s hs
    obtain ⟨t, ht, hts⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hs
    obtain ⟨u, v, huv, hvt, he⟩ := hexterior t (ENNReal.coe_lt_coe.mp ht)
    have hsmall := hmesh.eventually_lt_const (tsub_pos_of_lt huv)
    filter_upwards [hsmall, he] with n hdn hn
    obtain ⟨k, hkn⟩ := exists_gridTime_mem_Icc (hd n) hdn
    have hout := hn k hkn
    have hle : vExitTime (A n) (x n) ≤ (k : ℕ∞) := by
      have hex : ∃ j, x n j ∉ A n := ⟨k, hout⟩
      rw [vExitTime, dite_eq_left hex]
      exact_mod_cast Nat.find_min' hex hout
    have ht' : ((k : ℝ≥0) * d n : ℝ≥0∞) < s :=
      (ENNReal.coe_lt_coe.2 (hkn.2.trans_lt hvt)).trans hts
    exact (mul_le_mul_of_nonneg_right (ENat.toENNReal_le.2 hle) zero_le).trans_lt
      (by simpa only [ENat.toENNReal_coe, ENNReal.coe_mul, ENNReal.coe_natCast] using ht')

end MatedCRT
