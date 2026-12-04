import MatedCRT.FirstPass.Derived.InteriorIntervalMarkedChart
import MatedCRT.FirstPass.Derived.IntrinsicWindowChart

/-!
# The marked interior chart under intrinsic re-embeddings

For a window `(a, u, b)` with `[a, b] ⊆ T` and an intrinsic re-embedding `f` of the curve `η₂` onto `η₁` over the times
`T`, the rational interior marks of the two curves agree, so the success of the marked construction is the same, and
the marked forward disc codes correspond under `f` on the open disc.
-/

set_option autoImplicit false

open Set Metric
open _root_.MatedCRTHarmonic.MatedCRT

namespace MatedCRT

namespace IsIntrinsicCurveDecoratedReembedding

variable {γ : ℝ} {T : Set ℝ} {h₁ h₂ : LQGMetric.DistC} {η₁ η₂ : C(ℝ, ℂ)} {f : ℂ → ℂ} {a u b : ℝ}

theorem interiorWindowMark_iff (hf : IsIntrinsicCurveDecoratedReembedding γ T h₁ η₁ h₂ η₂ f) (hJ : Icc a b ⊆ T)
    (hu : u ∈ Icc a b) (n : ℕ) : interiorWindowMark a u b η₁ n ↔ interiorWindowMark a u b η₂ n := by
  have hsub₂ := windowDomain_subset hJ η₂ u
  have hdom : (ratEnum n : ℝ) ∈ Ioo a b →
      (η₁ (ratEnum n : ℝ) ∈ windowDomain η₁ a u b ↔ η₂ (ratEnum n : ℝ) ∈ windowDomain η₂ a u b) :=
    fun hq => hf.mem_windowDomain_iff hJ hu (hJ (Ioo_subset_Icc_self hq))
  -- when the window domain of `η₂` is visited, `η₂ u` lies in it and `f` matches the two visits
  have hne : (ratEnum n : ℝ) ∈ Ioo a b → η₂ (ratEnum n : ℝ) ∈ windowDomain η₂ a u b →
      (η₁ (ratEnum n : ℝ) ≠ η₁ u ↔ η₂ (ratEnum n : ℝ) ≠ η₂ u) := by
    intro hq hq₂
    have hu₂ : η₂ u ∈ windowDomain η₂ a u b :=
      mem_connectedComponentIn ((connectedComponentIn_nonempty_iff).1 ⟨_, hq₂⟩)
    have hfq : f (η₂ (ratEnum n : ℝ)) = η₁ (ratEnum n : ℝ) :=
      hf.1 _ (hJ (Ioo_subset_Icc_self hq)) (hsub₂ hq₂)
    have hfu : f (η₂ u) = η₁ u := hf.1 u (hJ hu) (hsub₂ hu₂)
    constructor
    · intro h h'
      exact h (by rw [← hfq, ← hfu, h'])
    · intro h h'
      refine h (hf.2.2.1 (hsub₂ hq₂) (hsub₂ hu₂) ?_)
      rw [hfq, hfu, h']
  unfold interiorWindowMark interiorWindowTimes
  constructor
  · rintro ⟨⟨hq, hq₁⟩, hn⟩
    have hq₂ := (hdom hq).1 hq₁
    exact ⟨⟨hq, hq₂⟩, (hne hq hq₂).1 hn⟩
  · rintro ⟨⟨hq, hq₂⟩, hn⟩
    exact ⟨⟨hq, (hdom hq).2 hq₂⟩, (hne hq hq₂).2 hn⟩

theorem interiorWindowGood_iff (hf : IsIntrinsicCurveDecoratedReembedding γ T h₁ η₁ h₂ η₂ f) (hJ : Icc a b ⊆ T)
    (hu : u ∈ Icc a b) : interiorWindowGood a u b η₁ ↔ interiorWindowGood a u b η₂ := by
  unfold interiorWindowGood
  rw [hf.hasOpenWindowDiscMap_iff hJ hu]
  exact and_congr_right fun _ => exists_congr fun n => hf.interiorWindowMark_iff hJ hu n

open Classical in
theorem interiorMarkedDiscCode_eq (hf : IsIntrinsicCurveDecoratedReembedding γ T h₁ η₁ h₂ η₂ f) (hJ : Icc a b ⊆ T)
    (hu : u ∈ Icc a b) (h₂' : interiorWindowGood a u b η₂) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    interiorMarkedDiscCode a u b η₁ (discToPlane w) = f (interiorMarkedDiscCode a u b η₂ (discToPlane w)) := by
  have h₁' := (hf.interiorWindowGood_iff hJ hu).2 h₂'
  have hidx : Nat.find h₁'.2 = Nat.find h₂'.2 :=
    le_antisymm (Nat.find_min' _ ((hf.interiorWindowMark_iff hJ hu _).2 (Nat.find_spec h₂'.2)))
      (Nat.find_min' _ ((hf.interiorWindowMark_iff hJ hu _).1 (Nat.find_spec h₁'.2)))
  rw [interiorMarkedDiscCode_comp_discToPlane, interiorMarkedDiscCode_comp_discToPlane,
    interiorWindowRotation_eq h₁', interiorWindowRotation_eq h₂', hidx]
  have hmark₂ := Nat.find_spec h₂'.2
  have hq₂ : η₂ (ratEnum (Nat.find h₂'.2) : ℝ) ∈ windowDomain η₂ a u b := hmark₂.1.2
  have hqT : (ratEnum (Nat.find h₂'.2) : ℝ) ∈ T := hJ (Ioo_subset_Icc_self hmark₂.1.1)
  obtain ⟨c, hc, hrot⟩ := hf.exists_rotation_of_normalized hJ hu
    (isNormalizedOpenDiscMap_openWindowDiscMap h₁'.1) (isNormalizedOpenDiscMap_openWindowDiscMap h₂'.1)
  have hfq : f (η₂ (ratEnum (Nat.find h₂'.2) : ℝ)) = η₁ (ratEnum (Nat.find h₂'.2) : ℝ) :=
    hf.1 _ hqT (windowDomain_subset hJ η₂ u hq₂)
  have hv : openWindowDiscInv a u b η₂ (η₂ (ratEnum (Nat.find h₂'.2) : ℝ)) ∈ ball (0 : ℂ) 1 :=
    openWindowDiscInv_mem_ball a u b η₂ _
  have hcv : c * openWindowDiscInv a u b η₂ (η₂ (ratEnum (Nat.find h₂'.2) : ℝ)) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, hc, one_mul]
    exact mem_ball_zero_iff.1 hv
  have h1 : η₁ (ratEnum (Nat.find h₂'.2) : ℝ) =
      openWindowDiscMap a u b η₁ (c * openWindowDiscInv a u b η₂ (η₂ (ratEnum (Nat.find h₂'.2) : ℝ))) := by
    rw [← hfq, ← hrot _ hv, openWindowDiscMap_openWindowDiscInv h₂'.1 hq₂]
  have hψ : openWindowDiscInv a u b η₁ (η₁ (ratEnum (Nat.find h₂'.2) : ℝ)) =
      c * openWindowDiscInv a u b η₂ (η₂ (ratEnum (Nat.find h₂'.2) : ℝ)) := by
    rw [h1, openWindowDiscInv_openWindowDiscMap h₁'.1 hcv]
  have hz : openWindowDiscInv a u b η₂ (η₂ (ratEnum (Nat.find h₂'.2) : ℝ)) ≠ 0 := by
    intro h0
    apply hmark₂.2
    have := openWindowDiscMap_openWindowDiscInv h₂'.1 hq₂
    rw [h0] at this
    rw [← this]
    exact (isNormalizedOpenDiscMap_openWindowDiscMap h₂'.1).apply_zero
  have hw' : (unitRotation (openWindowDiscInv a u b η₂ (η₂ (ratEnum (Nat.find h₂'.2) : ℝ))))⁻¹ * w ∈
      ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, norm_inv_unitRotation, one_mul]
    exact mem_ball_zero_iff.1 hw
  rw [hψ, unitRotation_mul hc hz, mul_inv, inv_inv, mul_assoc]
  exact (hrot _ hw').symm

end IsIntrinsicCurveDecoratedReembedding

end MatedCRT
