import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawArea

/-!
# Capped squares under similarities

The capped square `Ŝ_m(w)` of Gwynne–Miller–Sheffield (arXiv:1705.11161, (A.2)), the largest square of a dyadic system
containing `w` of mass at most `m`, is covariant under similarities: for `ψ(u) = c⁻¹ (u − z)`, the capped square of
the system `ψ(𝒟)` (coordinates `simCoord c z q`) and of the measure `ψ_* ν` at `ψ(z) = 0` is `ψ(Ŝ_m(z))`.

## Main statements

* `ZeroConeLaw.isCappedSquare_image_iff`, `ZeroConeLaw.cappedSquare_image`: covariance under an injective map for
  any mass function transported along it.
* `ZeroConeLaw.isCappedSquare_simCoord_iff`, `ZeroConeLaw.cappedSquare_simCoord`: the case of the dyadic system and
  the similarity `u ↦ c⁻¹ (u − z)`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal

namespace MatedCRT.ZeroConeLaw

open MatedCRTHarmonic MatedCRTHarmonic.MatedCRT
open ZeroConeRoot (DyCoord)
open LatticeProb.DyadicOffset (dyadicSquares IsCompatible)
open LatticeProb.CappedSquare (candidates IsCappedSquare cappedSquare)

theorem candidates_image {T : ℂ → ℂ} (hT : Injective T) (𝒟 : Set (Set ℂ)) {ν ν' : Set ℂ → ℝ≥0∞}
    (hν : ∀ S, ν' (T '' S) = ν S) (m : ℝ≥0∞) (w : ℂ) :
    candidates (image T '' 𝒟) ν' m (T w) = image T '' candidates 𝒟 ν m w := by
  ext S'
  constructor
  · rintro ⟨⟨S, hS, rfl⟩, hw, hm⟩
    exact ⟨S, ⟨hS, hT.mem_set_image.1 hw, by rwa [hν] at hm⟩, rfl⟩
  · rintro ⟨S, ⟨hS, hw, hm⟩, rfl⟩
    exact ⟨⟨S, hS, rfl⟩, hT.mem_set_image.2 hw, by rwa [hν]⟩

/-- **Covariance of capped squares under an injective map**, for a mass function transported along it. -/
theorem isCappedSquare_image_iff {T : ℂ → ℂ} (hT : Injective T) (𝒟 : Set (Set ℂ)) {ν ν' : Set ℂ → ℝ≥0∞}
    (hν : ∀ S, ν' (T '' S) = ν S) (m : ℝ≥0∞) (w : ℂ) (S : Set ℂ) :
    IsCappedSquare (image T '' 𝒟) ν' m (T w) (T '' S) ↔ IsCappedSquare 𝒟 ν m w S := by
  unfold IsCappedSquare
  rw [candidates_image hT 𝒟 hν m w]
  constructor
  · rintro ⟨⟨S₀, hS₀, he⟩, hub⟩
    have hS₀S : S₀ = S := image_injective.2 hT he
    subst hS₀S
    refine ⟨hS₀, fun S₁ hS₁ => ?_⟩
    exact (image_subset_image_iff hT).1 (hub ⟨S₁, hS₁, rfl⟩)
  · rintro ⟨hS, hub⟩
    refine ⟨⟨S, hS, rfl⟩, ?_⟩
    rintro _ ⟨S₁, hS₁, rfl⟩
    exact image_mono (hub hS₁)

/-- **Covariance of the capped square (as a set) under an injective map.** -/
theorem cappedSquare_image {T : ℂ → ℂ} (hT : Injective T) (𝒟 : Set (Set ℂ)) {ν ν' : Set ℂ → ℝ≥0∞}
    (hν : ∀ S, ν' (T '' S) = ν S) (m : ℝ≥0∞) (w : ℂ) :
    cappedSquare (image T '' 𝒟) ν' m (T w) = T '' cappedSquare 𝒟 ν m w := by
  unfold cappedSquare
  rw [candidates_image hT 𝒟 hν m w, image_sUnion]

/-- The similarity `u ↦ c⁻¹ (u − z)` as a measurable equivalence. -/
def simEquiv {c : ℝ} (hc : 0 < c) (z : ℂ) : ℂ ≃ᵐ ℂ := (LQGCoord.affT hc z).symm

theorem simEquiv_apply {c : ℝ} (hc : 0 < c) (z u : ℂ) : simEquiv hc z u = ((c⁻¹ : ℝ) : ℂ) * (u - z) :=
  ConeAreaCovariance.affT_symm_apply hc z u

theorem coe_simEquiv {c : ℝ} (hc : 0 < c) (z : ℂ) :
    ⇑(simEquiv hc z) = fun u => ((c⁻¹ : ℝ) : ℂ) * (u - z) :=
  funext (simEquiv_apply hc z)

/-- The transported measure gives the image of a set the mass of the set. -/
theorem map_similarity_image (ν : Measure ℂ) {c : ℝ} (hc : 0 < c) (z : ℂ) (S : Set ℂ) :
    (ν.map fun u => ((c⁻¹ : ℝ) : ℂ) * (u - z)) ((fun u => ((c⁻¹ : ℝ) : ℂ) * (u - z)) '' S) = ν S := by
  rw [← coe_simEquiv hc z, MeasurableEquiv.map_apply, MeasurableEquiv.preimage_image]

theorem similarity_injective {c : ℝ} (hc : 0 < c) (z : ℂ) : Injective fun u : ℂ => ((c⁻¹ : ℝ) : ℂ) * (u - z) := by
  rw [← coe_simEquiv hc z]
  exact (simEquiv hc z).injective

theorem similarity_self {c : ℝ} (z : ℂ) : ((c⁻¹ : ℝ) : ℂ) * (z - z) = 0 := by
  rw [sub_self, mul_zero]

/-- **Covariance of the capped squares of the dyadic system under `u ↦ c⁻¹ (u − z)`.** -/
theorem isCappedSquare_simCoord_iff (ν : Measure ℂ) {c : ℝ} (hc : 0 < c) (z : ℂ) {q : DyCoord}
    (h₁ : IsCompatible q.2.1) (h₂ : IsCompatible q.2.2) (m : ℝ≥0∞) (S : Set ℂ) :
    IsCappedSquare (dyadicSquares (simCoord c z q).1 (simCoord c z q).2.1 (simCoord c z q).2.2)
        ⇑(ν.map fun u => ((c⁻¹ : ℝ) : ℂ) * (u - z)) m 0 ((fun u => ((c⁻¹ : ℝ) : ℂ) * (u - z)) '' S) ↔
      IsCappedSquare (dyadicSquares q.1 q.2.1 q.2.2) ⇑ν m z S := by
  rw [dyadicSquares_simCoord hc z h₁ h₂, ← similarity_self (c := c) z]
  exact isCappedSquare_image_iff (similarity_injective hc z) _ (map_similarity_image ν hc z) m z S

/-- **The capped square of the system `c⁻¹ (𝒟 − z)` and of the transported measure at `0`** is the image of the
capped square of `𝒟` and `ν` at `z`. -/
theorem cappedSquare_simCoord (ν : Measure ℂ) {c : ℝ} (hc : 0 < c) (z : ℂ) {q : DyCoord}
    (h₁ : IsCompatible q.2.1) (h₂ : IsCompatible q.2.2) (m : ℝ≥0∞) :
    cappedSquare (dyadicSquares (simCoord c z q).1 (simCoord c z q).2.1 (simCoord c z q).2.2)
        ⇑(ν.map fun u => ((c⁻¹ : ℝ) : ℂ) * (u - z)) m 0 =
      (fun u => ((c⁻¹ : ℝ) : ℂ) * (u - z)) '' cappedSquare (dyadicSquares q.1 q.2.1 q.2.2) ⇑ν m z := by
  rw [dyadicSquares_simCoord hc z h₁ h₂, ← similarity_self (c := c) z]
  exact cappedSquare_image (similarity_injective hc z) _ (map_similarity_image ν hc z) m z

end MatedCRT.ZeroConeLaw
