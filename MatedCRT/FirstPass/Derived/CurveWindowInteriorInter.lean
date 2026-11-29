import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Order.Compact

/-!
# The interior of a curve segment as an intersection of the interiors of its two half-ranges

For a continuous surjection `g : ℝ → ℂ` whose fibres over the points `g q`, `q` rational, are the singletons
`{q}`, the interior of the image of `[a, b]` is the intersection of the interiors of the images of `[a, ∞)` and
`(-∞, b]`.

The images of the rational times are dense in `ℂ` by continuity and surjectivity. Such an image lying in both
half-ranges has its unique time in `[a, b]`, so the open intersection of the interiors is covered, up to the closure
of the compact set `g '' [a, b]`, by the dense set of these images.

## Main statements

* `MatedCRT.interior_image_Icc_eq_inter`: `interior (g '' Icc a b) = interior (g '' Ici a) ∩ interior (g '' Iic b)`.
-/

set_option autoImplicit false

namespace MatedCRT

open Set

/-- **Interior of a segment image.** If `g : ℝ → ℂ` is continuous and surjective and every rational time is the only
visit of its point, then the interior of `g '' [a, b]` is the intersection of the interiors of `g '' [a, ∞)` and
`g '' (-∞, b]`. -/
theorem interior_image_Icc_eq_inter {g : ℝ → ℂ} (hg : Continuous g) (hs : Function.Surjective g)
    (hq : ∀ q : ℚ, ∀ t : ℝ, g t = g q → t = q) (a b : ℝ) :
    interior (g '' Icc a b) = interior (g '' Ici a) ∩ interior (g '' Iic b) := by
  refine Subset.antisymm (subset_inter (interior_mono (image_mono Icc_subset_Ici_self))
    (interior_mono (image_mono Icc_subset_Iic_self))) ?_
  have hdense : Dense (range (g ∘ ((↑) : ℚ → ℝ))) :=
    (hs.denseRange.comp Rat.denseRange_cast hg)
  have hopen : IsOpen (interior (g '' Ici a) ∩ interior (g '' Iic b)) :=
    isOpen_interior.inter isOpen_interior
  have hsub : interior (g '' Ici a) ∩ interior (g '' Iic b) ⊆ g '' Icc a b := by
    refine (hdense.open_subset_closure_inter hopen).trans (closure_minimal ?_
      (isCompact_Icc.image hg).isClosed)
    rintro _ ⟨⟨h₁, h₂⟩, ⟨q, rfl⟩⟩
    obtain ⟨t₁, ht₁, e₁⟩ := interior_subset h₁
    obtain ⟨t₂, ht₂, e₂⟩ := interior_subset h₂
    obtain rfl := hq q t₁ e₁
    obtain rfl := hq q t₂ e₂
    exact ⟨q, ⟨ht₁, ht₂⟩, rfl⟩
  exact interior_maximal hsub hopen

end MatedCRT
