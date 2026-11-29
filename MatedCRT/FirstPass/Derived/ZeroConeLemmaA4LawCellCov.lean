import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawCapped
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawHelpers
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawPartition

/-!
# Covariance of the capped-square cell and of its uniform point

For the law clause of Gwynne–Miller–Sheffield (arXiv:1705.11161, Lemma A.4, p. 38): the capped square of the dyadic
system `c⁻¹ (𝒟 − w)` and of the rerooted field at the origin is the image of the capped square at `w` under
`u ↦ c⁻¹ (u − w)`, so the cell and the point of the cell with coordinates `U ∈ [0, 1)²` are covariant, and the mass
rooting at the point of the cell is the mass rooting of the rerooted field at the corresponding point.

## Main statements

* `ZeroConeLaw.isCappedSquare_simCoord_zero`: the capped square at `0` of the rerooted field and the transported
  dyadic system.
* `ZeroConeLaw.isOffGrid_simCoord_zero`: the origin is off the grid of `simCoord c w q` when `w` is off the grid
  of `q`.
* `ZeroConeLaw.massRoot_cellPoint_eq`: the mass rooting at the point `cellPoint (cellAt ..) U` of the capped-square
  cell equals the mass rooting of the rerooted field at the point of the transported cell.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace MatedCRT.ZeroConeLaw

open MatedCRTHarmonic MatedCRTHarmonic.MatedCRT
open ZeroConeRoot (DyCoord)
open LatticeProb.DyadicOffset (dyadicSquares IsCompatible IsOffGrid cornerSquare gridPoints dilateOffsets
  shiftOffsets mem_cornerSquare mem_gridPoints_shiftOffsets image_two_rpow_mul_gridPoints_eq)
open LatticeProb.CappedSquare (IsCappedSquare)

/-! ### Squares under the similarity -/

/-- The image of a square under `u ↦ c⁻¹ (u − w)` is the square with the transported corner and side. -/
theorem image_similarity_cornerSquare {c : ℝ} (hc : 0 < c) (w : ℂ) (a b ℓ : ℝ) :
    (fun u : ℂ => ((c⁻¹ : ℝ) : ℂ) * (u - w)) '' cornerSquare a b ℓ =
      cornerSquare (c⁻¹ * (a - w.re)) (c⁻¹ * (b - w.im)) (c⁻¹ * ℓ) := by
  have hci : 0 ≤ c⁻¹ := inv_nonneg.2 hc.le
  ext z
  constructor
  · rintro ⟨u, ⟨h1, h2, h3, h4⟩, rfl⟩
    simp only [mem_cornerSquare, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im, zero_mul, sub_zero, add_zero]
    refine ⟨mul_le_mul_of_nonneg_left (by linarith) hci, ?_, mul_le_mul_of_nonneg_left (by linarith) hci, ?_⟩
    · rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) hci
    · rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) hci
  · rintro ⟨h1, h2, h3, h4⟩
    have h1' := (inv_mul_le_iff₀ hc).1 h1
    have h3' := (inv_mul_le_iff₀ hc).1 h3
    rw [← mul_add] at h2 h4
    have h2' := (le_inv_mul_iff₀ hc).1 h2
    have h4' := (le_inv_mul_iff₀ hc).1 h4
    refine ⟨((c : ℝ) : ℂ) * z + w, mem_cornerSquare.2 ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      linarith
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      linarith
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      linarith
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      linarith
    · have hc' : ((c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      simp only [add_sub_cancel_right, Complex.ofReal_inv]
      field_simp

/-- A square with positive side determines its lower left corner and side. -/
theorem cornerSquare_inj {a b ℓ a' b' ℓ' : ℝ} (hℓ : 0 < ℓ) (hℓ' : 0 < ℓ')
    (h : cornerSquare a b ℓ = cornerSquare a' b' ℓ') : a = a' ∧ b = b' ∧ ℓ = ℓ' := by
  have key : ∀ {a b ℓ a' b' ℓ' : ℝ}, 0 ≤ ℓ → cornerSquare a b ℓ ⊆ cornerSquare a' b' ℓ' →
      a' ≤ a ∧ b' ≤ b ∧ a + ℓ ≤ a' + ℓ' ∧ b + ℓ ≤ b' + ℓ' := by
    intro a b ℓ a' b' ℓ' hl hsub
    have p0 : (⟨a, b⟩ : ℂ) ∈ cornerSquare a b ℓ := mem_cornerSquare.2 ⟨le_rfl, by dsimp only; linarith, le_rfl,
      by dsimp only; linarith⟩
    have p1 : (⟨a + ℓ, b + ℓ⟩ : ℂ) ∈ cornerSquare a b ℓ := mem_cornerSquare.2 ⟨by dsimp only; linarith,
      le_rfl, by dsimp only; linarith, le_rfl⟩
    obtain ⟨q1, -, q3, -⟩ := mem_cornerSquare.1 (hsub p0)
    obtain ⟨-, q2, -, q4⟩ := mem_cornerSquare.1 (hsub p1)
    exact ⟨q1, q3, q2, q4⟩
  obtain ⟨x1, x2, x3, x4⟩ := key hℓ.le h.subset
  obtain ⟨y1, y2, y3, y4⟩ := key hℓ'.le h.superset
  refine ⟨by linarith, by linarith, by linarith⟩

/-! ### The origin is off the grid of the transported system -/

/-- One coordinate: if `x` is on no grid line of the system with scale `s` and offsets `o`, then `0` is on no grid
line of the transported system with scale `fract (s + simExp c)` and the offsets shifted by `−c⁻¹ x`. -/
theorem zero_notMem_gridPoints_simCoord {c : ℝ} (hc : 0 < c) {o : ℕ → ℝ} (ho : IsCompatible o) (s x : ℝ)
    (hx : ∀ j, x ∉ gridPoints s o j) (j : ℤ) :
    0 ∉ gridPoints (Int.fract (s + simExp c))
      (shiftOffsets ((2 : ℝ) ^ (-Int.fract (s + simExp c)) * (-(c⁻¹ * x))) (dilateOffsets ⌊s + simExp c⌋ o)) j := by
  intro h
  rw [mem_gridPoints_shiftOffsets] at h
  have e : ∀ (t y : ℝ), (2 : ℝ) ^ t * ((2 : ℝ) ^ (-t) * y) = y := fun t y => by
    rw [Real.rpow_neg zero_le_two, mul_inv_cancel_left₀ (by positivity)]
  rw [e] at h
  have hI := image_two_rpow_mul_gridPoints_eq ho (simExp c) s (j - ⌊s + simExp c⌋)
  rw [sub_add_cancel] at hI
  rw [← hI] at h
  obtain ⟨y, hy, hyx⟩ := h
  rw [two_rpow_simExp hc] at hyx
  have hyx' : c⁻¹ * y = c⁻¹ * x := by
    simp only [zero_sub, neg_neg] at hyx
    exact hyx
  have hyx'' : y = x := mul_left_cancel₀ (inv_ne_zero hc.ne') hyx'
  rw [hyx''] at hy
  exact hx _ hy

/-- **The origin is off the grid of `simCoord c w q`** when `w` is off the grid of `q`. -/
theorem isOffGrid_simCoord_zero {c : ℝ} (hc : 0 < c) {q : DyCoord} (h₁ : IsCompatible q.2.1)
    (h₂ : IsCompatible q.2.2) {w : ℂ} (hw : IsOffGrid q.1 q.2.1 q.2.2 w) :
    IsOffGrid (simCoord c w q).1 (simCoord c w q).2.1 (simCoord c w q).2.2 0 := by
  intro j
  rw [Complex.zero_re, Complex.zero_im]
  have er : (simShift c w).re = -(c⁻¹ * w.re) := by simp [simShift]
  have ei : (simShift c w).im = -(c⁻¹ * w.im) := by simp [simShift]
  refine ⟨?_, ?_⟩
  · have := zero_notMem_gridPoints_simCoord hc h₁ q.1 w.re (fun j => (hw j).1) j
    show 0 ∉ gridPoints (Int.fract (q.1 + simExp c))
      (shiftOffsets ((2 : ℝ) ^ (-Int.fract (q.1 + simExp c)) * (simShift c w).re)
        (dilateOffsets ⌊q.1 + simExp c⌋ q.2.1)) j
    rw [er]
    exact this
  · have := zero_notMem_gridPoints_simCoord hc h₂ q.1 w.im (fun j => (hw j).2) j
    show 0 ∉ gridPoints (Int.fract (q.1 + simExp c))
      (shiftOffsets ((2 : ℝ) ^ (-Int.fract (q.1 + simExp c)) * (simShift c w).im)
        (dilateOffsets ⌊q.1 + simExp c⌋ q.2.2)) j
    rw [ei]
    exact this

/-! ### Covariance of the capped square, the cell and its point -/

/-- The area measure of the field rerooted at `w` is the image of the area measure under `u ↦ c⁻¹ (u − w)`,
`c = massScale γ H w`. -/
theorem areaMap_massRoot {γ : ℝ} (hγ : γ ≠ 0) {H : Field} (hH : H ∈ ConeAreaCovariance.goodSet γ) {w : ℂ}
    (hc : 0 < massScale γ H w) :
    ConeAreaCovariance.areaMap γ (massRoot γ H w) =
      (ConeAreaCovariance.areaMap γ H).map fun u => (((massScale γ H w)⁻¹ : ℝ) : ℂ) * (u - w) := by
  rw [massRoot_of_pos hc]
  exact areaMap_lqgSimilarityField hγ hH hc w

/-- **The capped square of the rerooted field at the origin** for the transported dyadic system is the image of the
capped square at `w` under `u ↦ c⁻¹ (u − w)`. -/
theorem isCappedSquare_simCoord_zero {γ : ℝ} (hγ : γ ≠ 0) {H : Field} (hH : H ∈ ConeAreaCovariance.goodSet γ)
    {D : ZeroConeRoot.DyCoord} (h₁ : IsCompatible D.2.1) (h₂ : IsCompatible D.2.2) {m : ℝ≥0∞} {w : ℂ} {S : Set ℂ}
    (hS : IsCappedSquare (dyadicSquares D.1 D.2.1 D.2.2) ⇑(ConeAreaCovariance.areaMap γ H) m w S)
    (hc : 0 < massScale γ H w) :
    IsCappedSquare (dyadicSquares (simCoord (massScale γ H w) w D).1 (simCoord (massScale γ H w) w D).2.1
        (simCoord (massScale γ H w) w D).2.2) ⇑(ConeAreaCovariance.areaMap γ (massRoot γ H w)) m 0
      ((fun u => (((massScale γ H w)⁻¹ : ℝ) : ℂ) * (u - w)) '' S) := by
  rw [areaMap_massRoot hγ hH hc]
  exact (isCappedSquare_simCoord_iff (ConeAreaCovariance.areaMap γ H) hc w h₁ h₂ m S).2 hS

/-- **Covariance of the mass rooting at the point of the capped-square cell**: the mass rooting of `H` at the point
`cellPoint (cellAt ..) U` is the mass rooting of the rerooted field `massRoot γ H w` at the point of the transported
cell with the same coordinates `U`. -/
theorem massRoot_cellPoint_eq {γ : ℝ} (hγ : γ ≠ 0) {H : Field} (hH : H ∈ ConeAreaCovariance.goodSet γ)
    {D : ZeroConeRoot.DyCoord} (h₁ : IsCompatible D.2.1) (h₂ : IsCompatible D.2.2) {m : ℝ≥0∞} {w : ℂ}
    (hw : IsOffGrid D.1 D.2.1 D.2.2 w) {S : Set ℂ}
    (hS : IsCappedSquare (dyadicSquares D.1 D.2.1 D.2.2) ⇑(ConeAreaCovariance.areaMap γ H) m w S)
    (hc : 0 < massScale γ H w) (U : ℝ × ℝ)
    (hpos : 0 < massScale γ H (cellPoint (cellAt (ConeAreaCovariance.areaMap γ H) D m w) U)) :
    massRoot γ H (cellPoint (cellAt (ConeAreaCovariance.areaMap γ H) D m w) U) =
      massRoot γ (massRoot γ H w)
        (cellPoint (cellAt (ConeAreaCovariance.areaMap γ (massRoot γ H w)) (simCoord (massScale γ H w) w D) m 0)
          U) := by
  have hFgood : massRoot γ H w ∈ ConeAreaCovariance.goodSet γ := by
    rw [massRoot_of_pos hc]
    exact lqgSimilarityField_mem_goodSet hγ hH hc w
  have hS' := isCappedSquare_simCoord_zero hγ hH h₁ h₂ hS hc
  have hw0 := isOffGrid_simCoord_zero hc h₁ h₂ hw
  have e1 := isCappedSquare_cornerSquare_cellAt (areaMap_lt_top_of_mem_goodSet hH) hw hS
  have e2 := isCappedSquare_cornerSquare_cellAt (areaMap_lt_top_of_mem_goodSet hFgood) hw0 hS'
  rw [e1, image_similarity_cornerSquare hc] at e2
  have hℓ : 0 < (cellAt (ConeAreaCovariance.areaMap γ H) D m w).2.2 := Real.rpow_pos_of_pos two_pos _
  have hℓ' : 0 < (cellAt (ConeAreaCovariance.areaMap γ (massRoot γ H w)) (simCoord (massScale γ H w) w D) m 0).2.2 :=
    Real.rpow_pos_of_pos two_pos _
  obtain ⟨ha, hb, hl⟩ := cornerSquare_inj (mul_pos (inv_pos.2 hc) hℓ) hℓ' e2
  have key : cellPoint (cellAt (ConeAreaCovariance.areaMap γ (massRoot γ H w)) (simCoord (massScale γ H w) w D) m 0)
      U = (((massScale γ H w)⁻¹ : ℝ) : ℂ) *
        (cellPoint (cellAt (ConeAreaCovariance.areaMap γ H) D m w) U - w) := by
    unfold cellPoint
    rw [← ha, ← hb, ← hl]
    apply Complex.ext <;> simp <;> ring
  have e : (((massScale γ H w : ℝ)) : ℂ) * ((((massScale γ H w)⁻¹ : ℝ) : ℂ) *
        (cellPoint (cellAt (ConeAreaCovariance.areaMap γ H) D m w) U - w)) + w =
      cellPoint (cellAt (ConeAreaCovariance.areaMap γ H) D m w) U := by
    have hc' : ((massScale γ H w : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    rw [Complex.ofReal_inv]
    field_simp
    ring
  have hrt := massRoot_lqgSimilarityField hγ hH hc w
    ((((massScale γ H w)⁻¹ : ℝ) : ℂ) * (cellPoint (cellAt (ConeAreaCovariance.areaMap γ H) D m w) U - w))
    (by rw [e]; exact hpos)
  rw [e] at hrt
  rw [key, massRoot_of_pos hc]
  exact hrt.symm

end MatedCRT.ZeroConeLaw
