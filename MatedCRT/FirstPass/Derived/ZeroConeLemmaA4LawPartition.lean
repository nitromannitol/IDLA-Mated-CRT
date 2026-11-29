import MatedCRT.FirstPass.Derived.ZeroConeLemmaA1Root
import LatticeProb.Prob.CellConfigurations.DyadicCappedSquare

/-!
# The uniform point of the capped square

Two steps of the proof of Lemma A.4 of Gwynne–Miller–Sheffield (arXiv:1705.11161, Appendix A) on the point `w`
sampled uniformly from the capped square `Ŝ_m` of (A.2).

## Main definitions

* `ZeroConeLaw.cellPoint`: the point with coordinates `u ∈ [0, 1)²` of the square with lower left corner
  `v.1 + i v.2.1` and side `v.2.2`.

## Main statements

* `ZeroConeLaw.abs_setIntegral_sub_setIntegral_cellPoint_le`: if a measurable set `E` is, up to a null set, the
  disjoint union of the squares of a countable family assigned to its points, then replacing a bounded function
  `G` by its average over the square of the point changes `∫_B G` by at most `2 K vol(B \ E)`. This is the step
  "`w` is approximately uniform on `Ŝ_m` given the field and the square" of the proof of GMS Lemma A.4.
* `ZeroConeLaw.isCappedSquare_of_mem_of_isOffGrid`: the capped square at `w₀` is also the capped square at every
  off-grid point of it, so the capped squares of two points are equal or disjoint up to the grid lines.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace MatedCRT.ZeroConeLaw

open LatticeProb.DyadicOffset (cornerSquare dyadicSquares IsCompatible IsOffGrid)
open LatticeProb.CappedSquare (IsCappedSquare)

/-- The point with coordinates `u ∈ [0, 1)²` of the square with lower left corner `v.1 + i v.2.1` and side `v.2.2`. -/
def cellPoint (v : ℝ × ℝ × ℝ) (u : ℝ × ℝ) : ℂ :=
  ((v.1 + v.2.2 * u.1 : ℝ) : ℂ) + ((v.2.1 + v.2.2 * u.2 : ℝ) : ℂ) * Complex.I

theorem measurable_cellPoint : Measurable fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => cellPoint p.1 p.2 := by
  unfold cellPoint
  fun_prop

/-- The average of `G` over the cell of a point is a measurable function of the point. -/
theorem measurable_integral_cellPoint {κ : ℂ → ℝ × ℝ × ℝ} (hκm : Measurable κ) {G : ℂ → ℝ}
    (hG : Measurable G) :
    Measurable fun w => ∫ u, G (cellPoint (κ w) u) ∂ZeroConeRoot.unifSquareLaw := by
  have h1 : Measurable fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => G (cellPoint p.1 p.2) := hG.comp measurable_cellPoint
  exact h1.stronglyMeasurable.integral_prod_right'.measurable.comp hκm

/-- The average of `G` over a cell is bounded by the bound of `G`. -/
theorem abs_integral_cellPoint_le {G : ℂ → ℝ} {K : ℝ} (hK : ∀ x, |G x| ≤ K) (v : ℝ × ℝ × ℝ) :
    |∫ u, G (cellPoint v u) ∂ZeroConeRoot.unifSquareLaw| ≤ K := by
  have h := norm_integral_le_of_norm_le_const (μ := ZeroConeRoot.unifSquareLaw)
    (f := fun u => G (cellPoint v u)) (C := K) (Eventually.of_forall fun u => (Real.norm_eq_abs _).trans_le (hK _))
  simpa using h

/-- On the points of `E` whose cell is `v`, the integral of `G` equals the integral of its average over the cell:
this set agrees almost everywhere with the cell, on which the average is constant. -/
theorem setIntegral_inter_preimage_cellPoint {κ : ℂ → ℝ × ℝ × ℝ} (hκm : Measurable κ)
    (hκℓ : ∀ w, 0 < (κ w).2.2) {E : Set ℂ} (hE : MeasurableSet E) (hEf : volume E ≠ ⊤)
    (hEmem : ∀ w ∈ E, w ∈ cornerSquare (κ w).1 (κ w).2.1 (κ w).2.2)
    (hEcell : ∀ w ∈ E, ∀ᵐ w' ∂(volume : Measure ℂ),
      w' ∈ cornerSquare (κ w).1 (κ w).2.1 (κ w).2.2 → w' ∈ E ∧ κ w' = κ w)
    {G : ℂ → ℝ} (hG : Measurable G) (v : ℝ × ℝ × ℝ) :
    ∫ w in E ∩ κ ⁻¹' {v}, G w =
      ∫ w in E ∩ κ ⁻¹' {v}, ∫ u, G (cellPoint (κ w) u) ∂ZeroConeRoot.unifSquareLaw := by
  rcases (E ∩ κ ⁻¹' {v}).eq_empty_or_nonempty with h | ⟨w₀, hw₀E, hw₀v⟩
  · rw [h, Measure.restrict_empty, integral_zero_measure, integral_zero_measure]
  have hw₀v' : κ w₀ = v := hw₀v
  subst hw₀v'
  have hs : MeasurableSet (E ∩ κ ⁻¹' {κ w₀}) := hE.inter (hκm (measurableSet_singleton _))
  -- the points of `E` with cell `κ w₀` fill the cell up to a null set
  have hae : (E ∩ κ ⁻¹' {κ w₀} : Set ℂ) =ᵐ[volume] cornerSquare (κ w₀).1 (κ w₀).2.1 (κ w₀).2.2 := by
    refine EventuallyLE.antisymm (Eventually.of_forall fun w hw => ?_)
      ((hEcell w₀ hw₀E).mono fun w hw hwC => ⟨(hw hwC).1, (hw hwC).2⟩)
    have hw' : κ w = κ w₀ := hw.2
    have h1 := hEmem w hw.1
    rw [hw'] at h1
    exact h1
  have hCf : volume (cornerSquare (κ w₀).1 (κ w₀).2.1 (κ w₀).2.2) ≠ ⊤ := by
    rw [← measure_congr hae]
    exact ne_top_of_le_ne_top hEf (measure_mono inter_subset_left)
  have havg : EqOn (fun w => ∫ u, G (cellPoint (κ w) u) ∂ZeroConeRoot.unifSquareLaw)
      (fun _ => ⨍ z in cornerSquare (κ w₀).1 (κ w₀).2.1 (κ w₀).2.2, G z) (E ∩ κ ⁻¹' {κ w₀}) := by
    intro w hw
    have hw' : κ w = κ w₀ := hw.2
    simp only [hw']
    exact integral_unifSquareLaw_affine _ _ (hκℓ w₀) hG
  rw [setIntegral_congr_fun hs havg, setIntegral_const, measureReal_congr hae, measure_smul_setAverage _ hCf,
    setIntegral_congr_set hae]

/-- **Uniform point of the cell (A).** Let `κ` assign to each point of the plane a square (corner and side) of a
countable family. If on a measurable set `E` the cells contain their points, lie in `B`, and almost every point of the
cell of a point of `E` lies in `E` with the same cell, then averaging `G` over the cell of a uniform point of `B`
changes `∫_B G` by at most `2 K vol(B \ E)`.

This is elementary (Fubini over the countable partition of `E` by the cells); it gives the step "`w` is approximately
uniform on `Ŝ_m` given the field and the square" of the proof of Lemma A.4 of Gwynne–Miller–Sheffield
(arXiv:1705.11161, Appendix A). The average over a cell is computed by `integral_unifSquareLaw_affine`. -/
theorem abs_setIntegral_sub_setIntegral_cellPoint_le {κ : ℂ → ℝ × ℝ × ℝ} (hκm : Measurable κ)
    (hκc : (Set.range κ).Countable) (hκℓ : ∀ w, 0 < (κ w).2.2) {E : Set ℂ} (hE : MeasurableSet E)
    (hEmem : ∀ w ∈ E, w ∈ cornerSquare (κ w).1 (κ w).2.1 (κ w).2.2)
    (hEcell : ∀ w ∈ E, ∀ᵐ w' ∂(volume : Measure ℂ),
      w' ∈ cornerSquare (κ w).1 (κ w).2.1 (κ w).2.2 → w' ∈ E ∧ κ w' = κ w)
    {B : Set ℂ} (hB : MeasurableSet B) (hBf : volume B ≠ ⊤)
    (hEB : ∀ w ∈ E, cornerSquare (κ w).1 (κ w).2.1 (κ w).2.2 ⊆ B)
    {G : ℂ → ℝ} (hG : Measurable G) {K : ℝ} (hK : ∀ x, |G x| ≤ K) :
    |(∫ w in B, G w) - ∫ w in B, ∫ u, G (cellPoint (κ w) u) ∂ZeroConeRoot.unifSquareLaw| ≤
      2 * K * (volume (B \ E)).toReal := by
  set F : ℂ → ℝ := fun w => ∫ u, G (cellPoint (κ w) u) ∂ZeroConeRoot.unifSquareLaw with hF
  have hFm : Measurable F := measurable_integral_cellPoint hκm hG
  have hFK : ∀ w, |F w| ≤ K := fun w => abs_integral_cellPoint_le hK (κ w)
  have hEsub : E ⊆ B := fun w hw => hEB w hw (hEmem w hw)
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.2 hBf
  have hGi : IntegrableOn G B := (integrable_of_abs_le hG hK : Integrable G (volume.restrict B))
  have hFi : IntegrableOn F B := (integrable_of_abs_le hFm hFK : Integrable F (volume.restrict B))
  have hEf : volume E ≠ ⊤ := ne_top_of_le_ne_top hBf (measure_mono hEsub)
  -- the partition of `E` by the cells
  have : Countable (Set.range κ) := hκc.to_subtype
  set s : Set.range κ → Set ℂ := fun v => E ∩ κ ⁻¹' {(v : ℝ × ℝ × ℝ)} with hs
  have hsm : ∀ v, MeasurableSet (s v) := fun v => hE.inter (hκm (measurableSet_singleton _))
  have hsd : Pairwise (Function.onFun Disjoint s) := fun v v' hvv' =>
    Disjoint.mono inter_subset_right inter_subset_right
      ((disjoint_singleton.2 (Subtype.coe_injective.ne hvv')).preimage κ)
  have hsU : (⋃ v, s v) = E := by
    ext w
    simp only [hs, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun ⟨_, hw, _⟩ => hw, fun hw => ⟨⟨κ w, w, rfl⟩, hw, rfl⟩⟩
  have hGE : IntegrableOn G (⋃ v, s v) := by
    rw [hsU]
    exact hGi.mono_set hEsub
  have hFE : IntegrableOn F (⋃ v, s v) := by
    rw [hsU]
    exact hFi.mono_set hEsub
  have hEeq : ∫ w in E, G w = ∫ w in E, F w := by
    rw [← hsU, integral_iUnion hsm hsd hGE, integral_iUnion hsm hsd hFE]
    exact tsum_congr fun v => setIntegral_inter_preimage_cellPoint hκm hκℓ hE hEf hEmem hEcell hG v
  -- the error on `B \ E`
  have hsplit : ∀ f : ℂ → ℝ, IntegrableOn f B →
      ∫ w in B, f w = (∫ w in E, f w) + ∫ w in B \ E, f w := by
    intro f hf
    conv_lhs => rw [← union_sdiff_cancel hEsub]
    exact setIntegral_union disjoint_sdiff_right (hB.diff hE) (hf.mono_set hEsub) (hf.mono_set sdiff_subset)
  have hdiff : (∫ w in B, G w) - ∫ w in B, F w = ∫ w in B \ E, (G w - F w) := by
    rw [hsplit G hGi, hsplit F hFi, hEeq,
      integral_sub (hGi.mono_set sdiff_subset) (hFi.mono_set sdiff_subset)]
    ring
  have hbd : ∀ w ∈ B \ E, ‖G w - F w‖ ≤ 2 * K := fun w _ => by
    rw [Real.norm_eq_abs]
    have h1 := abs_le.1 (hK w)
    have h2 := abs_le.1 (hFK w)
    exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  rw [hdiff, ← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const ((measure_mono sdiff_subset).trans_lt hBf.lt_top) hbd

/-- **Uniform point of the cell (B): the capped squares partition the plane.** If `S` is the capped square of mass `m`
of the compatible dyadic system `(s, o₁, o₂)` at `w₀`, it is also the capped square at every off-grid point `w ∈ S`.

Thus the capped squares `Ŝ_m(w)` of Gwynne–Miller–Sheffield (arXiv:1705.11161, (A.2)) of two points are equal or
disjoint up to the grid lines. An off-grid point of a square of the system lies in its interior
(`LatticeProb.DyadicOffset.mem_interior_squareAt`), and the statement is the second part of Lemma 2.2 of
Gwynne–Miller–Sheffield (arXiv:1807.07515), `LatticeProb.CappedSquare.IsCappedSquare.of_mem_interior`. -/
theorem isCappedSquare_of_mem_of_isOffGrid {s : ℝ} {o₁ o₂ : ℕ → ℝ} (h₁ : IsCompatible o₁) (h₂ : IsCompatible o₂)
    {ν : Set ℂ → ℝ≥0∞} {m : ℝ≥0∞} {w₀ w : ℂ} {S : Set ℂ}
    (hS : IsCappedSquare (dyadicSquares s o₁ o₂) ν m w₀ S) (hw : w ∈ S) (hoff : IsOffGrid s o₁ o₂ w) :
    IsCappedSquare (dyadicSquares s o₁ o₂) ν m w S := by
  obtain ⟨j, rfl⟩ := LatticeProb.DyadicOffset.eq_squareAt_of_mem hoff hS.mem_family hw
  exact hS.of_mem_interior (LatticeProb.DyadicOffset.dyadicSquares_nest h₁ h₂)
    LatticeProb.DyadicOffset.dyadicSquares_subset_closure_interior
    (LatticeProb.DyadicOffset.mem_interior_squareAt hoff j)

end MatedCRT.ZeroConeLaw
