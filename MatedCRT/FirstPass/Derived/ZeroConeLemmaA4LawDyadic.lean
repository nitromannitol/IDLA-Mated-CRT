import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4Proof
import LatticeProb.Prob.CellConfigurations.DyadicSystemInvariance
import LatticeProb.Prob.CellConfigurations.DyadicCappedCovariance

/-!
# The uniform dyadic system under similarities

The uniform dyadic system is invariant in law under translations and dilations (Gwynne–Miller–Sheffield,
arXiv:1807.07515, Lemma 2.1). For `c > 0` and `z ∈ ℂ`, `simCoord c z q` are the coordinates of the dyadic system
`c⁻¹ (𝒟_q − z)`: the image of `𝒟_q` under `u ↦ 2^t u + b`, with `t = −log₂ c` and `b = −c⁻¹ z`
(`LatticeProb.DyadicOffset.image_dyadicSquares_smul_add`).

## Main statements

* `ZeroConeLaw.measurePreserving_simCoord`: for measurable `c` and `z` on a space with an s-finite measure `μ`, the
  map `(a, q) ↦ (a, simCoord (c a) (z a) q)` preserves `μ ⊗ uniformDyadicLaw`. The proof uses the dilation and
  translation invariance of the coordinate law (`measurePreserving_dilateScale₂`, `measurePreserving_shiftSkew₂`).
* `ZeroConeLaw.dyadicSquares_simCoord`: the squares of `simCoord c z q` are the images of the squares of `q` under
  `u ↦ c⁻¹ (u − z)`.
* `ZeroConeLaw.isCompatible_simCoord`: `simCoord` preserves the compatibility of the offsets.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MatedCRT.ZeroConeLaw

open ZeroConeRoot (DyCoord uniformDyadicLaw)
open LatticeProb.DyadicOffset (unifIco offsetLaw shiftOffsets dilateOffsets dyadicSquares IsCompatible
  two_pow_pos')

/-- The dilation exponent `t = −log₂ c` of `u ↦ c⁻¹ u`. -/
def simExp (c : ℝ) : ℝ := -Real.logb 2 c

/-- The translation `b = −c⁻¹ z`, so that `c⁻¹ (u − z) = 2^t u + b`. -/
def simShift (c : ℝ) (z : ℂ) : ℂ := -(((c⁻¹ : ℝ) : ℂ) * z)

/-- The coordinates of the system dilated by `2^t`. -/
def dilateCoord (t : ℝ) (q : DyCoord) : DyCoord :=
  (Int.fract (q.1 + t), Prod.map (dilateOffsets ⌊q.1 + t⌋) (dilateOffsets ⌊q.1 + t⌋) q.2)

/-- The coordinates of the system translated by `b`. -/
def shiftCoord (b : ℂ) (q : DyCoord) : DyCoord :=
  (q.1, Prod.map (shiftOffsets ((2 : ℝ) ^ (-q.1) * b.re)) (shiftOffsets ((2 : ℝ) ^ (-q.1) * b.im)) q.2)

/-- **The coordinates of the dyadic system `c⁻¹ (𝒟_q − z)`.** -/
def simCoord (c : ℝ) (z : ℂ) (q : DyCoord) : DyCoord :=
  shiftCoord (simShift c z) (dilateCoord (simExp c) q)

theorem two_rpow_simExp {c : ℝ} (hc : 0 < c) : (2 : ℝ) ^ simExp c = c⁻¹ := by
  rw [simExp, Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hc]

theorem two_rpow_simExp_smul_add {c : ℝ} (hc : 0 < c) (z u : ℂ) :
    (2 : ℝ) ^ simExp c • u + simShift c z = ((c⁻¹ : ℝ) : ℂ) * (u - z) := by
  rw [two_rpow_simExp hc, simShift, Complex.real_smul]
  ring

/-- **The squares of `simCoord c z q` are the images of the squares of `q` under `u ↦ c⁻¹ (u − z)`.** -/
theorem dyadicSquares_simCoord {c : ℝ} (hc : 0 < c) (z : ℂ) {q : DyCoord} (h₁ : IsCompatible q.2.1)
    (h₂ : IsCompatible q.2.2) :
    dyadicSquares (simCoord c z q).1 (simCoord c z q).2.1 (simCoord c z q).2.2 =
      image (fun u : ℂ => ((c⁻¹ : ℝ) : ℂ) * (u - z)) '' dyadicSquares q.1 q.2.1 q.2.2 := by
  have h := LatticeProb.DyadicOffset.image_dyadicSquares_smul_add h₁ h₂ (simExp c) q.1 (simShift c z)
  have hf : (fun u : ℂ => (2 : ℝ) ^ simExp c • u + simShift c z) = fun u => ((c⁻¹ : ℝ) : ℂ) * (u - z) :=
    funext (two_rpow_simExp_smul_add hc z)
  rw [hf] at h
  rw [h]
  rfl

theorem isCompatible_shiftOffsets {o : ℕ → ℝ} (ho : IsCompatible o) (c : ℝ) :
    IsCompatible (shiftOffsets c o) := by
  intro k
  obtain ⟨n, hn⟩ := ho k
  have e : ∀ j, shiftOffsets c o j = o j - c - toIcoDiv (two_pow_pos' j) 0 (o j - c) • (2 : ℝ) ^ j :=
    fun j => rfl
  refine ⟨n - 2 * toIcoDiv (two_pow_pos' (k + 1)) 0 (o (k + 1) - c) + toIcoDiv (two_pow_pos' k) 0 (o k - c), ?_⟩
  rw [e, e, zsmul_eq_mul, zsmul_eq_mul, hn]
  push_cast
  ring

/-- **`simCoord` preserves the compatibility of the offsets.** -/
theorem isCompatible_simCoord (c : ℝ) (z : ℂ) {q : DyCoord} (h₁ : IsCompatible q.2.1)
    (h₂ : IsCompatible q.2.2) : IsCompatible (simCoord c z q).2.1 ∧ IsCompatible (simCoord c z q).2.2 :=
  ⟨isCompatible_shiftOffsets (LatticeProb.DyadicOffset.isCompatible_dilateOffsets h₁ _) _,
    isCompatible_shiftOffsets (LatticeProb.DyadicOffset.isCompatible_dilateOffsets h₂ _) _⟩

theorem measurable_dilateCoord_uncurry {α : Type*} [MeasurableSpace α] {t : α → ℝ} (ht : Measurable t) :
    Measurable fun p : α × DyCoord => dilateCoord (t p.1) p.2 := by
  have hs : Measurable fun p : α × DyCoord => p.2.1 + t p.1 := measurable_snd.fst.add (ht.comp measurable_fst)
  have hm : Measurable fun x : ((ℕ → ℝ) × (ℕ → ℝ)) × ℤ =>
      Prod.map (dilateOffsets x.2) (dilateOffsets x.2) x.1 :=
    measurable_from_prod_countable_left fun m =>
      ((LatticeProb.DyadicOffset.measurable_dilateOffsets m).comp measurable_fst).prodMk
        ((LatticeProb.DyadicOffset.measurable_dilateOffsets m).comp measurable_snd)
  exact hs.fract.prodMk (hm.comp (measurable_snd.snd.prodMk hs.floor))

theorem measurable_shiftCoord_uncurry {α : Type*} [MeasurableSpace α] {b : α → ℂ} (hb : Measurable b) :
    Measurable fun p : α × DyCoord => shiftCoord (b p.1) p.2 := by
  have hs : Measurable fun p : α × DyCoord => p.2.1 := measurable_snd.fst
  have h2 : Measurable fun p : α × DyCoord => (2 : ℝ) ^ (-p.2.1) := measurable_const.pow hs.neg
  have hc₁ : Measurable fun p : α × DyCoord => (2 : ℝ) ^ (-p.2.1) * (b p.1).re :=
    h2.mul (Complex.measurable_re.comp (hb.comp measurable_fst))
  have hc₂ : Measurable fun p : α × DyCoord => (2 : ℝ) ^ (-p.2.1) * (b p.1).im :=
    h2.mul (Complex.measurable_im.comp (hb.comp measurable_fst))
  change Measurable fun p : α × DyCoord =>
    (p.2.1, (shiftOffsets ((2 : ℝ) ^ (-p.2.1) * (b p.1).re) p.2.2.1,
      shiftOffsets ((2 : ℝ) ^ (-p.2.1) * (b p.1).im) p.2.2.2))
  refine hs.prodMk (Measurable.prodMk ?_ ?_)
  · exact (LatticeProb.DyadicOffset.measurable_shiftOffsets_uncurry hc₁).comp
      (measurable_id.prodMk measurable_snd.snd.fst)
  · exact (LatticeProb.DyadicOffset.measurable_shiftOffsets_uncurry hc₂).comp
      (measurable_id.prodMk measurable_snd.snd.snd)

theorem measurable_simCoord_uncurry {α : Type*} [MeasurableSpace α] {c : α → ℝ} {z : α → ℂ}
    (hc : Measurable c) (hz : Measurable z) :
    Measurable fun p : α × DyCoord => simCoord (c p.1) (z p.1) p.2 := by
  have ht : Measurable fun a => simExp (c a) := by
    unfold simExp Real.logb
    exact ((Real.measurable_log.comp hc).div_const _).neg
  have hb : Measurable fun a => simShift (c a) (z a) := by
    unfold simShift
    exact ((Complex.measurable_ofReal.comp hc.inv).mul hz).neg
  exact (measurable_shiftCoord_uncurry hb).comp (measurable_fst.prodMk (measurable_dilateCoord_uncurry ht))

theorem measurePreserving_dilateCoord_skew {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {t : α → ℝ} (ht : Measurable t) :
    MeasurePreserving (fun p : α × DyCoord => (p.1, dilateCoord (t p.1) p.2))
      (μ.prod uniformDyadicLaw) (μ.prod uniformDyadicLaw) :=
  (MeasurePreserving.id μ).skew_product (g := fun a q => dilateCoord (t a) q)
    (measurable_dilateCoord_uncurry ht)
    (ae_of_all _ fun a => (LatticeProb.DyadicOffset.measurePreserving_dilateScale₂ (t a)).map_eq)

theorem measurePreserving_shiftCoord_skew {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {b : α → ℂ} (hb : Measurable b) :
    MeasurePreserving (fun p : α × DyCoord => (p.1, shiftCoord (b p.1) p.2))
      (μ.prod uniformDyadicLaw) (μ.prod uniformDyadicLaw) := by
  refine (MeasurePreserving.id μ).skew_product (g := fun a q => shiftCoord (b a) q)
    (measurable_shiftCoord_uncurry hb) (ae_of_all _ fun a => ?_)
  have h2 : ∀ e : ℝ, Measurable fun s : ℝ => (2 : ℝ) ^ (-s) * e := fun e =>
    (measurable_const.pow measurable_neg).mul_const e
  exact (LatticeProb.DyadicOffset.measurePreserving_shiftSkew₂ (μ := unifIco 1) (h2 (b a).re)
    (h2 (b a).im)).map_eq

/-- **GMS18 Lemma 2.1 for random similarities**: for measurable `c` and `z`, the map
`(a, q) ↦ (a, simCoord (c a) (z a) q)` preserves `μ ⊗ uniformDyadicLaw`. In particular, if a random dyadic system
`q` is uniform and independent of `a`, then `c(a)⁻¹ (𝒟_q − z(a))` is again uniform and independent of `a`. -/
theorem measurePreserving_simCoord {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ] {c : α → ℝ}
    {z : α → ℂ} (hc : Measurable c) (hz : Measurable z) :
    MeasurePreserving (fun p : α × DyCoord => (p.1, simCoord (c p.1) (z p.1) p.2))
      (μ.prod uniformDyadicLaw) (μ.prod uniformDyadicLaw) := by
  have ht : Measurable fun a => simExp (c a) := by
    unfold simExp Real.logb
    exact ((Real.measurable_log.comp hc).div_const _).neg
  have hb : Measurable fun a => simShift (c a) (z a) := by
    unfold simShift
    exact ((Complex.measurable_ofReal.comp hc.inv).mul hz).neg
  exact (measurePreserving_shiftCoord_skew hb).comp (measurePreserving_dilateCoord_skew ht)

end MatedCRT.ZeroConeLaw
