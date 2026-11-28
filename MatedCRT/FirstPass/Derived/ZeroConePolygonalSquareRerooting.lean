import MatedCRT.FirstPass.Derived.ZeroConePolygonalRerooting
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4Proof
import MatedCRT.FirstPass.Derived.ZeroConeAreaCoordinateChangeProof
import MatedCRT.FirstPass.Derived.ZeroConeTailOfLemmaA1
import MatedCRT.FirstPass.Derived.ZeroConePolygonalPremises
import MatedCRT.FirstPass.Derived.ZeroConePolygonalCovariance
import MatedCRT.FirstPass.Derived.ZeroConePolygonalDataAe
import MatedCRT.FirstPass.Derived.ZeroConePolygonalEdgeCode
import MatedCRT.FirstPass.Derived.ZeroConePolygonalSimilarity
import MatedCRT.FirstPass.Derived.PlanarBMConePoints.Holds
import MatedCRT.FirstPass.Derived.PeanosphereTriplePoints.PeanosphereTriplePointsHolds

/-!
# Exact rerooting of the zero-cone polygonal configuration at uniform points of capped squares

For the mating-of-trees coupling `D`, a measurable version `G` of the boundary-length pair of the zero-cone curve and
a default configuration `H₀` with `polygonalConfig H₀` measurable, the law of
`Φ_G p = polygonalConfig H₀ (phaseShiftedData η₀ G 1 p)` under `P ⊗ Unif[0, 1]` satisfies the exact rerooting
identity of `ExactSquareRerooting`, hence mass transport (`massTransport_of_exactSquareRerooting`). The squares are
the capped squares `Ŝ_{n+1}` of an independent uniform dyadic system (the largest squares of its chain at the origin
of zero-cone quantum mass at most `n + 1`), the roots are uniform in them and the scales are those of Lemma A.4 of
Gwynne–Miller–Sheffield, arXiv:1705.11161v5 (p. 38). This rerooting of the polygonal configuration is our
construction and is not in the printed proof; it rests on the pair identity `zeroConePairSquareIdentity` and on the
similarity covariance of the configuration (`isSimilar_polygonalConfig_curveCode`).

Main declarations:

* `rootSqRe`, `rootSqIm`, `rootSqSide`: the corner and the side of the capped square, measurable in the area
  measure and the dyadic system; `eventually_ball_subset_rootSq`: the squares eventually contain every ball around
  the origin.
* `ae_polygonalConfig_eq_curveConfig_and_valid`: almost surely the configuration of the data is that of the shifted
  curve, and the datum is valid.
* `exactSquareIdentity_polygonal`: the clauses of `ExactSquareRerooting` for the law of `Φ_G`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace MatedCRT.ZeroConePolygonal

open ReflectedGMS.GMS MatedCRTHarmonic MatedCRTHarmonic.MatedCRT MatedCRTHarmonic.GMS4b MatedCRT.GMS310Transfer
open LatticeProb.DyadicOffset (gridFloor squareAt IsOffGrid IsCompatible dyadicSquares cornerSquare unifIco
  squareAt_mono mem_squareAt isCompact_cornerSquare)
open LatticeProb.CappedSquare (IsCappedSquare)

/-! ## The uniform phase -/

/-! ## Products of measures -/

/-- Moving a middle integral inside: `∫∫ (∫ f(a, u, c) du) d(a, c) = ∫ f d(μa ⊗ (μb ⊗ μc))`. -/
theorem lintegral_prod_swap_mid {α β δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace δ]
    {μa : Measure α} {μb : Measure β} {μc : Measure δ} [SFinite μa] [SFinite μb] [SFinite μc]
    {f : α × β × δ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w, ∫⁻ u, f (w.1, (u, w.2)) ∂μb ∂(μa.prod μc) = ∫⁻ x, f x ∂(μa.prod (μb.prod μc)) := by
  have h2 : Measurable fun p : (α × δ) × β => f (p.1.1, (p.2, p.1.2)) :=
    hf.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))
  have h1 : Measurable fun w : α × δ => ∫⁻ u, f (w.1, (u, w.2)) ∂μb := h2.lintegral_prod_right'
  rw [lintegral_prod _ h1.aemeasurable, lintegral_prod _ hf.aemeasurable]
  refine lintegral_congr fun a => ?_
  have h3 : Measurable fun y : β × δ => f (a, y) := hf.comp measurable_prodMk_left
  rw [lintegral_prod _ h3.aemeasurable]
  have h4 : Measurable (Function.uncurry fun (c : δ) (u : β) => f (a, (u, c))) :=
    hf.comp (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))
  exact lintegral_lintegral_swap h4.aemeasurable

/-! ## Averages over squares -/

theorem repr_ofReal_add_mul_I_zero (x y : ℝ) :
    Complex.orthonormalBasisOneI.repr ((x : ℂ) + (y : ℂ) * Complex.I) 0 = x := by
  show ((x : ℂ) + (y : ℂ) * Complex.I).re = x
  simp

theorem repr_ofReal_add_mul_I_one (x y : ℝ) :
    Complex.orthonormalBasisOneI.repr ((x : ℂ) + (y : ℂ) * Complex.I) 1 = y := by
  show ((x : ℂ) + (y : ℂ) * Complex.I).im = y
  simp

/-- The affine change of variables `x = a + ℓ u` on `[0, 1)`. -/
theorem lintegral_Ico_comp_affine {a ℓ : ℝ} (hℓ : 0 < ℓ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ u in Ico (0 : ℝ) 1, f (a + ℓ * u) = (ENNReal.ofReal ℓ)⁻¹ * ∫⁻ x in Icc a (a + ℓ), f x := by
  set e : ℝ ≃ᵐ ℝ := ((Homeomorph.mulLeft₀ ℓ hℓ.ne').trans (Homeomorph.addLeft a)).toMeasurableEquiv
  have he : ∀ u, e u = a + ℓ * u := fun u => rfl
  have hpre : e ⁻¹' Ico a (a + ℓ) = Ico 0 1 := by
    ext u
    simp only [mem_preimage, he, mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(mul_nonneg_iff_of_pos_left hℓ).1 (by linarith), (mul_lt_iff_lt_one_right hℓ).1 (by linarith)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, by nlinarith⟩
  have hmap : volume.map e = ENNReal.ofReal ℓ⁻¹ • volume := by
    have h1 : ⇑e = (fun x : ℝ => a + x) ∘ fun x : ℝ => ℓ * x := funext he
    rw [h1, ← Measure.map_map (measurable_const_add a) (measurable_const_mul ℓ),
      Real.map_volume_mul_left hℓ.ne', Measure.map_smul,
      Measure.IsAddLeftInvariant.map_add_left_eq_self (μ := (volume : Measure ℝ)) a,
      abs_of_pos (inv_pos.2 hℓ)]
  calc ∫⁻ u in Ico (0 : ℝ) 1, f (a + ℓ * u)
      = ∫⁻ u, f (e u) ∂(volume.restrict (e ⁻¹' Ico a (a + ℓ))) := by rw [hpre]
    _ = ∫⁻ x, f x ∂((volume.restrict (e ⁻¹' Ico a (a + ℓ))).map e) := (lintegral_map_equiv f e).symm
    _ = ∫⁻ x, f x ∂((volume.map e).restrict (Ico a (a + ℓ))) := by
        rw [e.measurableEmbedding.restrict_map]
    _ = (ENNReal.ofReal ℓ)⁻¹ * ∫⁻ x in Icc a (a + ℓ), f x := by
        rw [hmap, Measure.restrict_smul, lintegral_smul_measure,
          Measure.restrict_congr_set (Ico_ae_eq_Icc (μ := (volume : Measure ℝ))), ENNReal.ofReal_inv_of_pos hℓ,
          smul_eq_mul]

/-- **The uniform average over a square is the mean over its affine parametrization**:
`⨍_{[a, a + ℓ] × [b, b + ℓ]} g = ∫ g((a + ℓ u₁) + i (b + ℓ u₂)) du`, `u` uniform on `[0, 1)²`. -/
theorem setLAverage_planeSquare_eq_lintegral {a b ℓ : ℝ} (hℓ : 0 < ℓ) {g : ReflectedGMS.Plane → ℝ≥0∞}
    (hg : Measurable g) :
    ⨍⁻ z in planeSquare a b ℓ, g z ∂volume =
      ∫⁻ u, g (Complex.orthonormalBasisOneI.repr
        (((a + ℓ * u.1 : ℝ) : ℂ) + ((b + ℓ * u.2 : ℝ) : ℂ) * Complex.I)) ∂ZeroConeRoot.unifSquareLaw := by
  set ψ : ℝ × ℝ ≃ᵐ ReflectedGMS.Plane :=
    Complex.measurableEquivRealProd.symm.trans LatticeProb.CellConfigCappedSquare.planeCoordMeas
  have hψ : MeasurePreserving ψ volume volume :=
    LatticeProb.CellConfigCappedSquare.measurePreserving_planeCoordMeas.comp
      (MeasurePreserving.symm _ Complex.volume_preserving_equiv_real_prod)
  have hψapp : ∀ p : ℝ × ℝ, ψ p = Complex.orthonormalBasisOneI.repr ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
    intro p
    show Complex.orthonormalBasisOneI.repr (Complex.measurableEquivRealProd.symm p) = _
    rw [Complex.measurableEquivRealProd_symm_apply, Complex.mk_eq_add_mul_I]
  have hpre : ψ ⁻¹' planeSquare a b ℓ = Icc a (a + ℓ) ×ˢ Icc b (b + ℓ) := by
    ext p
    simp only [mem_preimage, mem_prod, hψapp]
    show (Complex.orthonormalBasisOneI.repr ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) 0 ∈ Icc a (a + ℓ) ∧
      Complex.orthonormalBasisOneI.repr ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) 1 ∈ Icc b (b + ℓ)) ↔ _
    rw [repr_ofReal_add_mul_I_zero, repr_ofReal_add_mul_I_one]
  have hvol : volume (planeSquare a b ℓ) = ENNReal.ofReal ℓ * ENNReal.ofReal ℓ := by
    rw [← hψ.measure_preimage_equiv, hpre, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      Real.volume_Icc, add_sub_cancel_left, add_sub_cancel_left]
  have hint : ∫⁻ z in planeSquare a b ℓ, g z =
      ∫⁻ p in Icc a (a + ℓ) ×ˢ Icc b (b + ℓ),
        g (Complex.orthonormalBasisOneI.repr ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) := by
    rw [← hψ.setLIntegral_comp_preimage_emb ψ.measurableEmbedding g (planeSquare a b ℓ), hpre]
    simp only [hψapp]
  have hgm : Measurable fun p : ℝ × ℝ => g (Complex.orthonormalBasisOneI.repr ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) :=
    hg.comp (Complex.orthonormalBasisOneI.repr.continuous.measurable.comp
      ((Complex.measurable_ofReal.comp measurable_fst).add
        ((Complex.measurable_ofReal.comp measurable_snd).mul_const _)))
  have hℓ0 : ENNReal.ofReal ℓ ≠ 0 := (ENNReal.ofReal_pos.2 hℓ).ne'
  have hunif : (unifIco 1 : Measure ℝ) = volume.restrict (Ico (0 : ℝ) 1) := by
    simp [unifIco]
  -- the right side as an iterated integral over `[0, 1)²`
  have hrhs : ∫⁻ u, g (Complex.orthonormalBasisOneI.repr
        (((a + ℓ * u.1 : ℝ) : ℂ) + ((b + ℓ * u.2 : ℝ) : ℂ) * Complex.I)) ∂ZeroConeRoot.unifSquareLaw =
      (ENNReal.ofReal ℓ)⁻¹ * ((ENNReal.ofReal ℓ)⁻¹ * ∫⁻ x in Icc a (a + ℓ), ∫⁻ y in Icc b (b + ℓ),
        g (Complex.orthonormalBasisOneI.repr ((x : ℂ) + (y : ℂ) * Complex.I))) := by
    have hm : Measurable fun u : ℝ × ℝ => g (Complex.orthonormalBasisOneI.repr
        (((a + ℓ * u.1 : ℝ) : ℂ) + ((b + ℓ * u.2 : ℝ) : ℂ) * Complex.I)) :=
      hgm.comp (((measurable_const.add (measurable_const.mul measurable_fst))).prodMk
        (measurable_const.add (measurable_const.mul measurable_snd)))
    rw [ZeroConeRoot.unifSquareLaw, hunif, lintegral_prod _ hm.aemeasurable]
    have hin : ∀ u₁ : ℝ, ∫⁻ u₂ in Ico (0 : ℝ) 1, g (Complex.orthonormalBasisOneI.repr
          (((a + ℓ * u₁ : ℝ) : ℂ) + ((b + ℓ * u₂ : ℝ) : ℂ) * Complex.I)) =
        (ENNReal.ofReal ℓ)⁻¹ * ∫⁻ y in Icc b (b + ℓ),
          g (Complex.orthonormalBasisOneI.repr (((a + ℓ * u₁ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) :=
      fun u₁ => lintegral_Ico_comp_affine hℓ
        (fun y => g (Complex.orthonormalBasisOneI.repr (((a + ℓ * u₁ : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
    simp_rw [hin]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hℓ0)]
    congr 1
    exact lintegral_Ico_comp_affine hℓ (fun x => ∫⁻ y in Icc b (b + ℓ),
      g (Complex.orthonormalBasisOneI.repr ((x : ℂ) + (y : ℂ) * Complex.I)))
  rw [hrhs, setLAverage_eq, hint, hvol, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ hgm.aemeasurable,
    ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hℓ0) (Or.inl ENNReal.ofReal_ne_top), mul_assoc]

/-! ## The root squares -/

/-- The real part of the lower left corner of the root square (generation `rootGen ν q m`) of the chain at the
origin. -/
def rootSqRe (ν : Measure ℂ) (q : ZeroConeRoot.DyCoord) (m : ℝ≥0∞) : ℝ :=
  gridFloor q.1 q.2.1 (ZeroConeRoot.rootGen ν q m) 0

/-- The imaginary part of the lower left corner of the root square. -/
def rootSqIm (ν : Measure ℂ) (q : ZeroConeRoot.DyCoord) (m : ℝ≥0∞) : ℝ :=
  gridFloor q.1 q.2.2 (ZeroConeRoot.rootGen ν q m) 0

/-- The side of the root square. -/
def rootSqSide (ν : Measure ℂ) (q : ZeroConeRoot.DyCoord) (m : ℝ≥0∞) : ℝ :=
  (2 : ℝ) ^ (q.1 + ((ZeroConeRoot.rootGen ν q m : ℤ) : ℝ))

theorem rootSqSide_pos (ν : Measure ℂ) (q : ZeroConeRoot.DyCoord) (m : ℝ≥0∞) : 0 < rootSqSide ν q m := by
  unfold rootSqSide
  positivity

theorem rootSample_eq_rootSq (ν : Measure ℂ) (q : ZeroConeRoot.DyCoord) (m : ℝ≥0∞) (u : ℝ × ℝ) :
    ZeroConeRoot.rootSample ν q m u =
      ((rootSqRe ν q m + rootSqSide ν q m * u.1 : ℝ) : ℂ) +
        ((rootSqIm ν q m + rootSqSide ν q m * u.2 : ℝ) : ℂ) * Complex.I :=
  rfl

theorem measurable_rootSqRe (m : ℝ≥0∞) :
    Measurable fun p : Measure ℂ × ZeroConeRoot.DyCoord => rootSqRe p.1 p.2 m := by
  have hG : Measurable fun r : ℤ × ZeroConeRoot.DyCoord => gridFloor r.2.1 r.2.2.1 r.1 0 := by
    refine measurable_from_prod_countable_right fun j => ?_
    exact ZeroConeRoot.measurable_gridFloor j measurable_fst measurable_snd.fst measurable_const
  exact hG.comp ((ZeroConeRoot.measurable_rootGen m).prodMk measurable_snd)

theorem measurable_rootSqIm (m : ℝ≥0∞) :
    Measurable fun p : Measure ℂ × ZeroConeRoot.DyCoord => rootSqIm p.1 p.2 m := by
  have hG : Measurable fun r : ℤ × ZeroConeRoot.DyCoord => gridFloor r.2.1 r.2.2.2 r.1 0 := by
    refine measurable_from_prod_countable_right fun j => ?_
    exact ZeroConeRoot.measurable_gridFloor j measurable_fst measurable_snd.snd measurable_const
  exact hG.comp ((ZeroConeRoot.measurable_rootGen m).prodMk measurable_snd)

theorem measurable_rootSqSide (m : ℝ≥0∞) :
    Measurable fun p : Measure ℂ × ZeroConeRoot.DyCoord => rootSqSide p.1 p.2 m := by
  have hgen : Measurable fun p : Measure ℂ × ZeroConeRoot.DyCoord =>
      ((ZeroConeRoot.rootGen p.1 p.2 m : ℤ) : ℝ) :=
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp (ZeroConeRoot.measurable_rootGen m)
  exact measurable_const.pow (measurable_snd.fst.add hgen)

/-- **The generation of the capped square `Ŝ_{m+1}` tends to infinity** (every fixed square of the chain at the
origin has finite mass). -/
theorem tendsto_rootGen_atTop {ν : Measure ℂ} (hν : ∀ K : Set ℂ, IsCompact K → ν K < ⊤)
    {q : ZeroConeRoot.DyCoord} (hw : IsOffGrid q.1 q.2.1 q.2.2 0)
    (hcap : ∀ m : ℝ≥0∞, m ≠ 0 → m ≠ ∞ → ∃ S, IsCappedSquare (dyadicSquares q.1 q.2.1 q.2.2) (⇑ν) m 0 S) :
    Tendsto (fun m : ℕ => ZeroConeRoot.rootGen ν q ((m : ℝ≥0∞) + 1)) atTop atTop := by
  have hm0 : ∀ m : ℕ, ((m : ℝ≥0∞) + 1) ≠ 0 := fun m => (zero_lt_one.trans_le le_add_self).ne'
  have hmtop : ∀ m : ℕ, ((m : ℝ≥0∞) + 1) ≠ ∞ := fun m =>
    ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top m, ENNReal.one_ne_top⟩
  refine tendsto_atTop.2 fun J => ?_
  have hJ : ZeroConeRoot.chainMass ν q J ≠ ⊤ := by
    rw [ZeroConeRoot.chainMass, ZeroConeRoot.sqMass_eq hν]
    exact (hν _ (isCompact_cornerSquare _ _ _)).ne
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hJ
  refine eventually_atTop.2 ⟨n, fun m hm => ?_⟩
  obtain ⟨S, hS⟩ := hcap _ (hm0 m) (hmtop m)
  refine (ZeroConeRoot.rootGen_spec hν hw hS).1.2 ?_
  show ZeroConeRoot.chainMass ν q J ≤ (m : ℝ≥0∞) + 1
  have hnm : (n : ℝ≥0∞) ≤ m := by exact_mod_cast hm
  exact hn.le.trans (hnm.trans le_self_add)

/-- On an exhausting system with compatible offsets and off-grid origin, every point lies in the squares of the
chain at the origin of all large generations. -/
theorem eventually_mem_squareAt {s : ℝ} {o₁ o₂ : ℕ → ℝ} (h₁ : IsCompatible o₁) (h₂ : IsCompatible o₂)
    (hw : IsOffGrid s o₁ o₂ 0) (hex : ⋃ j, squareAt s o₁ o₂ j 0 = univ) (w : ℂ) :
    ∀ᶠ j in atTop, w ∈ squareAt s o₁ o₂ j 0 := by
  have hw' : w ∈ ⋃ j, squareAt s o₁ o₂ j 0 := by rw [hex]; trivial
  obtain ⟨j₀, hj₀⟩ := mem_iUnion.1 hw'
  exact eventually_atTop.2 ⟨j₀, fun j hj => squareAt_mono h₁ h₂ hw hj hj₀⟩

/-- A square containing the corners `−r − r i` and `r + r i` contains the ball of radius `r` about the origin. -/
theorem ball_subset_planeSquare {a b ℓ r : ℝ}
    (h₁ : (⟨-r, -r⟩ : ℂ) ∈ cornerSquare a b ℓ) (h₂ : (⟨r, r⟩ : ℂ) ∈ cornerSquare a b ℓ) :
    Metric.ball (0 : ReflectedGMS.Plane) r ⊆ planeSquare a b ℓ := by
  obtain ⟨e1, -, e3, -⟩ := h₁
  obtain ⟨-, e2, -, e4⟩ := h₂
  have e1' : a ≤ -r := e1
  have e3' : b ≤ -r := e3
  have e2' : r ≤ a + ℓ := e2
  have e4' : r ≤ b + ℓ := e4
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hx0 : |x 0| < r := (by simpa using PiLp.norm_apply_le x 0 : |x 0| ≤ ‖x‖).trans_lt hx
  have hx1 : |x 1| < r := (by simpa using PiLp.norm_apply_le x 1 : |x 1| ≤ ‖x‖).trans_lt hx
  rw [abs_lt] at hx0 hx1
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- **The root squares eventually contain every ball around the origin** on a good pair (locally finite measure,
compatible exhausting system with off-grid origin, capped squares at all masses). -/
theorem eventually_ball_subset_rootSq {ν : Measure ℂ} (hν : ∀ K : Set ℂ, IsCompact K → ν K < ⊤)
    {q : ZeroConeRoot.DyCoord} (hw : IsOffGrid q.1 q.2.1 q.2.2 0) (h₁ : IsCompatible q.2.1)
    (h₂ : IsCompatible q.2.2) (hex : ⋃ j, squareAt q.1 q.2.1 q.2.2 j 0 = univ)
    (hcap : ∀ m : ℝ≥0∞, m ≠ 0 → m ≠ ∞ → ∃ S, IsCappedSquare (dyadicSquares q.1 q.2.1 q.2.2) (⇑ν) m 0 S)
    (r : ℝ) :
    ∀ᶠ n : ℕ in atTop, Metric.ball (0 : ReflectedGMS.Plane) r ⊆
      planeSquare (rootSqRe ν q ((n : ℝ≥0∞) + 1)) (rootSqIm ν q ((n : ℝ≥0∞) + 1))
        (rootSqSide ν q ((n : ℝ≥0∞) + 1)) := by
  have hgen := tendsto_rootGen_atTop hν hw hcap
  have hA := hgen.eventually (eventually_mem_squareAt h₁ h₂ hw hex ⟨-r, -r⟩)
  have hB := hgen.eventually (eventually_mem_squareAt h₁ h₂ hw hex ⟨r, r⟩)
  filter_upwards [hA, hB] with n hn1 hn2
  have e : ∀ j : ℤ, squareAt q.1 q.2.1 q.2.2 j 0 =
      cornerSquare (gridFloor q.1 q.2.1 j 0) (gridFloor q.1 q.2.2 j 0) ((2 : ℝ) ^ (q.1 + (j : ℝ))) := by
    intro j
    rw [squareAt, Complex.zero_re, Complex.zero_im]
  rw [e] at hn1 hn2
  exact ball_subset_planeSquare hn1 hn2

/-! ## The first visit and the quantum-time curve -/

/-! ## The polygonal configuration of a curve -/

theorem phaseShiftedCurve_one (θ : ℝ) (q : C(ℝ, ℂ)) : phaseShiftedCurve 1 θ q = curveTimeTranslate θ q := by
  ext t
  show q (t + 1 * θ) = q (t + θ)
  rw [one_mul]

theorem curveTimeTranslate_intCast_zero (q : C(ℝ, ℂ)) : curveTimeTranslate ((0 : ℤ) : ℝ) q = q := by
  ext t
  show q (t + ((0 : ℤ) : ℝ)) = q t
  rw [Int.cast_zero, add_zero]

/-- **Integer relabelling of the phase**: with `θ' = (θ − τ) mod 1`, the polygonal configuration of the curve
`C⁻¹ (q(· + τ + θ') − z)` is that of `C⁻¹ (q(· + θ) − z)`, since `τ + θ' − θ` is an integer. -/
theorem curveConfig_toIcoMod (H₀ : GMSSpace) (C : ℝ) (z : ℂ) (τ θ : ℝ) (q : C(ℝ, ℂ)) :
    curveConfig H₀ (curveTimeTranslate (toIcoMod (zero_lt_one' ℝ) 0 (θ + -τ))
        (curveSimilarityPullback C z (curveTimeTranslate τ q))) =
      curveConfig H₀ (curveSimilarityPullback C z (curveTimeTranslate θ q)) := by
  set k : ℤ := toIcoDiv (zero_lt_one' ℝ) 0 (θ + -τ)
  have hmod : toIcoMod (zero_lt_one' ℝ) 0 (θ + -τ) = θ + -τ - k := by
    have h := self_sub_toIcoMod (zero_lt_one' ℝ) (0 : ℝ) (θ + -τ)
    rw [zsmul_eq_mul, mul_one] at h
    linarith
  have hcurve : curveTimeTranslate (toIcoMod (zero_lt_one' ℝ) 0 (θ + -τ))
      (curveSimilarityPullback C z (curveTimeTranslate τ q)) =
      shiftCurve (-k) (curveSimilarityPullback C z (curveTimeTranslate θ q)) := by
    ext t
    show ((C⁻¹ : ℝ) : ℂ) * (q (t + toIcoMod (zero_lt_one' ℝ) 0 (θ + -τ) + τ) - z) =
      ((C⁻¹ : ℝ) : ℂ) * (q (t + ((-k : ℤ) : ℝ) + θ) - z)
    rw [hmod, show t + (θ + -τ - k) + τ = t + ((-k : ℤ) : ℝ) + θ by push_cast; ring]
  unfold curveConfig
  rw [hcurve, polygonalConfig_curveCode_shiftCurve]

/-- A configuration similar to `X` with factor `exp c` and centre `z` is `similarityConfig c z X`. -/
theorem similarityConfig_eq_of_isSimilar {c : ℝ} {z : ReflectedGMS.Plane} {X Y : GMSSpace} {s : ℝ}
    {u : ReflectedGMS.Plane} {hs : 0 < s} (h : IsSimilar s u hs X Y) (hsc : s = Real.exp c) (hu : u = z) :
    similarityConfig c z X = Y := by
  have h' : Y.1 = X.1.similarity s u hs := h
  apply Subtype.ext
  show X.1.similarity (Real.exp c) z (Real.exp_pos c) = Y.1
  rw [h']
  subst hsc hu
  rfl

section ZeroCone

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {X X₀ hIG₀ : Ω → Field} {B B' B₀ B₀' : ℝ≥0 → Ω → ℝ} {U : Ω → ℝ}
  {ηL η η₀ : Ω → C(ℝ, ℂ)} {bm : Ω → Path2}

set_option maxHeartbeats 400000 in
/-- **Exact rerooting of the zero-cone polygonal configuration at uniform points of capped squares**: the clauses
of `ExactSquareRerooting` for the law of `Φ_G p = polygonalConfig H₀ (phaseShiftedData η₀ G 1 p)` under
`P ⊗ Unif[0, 1]`. The squares are the capped squares `Ŝ_{n+1}` of an independent uniform dyadic system (largest
squares of the chain at the origin of zero-cone quantum mass at most `n + 1`), the roots are uniform in them, and
the scales are those of Lemma A.4 of Gwynne–Miller–Sheffield (arXiv:1705.11161v5, p. 38), and the
configuration of the rerooted curve is the similarity image of the configuration
(`isSimilar_polygonalConfig_curveCode`). -/
theorem exactSquareIdentity_polygonal (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm)
    (hγ : γ ∈ Ioo (0 : ℝ) 2) (H₀ : GMSSpace) (hA4 : ZeroConeUniformRootLemmaA4 γ hγ)
    (hS : SpaceFillingSLESimilarityLaw D hγ)
    (hK : Measurable (polygonalConfig H₀))
    {G : Ω → Path2} (hG : IsZeroConeBoundaryPair D hγ G) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (H : Ω' → GMSSpace),
      IsProbabilityMeasure P' ∧ AEMeasurable H P' ∧
      ∃ a b ℓ : ℕ → Ω' → ℝ, (∀ n, Measurable (a n) ∧ Measurable (b n) ∧ Measurable (ℓ n)) ∧
        (∀ n ω, 0 < ℓ n ω) ∧
        (∀ᵐ ω ∂P', ∀ r : ℝ, ∀ᶠ n in atTop,
          Metric.ball (0 : ReflectedGMS.Plane) r ⊆ planeSquare (a n ω) (b n ω) (ℓ n ω)) ∧
        ∃ c : ℕ → Ω' × ReflectedGMS.Plane → ℝ, (∀ n, Measurable (c n)) ∧
          ∀ n (F : GMSSpace → ℝ≥0∞), Measurable F →
            ∫⁻ ω, (⨍⁻ z in planeSquare (a n ω) (b n ω) (ℓ n ω),
              F (similarityConfig (c n (ω, z)) z (H ω)) ∂volume) ∂P' =
            ∫⁻ H', F H' ∂((P.prod zeroConePhase).map fun p =>
              polygonalConfig H₀ (phaseShiftedData η₀ G 1 p)) := by
  have hP : IsProbabilityMeasure P := D.isProbabilityMeasure
  -- the measurable version of the field, the quantum-time curve and Lemma A.4
  obtain ⟨H', hH'm, hH'ind, hH'eq⟩ := exists_zeroConeField_version_indepFun_igCurve D hγ
  obtain ⟨qc, hqcm, hqca, hqcov⟩ := zeroConeQuantumCurveCovariance D hγ (zeroConeAreaCoordinateChange γ hγ)
  have hηm : Measurable ηL := D.measurable_curves.1
  have hMv := ZeroConeRoot.ae_isVagueLimitC_fieldArea hγ D.gff₀ D.bm_B₀ D.bm_B₀' D.indep_cone₀.1
    D.indep_cone₀.2
  obtain ⟨hA2, hlaw⟩ := hA4 P X₀ B₀ B₀' hP D.gff₀ D.bm_B₀ D.bm_B₀' D.indep_cone₀.1 D.indep_cone₀.2
    (ZeroConeRoot.fieldArea γ) (ZeroConeRoot.measurable_fieldArea γ) hMv
  have hgood := ZeroConeRoot.ae_goodPair (M := ZeroConeRoot.fieldArea γ) (hMv.mono fun _ hh => hh.1) hA2
  set μh : Measure Field := P.map (zeroConeFieldOf γ X₀ B₀ B₀')
  set lam : Measure C(ℝ, ℂ) := P.map ηL with hlam
  have hμH' : P.map H' = μh := Measure.map_congr hH'eq
  have hpair : P.map (fun ω => (H' ω, ηL ω)) = μh.prod lam := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hH'm.aemeasurable hηm.aemeasurable).1 hH'ind, hμH', hlam]
  have : IsProbabilityMeasure μh := by
    show IsProbabilityMeasure (P.map (zeroConeFieldOf γ X₀ B₀ B₀'))
    infer_instance
  have : IsProbabilityMeasure lam := by
    show IsProbabilityMeasure (P.map ηL)
    infer_instance
  have hpm : Measurable fun ω => (H' ω, ηL ω) := hH'm.prodMk hηm
  have hm0 : ∀ n : ℕ, ((n : ℝ≥0∞) + 1) ≠ 0 := fun n => (zero_lt_one.trans_le le_add_self).ne'
  have hmtop : ∀ n : ℕ, ((n : ℝ≥0∞) + 1) ≠ ∞ := fun n =>
    ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩
  set Zs : ℕ → Field × ZeroConeRoot.DyCoord × (ℝ × ℝ) → ℂ := fun n x =>
    ZeroConeRoot.rootSample (ZeroConeRoot.fieldArea γ x.1) x.2.1 ((n : ℝ≥0∞) + 1) x.2.2
  have hZs : ∀ n, Measurable (Zs n) := fun n =>
    ZeroConeRoot.measurable_rootSample_comp ((ZeroConeRoot.measurable_fieldArea γ).comp measurable_fst)
      measurable_snd.fst measurable_snd.snd _
  choose Cn hCnm hCnpos hCnlaw using fun n : ℕ =>
    hlaw ((n : ℝ≥0∞) + 1) (hm0 n) (hmtop n) (Zs n) (hZs n)
      (ZeroConeRoot.ae_rootSample_affine hgood (hm0 n) (hmtop n))
  -- the squares and the scales on the extended space `((ω, θ), (q, v))`
  let Φ : Ω × ℝ → GMSSpace := fun p => polygonalConfig H₀ (phaseShiftedData η₀ G 1 p)
  let N : Ω → Measure ℂ := fun ω => ZeroConeRoot.fieldArea γ (H' ω)
  have hN : Measurable N := (ZeroConeRoot.measurable_fieldArea γ).comp hH'm
  let a : ℕ → (Ω × ℝ) × (ZeroConeRoot.DyCoord × ℝ) → ℝ := fun n w =>
    rootSqRe (N w.1.1) w.2.1 ((n : ℝ≥0∞) + 1)
  let b : ℕ → (Ω × ℝ) × (ZeroConeRoot.DyCoord × ℝ) → ℝ := fun n w =>
    rootSqIm (N w.1.1) w.2.1 ((n : ℝ≥0∞) + 1)
  let ℓ : ℕ → (Ω × ℝ) × (ZeroConeRoot.DyCoord × ℝ) → ℝ := fun n w =>
    rootSqSide (N w.1.1) w.2.1 ((n : ℝ≥0∞) + 1)
  have hNq : Measurable fun w : (Ω × ℝ) × (ZeroConeRoot.DyCoord × ℝ) => (N w.1.1, w.2.1) :=
    (hN.comp measurable_fst.fst).prodMk measurable_snd.fst
  have ha : ∀ n, Measurable (a n) := fun n => (measurable_rootSqRe _).comp hNq
  have hb : ∀ n, Measurable (b n) := fun n => (measurable_rootSqIm _).comp hNq
  have hℓ : ∀ n, Measurable (ℓ n) := fun n => (measurable_rootSqSide _).comp hNq
  have hℓpos : ∀ n w, 0 < ℓ n w := fun n w => rootSqSide_pos _ _ _
  let uOf : ℕ → (Ω × ℝ) × (ZeroConeRoot.DyCoord × ℝ) → ReflectedGMS.Plane → ℝ × ℝ := fun n w z =>
    ((z 0 - a n w) / ℓ n w, (z 1 - b n w) / ℓ n w)
  let c : ℕ → ((Ω × ℝ) × (ZeroConeRoot.DyCoord × ℝ)) × ReflectedGMS.Plane → ℝ := fun n y =>
    -Real.log (Cn n (H' y.1.1.1, (y.1.2.1, (uOf n y.1 y.2, y.1.2.2))))
  have hz0 : Measurable fun z : ReflectedGMS.Plane => z 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
  have hz1 : Measurable fun z : ReflectedGMS.Plane => z 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
  have huOf : ∀ n, Measurable fun y : ((Ω × ℝ) × (ZeroConeRoot.DyCoord × ℝ)) × ReflectedGMS.Plane =>
      uOf n y.1 y.2 := fun n =>
    (((hz0.comp measurable_snd).sub ((ha n).comp measurable_fst)).div ((hℓ n).comp measurable_fst)).prodMk
      (((hz1.comp measurable_snd).sub ((hb n).comp measurable_fst)).div ((hℓ n).comp measurable_fst))
  have hc : ∀ n, Measurable (c n) := fun n =>
    (Real.measurable_log.comp ((hCnm n).comp ((hH'm.comp measurable_fst.fst.fst).prodMk
      (measurable_fst.snd.fst.prodMk ((huOf n).prodMk measurable_fst.snd.snd))))).neg
  -- the curve configurations
  have hcfg : Measurable (curveConfig H₀) := measurable_curveConfig hK
  have hcSP := measurable_curveSimilarityPullback_joint
  have hctt := measurable_curveTimeTranslate
  -- almost surely `Φ` is the configuration of the shifted quantum-time curve, which is valid
  have hqa' : ∀ᵐ ω ∂P, qc (H' ω, ηL ω) = η₀ ω := by
    filter_upwards [hqca, hH'eq] with ω h1 h2
    rw [h2, h1]
  have hR1 : ∀ᵐ p ∂P.prod zeroConePhase,
      Φ p = curveConfig H₀ (curveTimeTranslate p.2 (qc (H' p.1, ηL p.1))) ∧
      UnitMeshValid (curveDatum (curveTimeTranslate p.2 (qc (H' p.1, ηL p.1)))) := by
    filter_upwards [ae_polygonalConfig_eq_curveConfig_and_valid D hγ hG H₀,
      Measure.quasiMeasurePreserving_fst.ae hqa'] with p h1 h2
    rw [h2]
    exact h1
  have hQm : Measurable fun p : Ω × ℝ => curveTimeTranslate p.2 (qc (H' p.1, ηL p.1)) :=
    hctt.comp ((hqcm.comp ((hH'm.comp measurable_fst).prodMk (hηm.comp measurable_fst))).prodMk
      measurable_snd)
  have hΦae : Φ =ᵐ[P.prod zeroConePhase]
      fun p => curveConfig H₀ (curveTimeTranslate p.2 (qc (H' p.1, ηL p.1))) :=
    hR1.mono fun p hp => hp.1
  have hΦm : AEMeasurable Φ (P.prod zeroConePhase) := ⟨_, hcfg.comp hQm, hΦae⟩
  -- the rerooted curve and the rerooting maps
  let cvp : ℕ → (Field × C(ℝ, ℂ)) × ℝ → ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ → C(ℝ, ℂ) := fun n y x =>
    curveSimilarityPullback (Cn n (y.1.1, x)) (Zs n (y.1.1, x.1, x.2.1)) (curveTimeTranslate y.2 (qc y.1))
  have hcvp : ∀ n, Measurable fun p : ((Field × C(ℝ, ℂ)) × ℝ) × (ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ) =>
      cvp n p.1 p.2 := fun n =>
    hcSP.comp ((((hCnm n).comp (measurable_fst.fst.fst.prodMk measurable_snd)).prodMk
      ((hZs n).comp (measurable_fst.fst.fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst)))).prodMk
      (hctt.comp ((hqcm.comp measurable_fst.fst).prodMk measurable_fst.snd)))
  let fT : ℕ → Field × (ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ) → Field := fun n x =>
    lqgSimilarityField γ (Cn n x) (Zs n (x.1, x.2.1, x.2.2.1)) x.1
  let gT : ℕ → (Field × (ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ)) × C(ℝ, ℂ) → C(ℝ, ℂ) := fun n y =>
    affineReroot (Zs n (y.1.1, y.1.2.1, y.1.2.2.1)) (Cn n y.1) 0 y.2
  have hZs' : ∀ n, Measurable fun x : Field × (ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ) =>
      Zs n (x.1, x.2.1, x.2.2.1) := fun n =>
    (hZs n).comp (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst))
  have hfT : ∀ n, Measurable (fT n) := by
    intro n
    have h := (measurable_lqgSimilarityAction γ).comp (((hCnm n).prodMk (hZs' n)).prodMk measurable_fst)
    have e : fT n = fun x => lqgSimilarityAction γ (Cn n x, Zs n (x.1, x.2.1, x.2.2.1)) x.1 :=
      funext fun x => (lqgSimilarityAction_of_pos γ (t := (Cn n x, Zs n (x.1, x.2.1, x.2.2.1))) (hCnpos n x) x.1).symm
    rw [e]
    exact h
  have hgT : ∀ n, Measurable (gT n) := fun n =>
    measurable_affineReroot_joint.comp ((((hCnm n).comp measurable_fst).prodMk
      ((hZs' n).comp measurable_fst)).prodMk measurable_snd)
  -- the rerooted field and curve have the law of the field and curve
  have hR2 : ∀ n, ((μh.prod (ZeroConeRoot.uniformDyadicLaw.prod (ZeroConeRoot.unifSquareLaw.prod (unifIco 1)))).prod
      lam).map (fun y => (fT n y.1, gT n y)) = μh.prod lam := by
    intro n
    have hmap : (μh.prod (ZeroConeRoot.uniformDyadicLaw.prod (ZeroConeRoot.unifSquareLaw.prod (unifIco 1)))).map
        (fT n) = μh := hCnlaw n
    rw [map_prod_skew_eq (hfT n) (hgT n), hmap]
    intro x
    have h := (hS (Cn n x) (hCnpos n x) (Zs n (x.1, x.2.1, x.2.2.1))).map_eq
    show (P.map ηL).map (affineReroot (Zs n (x.1, x.2.1, x.2.2.1)) (Cn n x) 0) = P.map ηL
    rw [Measure.map_map (measurable_affineReroot _ _) hηm]
    exact h
  refine ⟨(Ω × ℝ) × (ZeroConeRoot.DyCoord × ℝ), inferInstance,
    (P.prod zeroConePhase).prod (ZeroConeRoot.uniformDyadicLaw.prod (unifIco 1)), fun w => Φ w.1, inferInstance,
    ⟨fun w => curveConfig H₀ (curveTimeTranslate w.1.2 (qc (H' w.1.1, ηL w.1.1))),
      (hcfg.comp hQm).comp measurable_fst, Measure.quasiMeasurePreserving_fst.ae_eq_comp hΦae⟩,
    a, b, ℓ, fun n => ⟨ha n, hb n, hℓ n⟩, hℓpos, ?_, c, hc, ?_⟩
  · -- the squares eventually contain every ball around the origin
    have hgood' : ∀ᵐ x ∂μh.prod ZeroConeRoot.uniformDyadicLaw,
        (∀ K : Set ℂ, IsCompact K → ZeroConeRoot.fieldArea γ x.1 K < ⊤) ∧
        IsOffGrid x.2.1 x.2.2.1 x.2.2.2 0 ∧
        (∀ m : ℝ≥0∞, m ≠ 0 → m ≠ ∞ →
          ∃ S, IsCappedSquare (dyadicSquares x.2.1 x.2.2.1 x.2.2.2) (⇑(ZeroConeRoot.fieldArea γ x.1)) m 0 S) ∧
        (IsCompatible x.2.2.1 ∧ IsCompatible x.2.2.2) ∧ ⋃ j, squareAt x.2.1 x.2.2.1 x.2.2.2 j 0 = univ := by
      filter_upwards [hgood, ZeroConeRoot.ae_prod_snd_of_ae (μ := μh)
        LatticeProb.DyadicOffset.ae_isCompatible_system, ZeroConeRoot.ae_prod_snd_of_ae (μ := μh)
        LatticeProb.DyadicOffset.ae_iUnion_squareAt_eq_univ] with x h1 h2 h3
      exact ⟨h1.1, h1.2.1, h1.2.2, h2, h3 0⟩
    have hmeas : AEMeasurable (fun w : (Ω × ℝ) × (ZeroConeRoot.DyCoord × ℝ) => (H' w.1.1, w.2.1))
        ((P.prod zeroConePhase).prod (ZeroConeRoot.uniformDyadicLaw.prod (unifIco 1))) :=
      ((hH'm.comp measurable_fst.fst).prodMk measurable_snd.fst).aemeasurable
    have hmapP : ((P.prod zeroConePhase).prod (ZeroConeRoot.uniformDyadicLaw.prod (unifIco 1))).map
        (fun w : (Ω × ℝ) × (ZeroConeRoot.DyCoord × ℝ) => (H' w.1.1, w.2.1)) =
        μh.prod ZeroConeRoot.uniformDyadicLaw := by
      have h1 : (fun w : (Ω × ℝ) × (ZeroConeRoot.DyCoord × ℝ) => (H' w.1.1, w.2.1)) =
          Prod.map (H' ∘ Prod.fst) Prod.fst := rfl
      rw [h1, ← Measure.map_prod_map _ _ (hH'm.comp measurable_fst) measurable_fst,
        ← Measure.map_map hH'm measurable_fst, Measure.map_fst_prod, Measure.map_fst_prod, measure_univ,
        measure_univ, one_smul, one_smul, hμH']
    rw [← hmapP] at hgood'
    filter_upwards [ae_of_ae_map hmeas hgood'] with w hw r
    exact eventually_ball_subset_rootSq hw.1 hw.2.1 hw.2.2.2.1.1 hw.2.2.2.1.2 hw.2.2.2.2 hw.2.2.1 r
  · intro n F hF
    have hΛ : Measurable fun p : ((Field × C(ℝ, ℂ)) × ℝ) × (ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ) =>
        F (curveConfig H₀ (cvp n p.1 p.2)) := hF.comp (hcfg.comp (hcvp n))
    -- Step 1: the integrand in terms of the rerooted curve
    let Gm : ((Ω × ℝ) × (ZeroConeRoot.DyCoord × ℝ)) → ReflectedGMS.Plane → ℝ≥0∞ := fun w z =>
      F (curveConfig H₀ (curveSimilarityPullback (Real.exp (-c n (w, z)))
        (Complex.orthonormalBasisOneI.repr.symm z) (curveTimeTranslate w.1.2 (qc (H' w.1.1, ηL w.1.1)))))
    have hGm : Measurable fun y : ((Ω × ℝ) × (ZeroConeRoot.DyCoord × ℝ)) × ReflectedGMS.Plane =>
        Gm y.1 y.2 :=
      hF.comp (hcfg.comp (hcSP.comp (((Real.measurable_exp.comp (hc n).neg).prodMk
        (Complex.orthonormalBasisOneI.repr.symm.continuous.measurable.comp measurable_snd)).prodMk
        (hQm.comp measurable_fst.fst))))
    have hstep1 : ∀ᵐ w ∂(P.prod zeroConePhase).prod (ZeroConeRoot.uniformDyadicLaw.prod (unifIco 1)),
        ∀ z, F (similarityConfig (c n (w, z)) z (Φ w.1)) = Gm w z := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hR1] with w hw z
      obtain ⟨hΦw, hval⟩ := hw
      show F (similarityConfig (c n (w, z)) z (Φ w.1)) =
        F (curveConfig H₀ (curveSimilarityPullback (Real.exp (-c n (w, z)))
          (Complex.orthonormalBasisOneI.repr.symm z) (curveTimeTranslate w.1.2 (qc (H' w.1.1, ηL w.1.1)))))
      rw [hΦw]
      congr 1
      have h := isSimilar_polygonalConfig_curveCode H₀ hval 0 (Real.exp_pos (-c n (w, z)))
        (Complex.orthonormalBasisOneI.repr.symm z)
      rw [curveTimeTranslate_intCast_zero] at h
      exact similarityConfig_eq_of_isSimilar h (by rw [Real.exp_neg, inv_inv])
        (LinearIsometryEquiv.apply_symm_apply _ z)
    -- Step 2: the average over the square through the affine parametrization
    have hstep2 : ∀ w : (Ω × ℝ) × (ZeroConeRoot.DyCoord × ℝ),
        ⨍⁻ z in planeSquare (a n w) (b n w) (ℓ n w), Gm w z ∂volume =
          ∫⁻ u, F (curveConfig H₀ (cvp n ((H' w.1.1, ηL w.1.1), w.1.2) (w.2.1, (u, w.2.2))))
            ∂ZeroConeRoot.unifSquareLaw := by
      intro w
      rw [setLAverage_planeSquare_eq_lintegral (g := fun z => Gm w z) (hℓpos n w)
        (hGm.comp (measurable_const.prodMk measurable_id))]
      refine lintegral_congr fun u => ?_
      have hu : uOf n w (Complex.orthonormalBasisOneI.repr
          (((a n w + ℓ n w * u.1 : ℝ) : ℂ) + ((b n w + ℓ n w * u.2 : ℝ) : ℂ) * Complex.I)) = u := by
        refine Prod.ext ?_ ?_
        · show (Complex.orthonormalBasisOneI.repr
            (((a n w + ℓ n w * u.1 : ℝ) : ℂ) + ((b n w + ℓ n w * u.2 : ℝ) : ℂ) * Complex.I) 0 - a n w) /
              ℓ n w = u.1
          rw [repr_ofReal_add_mul_I_zero, add_sub_cancel_left, mul_div_cancel_left₀ _ (hℓpos n w).ne']
        · show (Complex.orthonormalBasisOneI.repr
            (((a n w + ℓ n w * u.1 : ℝ) : ℂ) + ((b n w + ℓ n w * u.2 : ℝ) : ℂ) * Complex.I) 1 - b n w) /
              ℓ n w = u.2
          rw [repr_ofReal_add_mul_I_one, add_sub_cancel_left, mul_div_cancel_left₀ _ (hℓpos n w).ne']
      show F (curveConfig H₀ (curveSimilarityPullback (Real.exp (-(-Real.log (Cn n (H' w.1.1, (w.2.1,
          (uOf n w (Complex.orthonormalBasisOneI.repr
            (((a n w + ℓ n w * u.1 : ℝ) : ℂ) + ((b n w + ℓ n w * u.2 : ℝ) : ℂ) * Complex.I)), w.2.2)))))))
          (Complex.orthonormalBasisOneI.repr.symm (Complex.orthonormalBasisOneI.repr
            (((a n w + ℓ n w * u.1 : ℝ) : ℂ) + ((b n w + ℓ n w * u.2 : ℝ) : ℂ) * Complex.I)))
          (curveTimeTranslate w.1.2 (qc (H' w.1.1, ηL w.1.1))))) = _
      rw [hu, neg_neg, Real.exp_log (hCnpos n _), LinearIsometryEquiv.symm_apply_apply]
      rfl
    -- measurability of the iterated integrands
    have hinner : Measurable fun w : (Ω × ℝ) × (ZeroConeRoot.DyCoord × ℝ) =>
        ∫⁻ u, F (curveConfig H₀ (cvp n ((H' w.1.1, ηL w.1.1), w.1.2) (w.2.1, (u, w.2.2))))
          ∂ZeroConeRoot.unifSquareLaw :=
      (hΛ.comp ((((hH'm.comp measurable_fst.fst.fst).prodMk (hηm.comp measurable_fst.fst.fst)).prodMk
        measurable_fst.fst.snd).prodMk (measurable_fst.snd.fst.prodMk
          (measurable_snd.prodMk measurable_fst.snd.snd)))).lintegral_prod_right'
    have hΨm : Measurable fun y : (Field × C(ℝ, ℂ)) × ℝ =>
        ∫⁻ x, F (curveConfig H₀ (cvp n y x))
          ∂(ZeroConeRoot.uniformDyadicLaw.prod (ZeroConeRoot.unifSquareLaw.prod (unifIco 1))) :=
      hΛ.lintegral_prod_right'
    have hm4 : Measurable fun p : Ω × ℝ =>
        ∫⁻ x, F (curveConfig H₀ (cvp n ((H' p.1, ηL p.1), p.2) x))
          ∂(ZeroConeRoot.uniformDyadicLaw.prod (ZeroConeRoot.unifSquareLaw.prod (unifIco 1))) :=
      hΨm.comp ((hpm.comp measurable_fst).prodMk measurable_snd)
    have hΘm : Measurable fun he : Field × C(ℝ, ℂ) =>
        ∫⁻ θ, ∫⁻ x, F (curveConfig H₀ (cvp n (he, θ) x))
          ∂(ZeroConeRoot.uniformDyadicLaw.prod (ZeroConeRoot.unifSquareLaw.prod (unifIco 1))) ∂zeroConePhase :=
      hΨm.lintegral_prod_right'
    -- Step 5: at good pairs, the rerooting identity in the phase
    let Ξ : Field × C(ℝ, ℂ) → ℝ≥0∞ := fun he =>
      ∫⁻ θ, F (curveConfig H₀ (curveTimeTranslate θ (qc he))) ∂zeroConePhase
    have hΞm : Measurable Ξ :=
      (hF.comp (hcfg.comp (hctt.comp ((hqcm.comp measurable_fst).prodMk measurable_snd)))).lintegral_prod_right'
    have hstep5 : ∀ᵐ h ∂μh, ∀ᵐ e ∂lam,
        ∫⁻ θ, ∫⁻ x, F (curveConfig H₀ (cvp n ((h, e), θ) x))
          ∂(ZeroConeRoot.uniformDyadicLaw.prod (ZeroConeRoot.unifSquareLaw.prod (unifIco 1))) ∂zeroConePhase =
          ∫⁻ x, Ξ (fT n (h, x), gT n ((h, x), e))
            ∂(ZeroConeRoot.uniformDyadicLaw.prod (ZeroConeRoot.unifSquareLaw.prod (unifIco 1))) := by
      filter_upwards [hqcov] with h hh
      filter_upwards [hh] with e he
      have hsw : AEMeasurable (Function.uncurry fun (θ : ℝ) (x : ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ) =>
          F (curveConfig H₀ (cvp n ((h, e), θ) x)))
          (zeroConePhase.prod (ZeroConeRoot.uniformDyadicLaw.prod (ZeroConeRoot.unifSquareLaw.prod (unifIco 1)))) :=
        (hΛ.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable
      rw [lintegral_lintegral_swap hsw]
      refine lintegral_congr fun x => ?_
      obtain ⟨τ, hτ⟩ := he (Cn n (h, x)) (hCnpos n _) (Zs n (h, x.1, x.2.1))
      have hg : Measurable fun θ : ℝ =>
          F (curveConfig H₀ (curveTimeTranslate θ (qc (fT n (h, x), gT n ((h, x), e))))) :=
        hF.comp (hcfg.comp (hctt.comp (measurable_const.prodMk measurable_id)))
      calc ∫⁻ θ, F (curveConfig H₀ (cvp n ((h, e), θ) x)) ∂zeroConePhase
          = ∫⁻ θ, F (curveConfig H₀ (curveTimeTranslate (toIcoMod (zero_lt_one' ℝ) 0 (θ + -τ))
              (qc (fT n (h, x), gT n ((h, x), e))))) ∂zeroConePhase := by
            refine lintegral_congr fun θ => ?_
            show F (curveConfig H₀ (curveSimilarityPullback (Cn n (h, x)) (Zs n (h, x.1, x.2.1))
              (curveTimeTranslate θ (qc (h, e))))) = _
            rw [← curveConfig_toIcoMod H₀ (Cn n (h, x)) (Zs n (h, x.1, x.2.1)) τ θ (qc (h, e)), ← hτ]
        _ = Ξ (fT n (h, x), gT n ((h, x), e)) := lintegral_zeroConePhase_toIcoMod hg (-τ)
    have hTm : Measurable fun y : (Field × (ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ)) × C(ℝ, ℂ) =>
        (fT n y.1, gT n y) := ((hfT n).comp measurable_fst).prodMk (hgT n)
    have hm : Measurable fun y : (Field × (ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ)) × C(ℝ, ℂ) =>
        Ξ (fT n y.1, gT n y) := hΞm.comp hTm
    have hm7 : Measurable fun p : Field × C(ℝ, ℂ) => ∫⁻ x, Ξ (fT n (p.1, x), gT n ((p.1, x), p.2))
        ∂(ZeroConeRoot.uniformDyadicLaw.prod (ZeroConeRoot.unifSquareLaw.prod (unifIco 1))) :=
      (hm.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)).lintegral_prod_right'
    have hm10 : Measurable fun p : Ω × ℝ =>
        F (curveConfig H₀ (curveTimeTranslate p.2 (qc (H' p.1, ηL p.1)))) := hF.comp (hcfg.comp hQm)
    -- the chain of identities
    calc ∫⁻ w, (⨍⁻ z in planeSquare (a n w) (b n w) (ℓ n w),
          F (similarityConfig (c n (w, z)) z (Φ w.1)) ∂volume)
            ∂((P.prod zeroConePhase).prod (ZeroConeRoot.uniformDyadicLaw.prod (unifIco 1)))
        = ∫⁻ w, (⨍⁻ z in planeSquare (a n w) (b n w) (ℓ n w), Gm w z ∂volume)
            ∂((P.prod zeroConePhase).prod (ZeroConeRoot.uniformDyadicLaw.prod (unifIco 1))) := by
          refine lintegral_congr_ae ?_
          filter_upwards [hstep1] with w hw
          simp only [hw]
      _ = ∫⁻ w, ∫⁻ u, F (curveConfig H₀ (cvp n ((H' w.1.1, ηL w.1.1), w.1.2) (w.2.1, (u, w.2.2))))
            ∂ZeroConeRoot.unifSquareLaw
            ∂((P.prod zeroConePhase).prod (ZeroConeRoot.uniformDyadicLaw.prod (unifIco 1))) :=
          lintegral_congr hstep2
      _ = ∫⁻ p, ∫⁻ w₂, ∫⁻ u, F (curveConfig H₀ (cvp n ((H' p.1, ηL p.1), p.2) (w₂.1, (u, w₂.2))))
            ∂ZeroConeRoot.unifSquareLaw ∂(ZeroConeRoot.uniformDyadicLaw.prod (unifIco 1))
            ∂(P.prod zeroConePhase) := lintegral_prod _ hinner.aemeasurable
      _ = ∫⁻ p, ∫⁻ x, F (curveConfig H₀ (cvp n ((H' p.1, ηL p.1), p.2) x))
            ∂(ZeroConeRoot.uniformDyadicLaw.prod (ZeroConeRoot.unifSquareLaw.prod (unifIco 1)))
            ∂(P.prod zeroConePhase) :=
          lintegral_congr fun p => lintegral_prod_swap_mid
            (f := fun x => F (curveConfig H₀ (cvp n ((H' p.1, ηL p.1), p.2) x)))
            (hΛ.comp (measurable_const.prodMk measurable_id))
      _ = ∫⁻ ω, ∫⁻ θ, ∫⁻ x, F (curveConfig H₀ (cvp n ((H' ω, ηL ω), θ) x))
            ∂(ZeroConeRoot.uniformDyadicLaw.prod (ZeroConeRoot.unifSquareLaw.prod (unifIco 1)))
            ∂zeroConePhase ∂P := lintegral_prod _ hm4.aemeasurable
      _ = ∫⁻ he, ∫⁻ θ, ∫⁻ x, F (curveConfig H₀ (cvp n (he, θ) x))
            ∂(ZeroConeRoot.uniformDyadicLaw.prod (ZeroConeRoot.unifSquareLaw.prod (unifIco 1)))
            ∂zeroConePhase ∂(μh.prod lam) := by
          rw [← hpair, lintegral_map hΘm hpm]
      _ = ∫⁻ h, ∫⁻ e, ∫⁻ θ, ∫⁻ x, F (curveConfig H₀ (cvp n ((h, e), θ) x))
            ∂(ZeroConeRoot.uniformDyadicLaw.prod (ZeroConeRoot.unifSquareLaw.prod (unifIco 1)))
            ∂zeroConePhase ∂lam ∂μh := lintegral_prod _ hΘm.aemeasurable
      _ = ∫⁻ h, ∫⁻ e, ∫⁻ x, Ξ (fT n (h, x), gT n ((h, x), e))
            ∂(ZeroConeRoot.uniformDyadicLaw.prod (ZeroConeRoot.unifSquareLaw.prod (unifIco 1))) ∂lam ∂μh := by
          refine lintegral_congr_ae ?_
          filter_upwards [hstep5] with h hh
          exact lintegral_congr_ae hh
      _ = ∫⁻ p, ∫⁻ x, Ξ (fT n (p.1, x), gT n ((p.1, x), p.2))
            ∂(ZeroConeRoot.uniformDyadicLaw.prod (ZeroConeRoot.unifSquareLaw.prod (unifIco 1)))
            ∂(μh.prod lam) := (lintegral_prod _ hm7.aemeasurable).symm
      _ = ∫⁻ y, Ξ (fT n y.1, gT n y)
            ∂((μh.prod (ZeroConeRoot.uniformDyadicLaw.prod (ZeroConeRoot.unifSquareLaw.prod (unifIco 1)))).prod
              lam) := lintegral_prod_reorder hm
      _ = ∫⁻ he, Ξ he ∂(μh.prod lam) := by rw [← hR2 n, lintegral_map hΞm hTm]
      _ = ∫⁻ ω, Ξ (H' ω, ηL ω) ∂P := by rw [← hpair, lintegral_map hΞm hpm]
      _ = ∫⁻ p, F (curveConfig H₀ (curveTimeTranslate p.2 (qc (H' p.1, ηL p.1)))) ∂(P.prod zeroConePhase) :=
          (lintegral_prod _ hm10.aemeasurable).symm
      _ = ∫⁻ p, F (Φ p) ∂(P.prod zeroConePhase) :=
          lintegral_congr_ae (hΦae.mono fun p hp => by simp only [hp])
      _ = ∫⁻ H'', F H'' ∂((P.prod zeroConePhase).map Φ) := (lintegral_map' hF.aemeasurable hΦm).symm

end ZeroCone

end MatedCRT.ZeroConePolygonal
