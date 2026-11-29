import MatedCRT.FirstPass.Derived.ZeroConePolygonalRerooting
import MatedCRT.FirstPass.Derived.ZeroConePolygonalMassTransport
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
construction and is not in the printed proof; it rests on Lemma A.4 at the uniform roots (`exists_rerootScales`), the
covariance of the quantum-time curve with the first visit time (`exists_quantumCurve_firstHit`) and the similarity
covariance of the configuration (`isSimilar_polygonalConfig_curveCode`).

Main declarations:

* `rootSqRe`, `rootSqIm`, `rootSqSide`: the corner and the side of the capped square, measurable in the area
  measure and the dyadic system; `eventually_ball_subset_rootSq`: the squares eventually contain every ball around
  the origin.
* `squareCurve`: the shifted quantum-time curve rerooted at the uniform root of a capped square;
  `lintegral_squareCurve_eq`: the configuration of the rerooted curve has the law of the configuration.
* `ae_polygonalConfig_eq_curveConfig_and_valid`: almost surely the configuration of the data is that of the shifted
  curve, and the datum is valid.
* `exactSquareRerooting_polygonal`: the clauses of `ExactSquareRerooting` for the law of `Φ_G`.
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
    exact (measurable_const_add a).aemeasurable
  calc ∫⁻ u in Ico (0 : ℝ) 1, f (a + ℓ * u)
      = ∫⁻ u, f (e u) ∂(volume.restrict (e ⁻¹' Ico a (a + ℓ))) := by rw [hpre]; simp only [he]
    _ = ∫⁻ x, f x ∂((volume.restrict (e ⁻¹' Ico a (a + ℓ))).map e) := (lintegral_map_equiv f e).symm
    _ = ∫⁻ x, f x ∂((volume.map e).restrict (Ico a (a + ℓ))) := by
        rw [e.measurableEmbedding.restrict_map]
    _ = (ENNReal.ofReal ℓ)⁻¹ * ∫⁻ x in Icc a (a + ℓ), f x := by
        rw [hmap, Measure.restrict_smul, lintegral_smul_measure,
          Measure.restrict_congr_set (Ico_ae_eq_Icc (μ := (volume : Measure ℝ))), ENNReal.ofReal_inv_of_pos hℓ,
          smul_eq_mul]

/-- Measurability of `g` at the point `x + i y` of the plane, in the coordinates `(x, y)`. -/
theorem measurable_comp_repr_ofReal_add_mul_I {g : ReflectedGMS.Plane → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun p : ℝ × ℝ => g (Complex.orthonormalBasisOneI.repr ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) := by
  have h1 : Measurable fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by fun_prop
  have h := hg.comp (Complex.orthonormalBasisOneI.repr.continuous.measurable.comp h1)
  simp only [Function.comp_def] at h
  exact h

/-- **The uniform average over a square as an iterated integral**:
`⨍_{[a, a + ℓ] × [b, b + ℓ]} g = ℓ⁻¹ ℓ⁻¹ ∫_a^{a + ℓ} ∫_b^{b + ℓ} g(x + i y) dy dx`. -/
theorem setLAverage_planeSquare_eq_iterated {a b ℓ : ℝ} (hℓ : 0 < ℓ) {g : ReflectedGMS.Plane → ℝ≥0∞}
    (hg : Measurable g) :
    ⨍⁻ z in planeSquare a b ℓ, g z ∂volume =
      (ENNReal.ofReal ℓ)⁻¹ * ((ENNReal.ofReal ℓ)⁻¹ * ∫⁻ x in Icc a (a + ℓ), ∫⁻ y in Icc b (b + ℓ),
        g (Complex.orthonormalBasisOneI.repr ((x : ℂ) + (y : ℂ) * Complex.I))) := by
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
  have hiter : ∫⁻ p in Icc a (a + ℓ) ×ˢ Icc b (b + ℓ),
        g (Complex.orthonormalBasisOneI.repr ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) =
      ∫⁻ x in Icc a (a + ℓ), ∫⁻ y in Icc b (b + ℓ),
        g (Complex.orthonormalBasisOneI.repr ((x : ℂ) + (y : ℂ) * Complex.I)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact lintegral_prod _ (measurable_comp_repr_ofReal_add_mul_I hg).aemeasurable
  have hℓ0 : ENNReal.ofReal ℓ ≠ 0 := (ENNReal.ofReal_pos.2 hℓ).ne'
  rw [setLAverage_eq, hint, hvol, hiter, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl hℓ0) (Or.inl ENNReal.ofReal_ne_top), mul_assoc]

/-- **The mean over the affine parametrization of a square as an iterated integral**:
`∫ g((a + ℓ u₁) + i (b + ℓ u₂)) du = ℓ⁻¹ ℓ⁻¹ ∫_a^{a + ℓ} ∫_b^{b + ℓ} g(x + i y) dy dx`, `u` uniform on `[0, 1)²`. -/
theorem lintegral_unifSquareLaw_affine {a b ℓ : ℝ} (hℓ : 0 < ℓ) {g : ReflectedGMS.Plane → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ u, g (Complex.orthonormalBasisOneI.repr
        (((a + ℓ * u.1 : ℝ) : ℂ) + ((b + ℓ * u.2 : ℝ) : ℂ) * Complex.I)) ∂ZeroConeRoot.unifSquareLaw =
      (ENNReal.ofReal ℓ)⁻¹ * ((ENNReal.ofReal ℓ)⁻¹ * ∫⁻ x in Icc a (a + ℓ), ∫⁻ y in Icc b (b + ℓ),
        g (Complex.orthonormalBasisOneI.repr ((x : ℂ) + (y : ℂ) * Complex.I))) := by
  have hℓ0 : ENNReal.ofReal ℓ ≠ 0 := (ENNReal.ofReal_pos.2 hℓ).ne'
  have hunif : (unifIco 1 : Measure ℝ) = volume.restrict (Ico (0 : ℝ) 1) := by
    simp [unifIco]
  have hm : Measurable fun u : ℝ × ℝ => g (Complex.orthonormalBasisOneI.repr
      (((a + ℓ * u.1 : ℝ) : ℂ) + ((b + ℓ * u.2 : ℝ) : ℂ) * Complex.I)) := by
    have hA : Measurable fun u : ℝ × ℝ => ((a + ℓ * u.1 : ℝ), (b + ℓ * u.2 : ℝ)) := by fun_prop
    have h := (measurable_comp_repr_ofReal_add_mul_I hg).comp hA
    simp only [Function.comp_def] at h
    exact h
  rw [ZeroConeRoot.unifSquareLaw, hunif, lintegral_prod _ hm.aemeasurable]
  have hin : ∀ u₁ : ℝ, ∫⁻ u₂ in Ico (0 : ℝ) 1, g (Complex.orthonormalBasisOneI.repr
        (((a + ℓ * u₁ : ℝ) : ℂ) + ((b + ℓ * u₂ : ℝ) : ℂ) * Complex.I)) =
      (ENNReal.ofReal ℓ)⁻¹ * ∫⁻ y in Icc b (b + ℓ),
        g (Complex.orthonormalBasisOneI.repr (((a + ℓ * u₁ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) :=
    fun u₁ => lintegral_Ico_comp_affine (a := b) (ℓ := ℓ) hℓ
      (fun y => g (Complex.orthonormalBasisOneI.repr (((a + ℓ * u₁ : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
  simp_rw [hin]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hℓ0)]
  congr 1
  exact lintegral_Ico_comp_affine (a := a) (ℓ := ℓ) hℓ (fun x => ∫⁻ y in Icc b (b + ℓ),
    g (Complex.orthonormalBasisOneI.repr ((x : ℂ) + (y : ℂ) * Complex.I)))

/-- **The uniform average over a square is the mean over its affine parametrization**:
`⨍_{[a, a + ℓ] × [b, b + ℓ]} g = ∫ g((a + ℓ u₁) + i (b + ℓ u₂)) du`, `u` uniform on `[0, 1)²`. -/
theorem setLAverage_planeSquare_eq_lintegral {a b ℓ : ℝ} (hℓ : 0 < ℓ) {g : ReflectedGMS.Plane → ℝ≥0∞}
    (hg : Measurable g) :
    ⨍⁻ z in planeSquare a b ℓ, g z ∂volume =
      ∫⁻ u, g (Complex.orthonormalBasisOneI.repr
        (((a + ℓ * u.1 : ℝ) : ℂ) + ((b + ℓ * u.2 : ℝ) : ℂ) * Complex.I)) ∂ZeroConeRoot.unifSquareLaw := by
  rw [setLAverage_planeSquare_eq_iterated hℓ hg, lintegral_unifSquareLaw_affine hℓ hg]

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


/-! ## The rerooted curve at the uniform root of a capped square -/

/-- The coordinates `((z₀ − a) / ℓ, (z₁ − b) / ℓ)` of a point `z` of the plane in the root square `Ŝ_m` of the dyadic
system `q` for the measure `ν`, with lower left corner `(a, b)` and side `ℓ`. -/
def sqCoord (ν : Measure ℂ) (q : ZeroConeRoot.DyCoord) (m : ℝ≥0∞) (z : ReflectedGMS.Plane) : ℝ × ℝ :=
  ((z 0 - rootSqRe ν q m) / rootSqSide ν q m, (z 1 - rootSqIm ν q m) / rootSqSide ν q m)

theorem measurable_sqCoord (m : ℝ≥0∞) :
    Measurable fun p : (Measure ℂ × ZeroConeRoot.DyCoord) × ReflectedGMS.Plane => sqCoord p.1.1 p.1.2 m p.2 := by
  have hc0 : Continuous fun z : ReflectedGMS.Plane => z 0 := by fun_prop
  have hc1 : Continuous fun z : ReflectedGMS.Plane => z 1 := by fun_prop
  have hz0 : Measurable fun p : (Measure ℂ × ZeroConeRoot.DyCoord) × ReflectedGMS.Plane => p.2 0 :=
    hc0.measurable.comp measurable_snd
  have hz1 : Measurable fun p : (Measure ℂ × ZeroConeRoot.DyCoord) × ReflectedGMS.Plane => p.2 1 :=
    hc1.measurable.comp measurable_snd
  have ha : Measurable fun p : (Measure ℂ × ZeroConeRoot.DyCoord) × ReflectedGMS.Plane => rootSqRe p.1.1 p.1.2 m :=
    (measurable_rootSqRe m).comp measurable_fst
  have hb : Measurable fun p : (Measure ℂ × ZeroConeRoot.DyCoord) × ReflectedGMS.Plane => rootSqIm p.1.1 p.1.2 m :=
    (measurable_rootSqIm m).comp measurable_fst
  have hℓ : Measurable fun p : (Measure ℂ × ZeroConeRoot.DyCoord) × ReflectedGMS.Plane =>
      rootSqSide p.1.1 p.1.2 m :=
    (measurable_rootSqSide m).comp measurable_fst
  exact ((hz0.sub ha).div hℓ).prodMk ((hz1.sub hb).div hℓ)

/-- **The rerooted shifted curve** `C⁻¹ (q(· + θ) − Z)` at `y = ((h, e), θ)` and `x = (q, u, v)`, for the quantum-time
curve `q = qc (h, e)`, the uniform root `Z` of the capped square `Ŝ_m` and the scale `Cn (h, x)`. -/
def squareCurve (γ : ℝ) (m : ℝ≥0∞) (Cn : Field × ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ → ℝ)
    (qc : Field × C(ℝ, ℂ) → C(ℝ, ℂ)) (y : (Field × C(ℝ, ℂ)) × ℝ) (x : ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ) :
    C(ℝ, ℂ) :=
  curveSimilarityPullback (Cn (y.1.1, x)) (rootPoint γ m (y.1.1, x.1, x.2.1)) (curveTimeTranslate y.2 (qc y.1))

theorem measurable_squareCurve (γ : ℝ) (m : ℝ≥0∞) {Cn : Field × ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ → ℝ}
    (hCn : Measurable Cn) {qc : Field × C(ℝ, ℂ) → C(ℝ, ℂ)} (hqc : Measurable qc) :
    Measurable fun p : ((Field × C(ℝ, ℂ)) × ℝ) × (ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ) =>
      squareCurve γ m Cn qc p.1 p.2 := by
  have hC : Measurable fun p : ((Field × C(ℝ, ℂ)) × ℝ) × (ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ) =>
      Cn (p.1.1.1, p.2) := by
    have h := hCn.comp (measurable_fst.fst.fst.prodMk measurable_snd :
      Measurable fun p : ((Field × C(ℝ, ℂ)) × ℝ) × (ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ) => (p.1.1.1, p.2))
    simp only [Function.comp_def] at h
    exact h
  have hZ : Measurable fun p : ((Field × C(ℝ, ℂ)) × ℝ) × (ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ) =>
      rootPoint γ m (p.1.1.1, p.2.1, p.2.2.1) := by
    have h := (measurable_rootPoint γ m).comp
      (measurable_fst.fst.fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst) :
        Measurable fun p : ((Field × C(ℝ, ℂ)) × ℝ) × (ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ) =>
          (p.1.1.1, p.2.1, p.2.2.1))
    simp only [Function.comp_def] at h
    exact h
  have hq : Measurable fun p : ((Field × C(ℝ, ℂ)) × ℝ) × (ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ) =>
      curveTimeTranslate p.1.2 (qc p.1.1) := by
    have h := measurable_curveTimeTranslate.comp ((hqc.comp measurable_fst.fst).prodMk measurable_fst.snd :
      Measurable fun p : ((Field × C(ℝ, ℂ)) × ℝ) × (ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ) => (qc p.1.1, p.1.2))
    simp only [Function.comp_def] at h
    exact h
  have h := measurable_curveSimilarityPullback_joint.comp ((hC.prodMk hZ).prodMk hq)
  simp only [Function.comp_def] at h
  exact h

/-- **Rerooting in the phase for the configuration**: if the quantum-time curve of the field and the curve rerooted at
`Z` with the scale `C` is `C⁻¹ (q(· + τ) − Z)` with `τ` the first visit time of `Z`, for every scale and root, then
the mean over the uniform phase `θ` of `F` at the configuration of `C⁻¹ (q(· + θ) − Z)` is the mean of `F` at the
configuration of the new quantum-time curve shifted by `θ`: the two shifts differ by an integer after the uniform
shift `θ ↦ (θ − τ) mod 1` (`curveConfig_toIcoMod`, `lintegral_zeroConePhase_toIcoMod`). -/
theorem lintegral_squareCurve_phase (γ : ℝ) (m : ℝ≥0∞) (H₀ : GMSSpace) (hK : Measurable (polygonalConfig H₀))
    {F : GMSSpace → ℝ≥0∞} (hF : Measurable F) {Cn : Field × ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ → ℝ}
    (hCn : Measurable Cn) (hpos : ∀ x, 0 < Cn x) {qc : Field × C(ℝ, ℂ) → C(ℝ, ℂ)} (hqc : Measurable qc)
    {ν : Measure (ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ)} [SFinite ν] (h : Field) (e : C(ℝ, ℂ))
    (he : ∀ C : ℝ, 0 < C → ∀ z : ℂ, qc (lqgSimilarityField γ C z h, affineReroot z C 0 e) =
      curveSimilarityPullback C z (curveTimeTranslate (firstHit (qc (h, e)) z) (qc (h, e)))) :
    ∫⁻ θ, ∫⁻ x, F (curveConfig H₀ (squareCurve γ m Cn qc ((h, e), θ) x)) ∂ν ∂zeroConePhase =
      ∫⁻ x, ∫⁻ θ, F (curveConfig H₀ (curveTimeTranslate θ
        (qc (rerootField γ m Cn (h, x), rerootCurve γ m Cn ((h, x), e))))) ∂zeroConePhase ∂ν := by
  have hΛ : Measurable fun p : ((Field × C(ℝ, ℂ)) × ℝ) × (ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ) =>
      F (curveConfig H₀ (squareCurve γ m Cn qc p.1 p.2)) := by
    have h' := (hF.comp (measurable_curveConfig hK)).comp (measurable_squareCurve γ m hCn hqc)
    simp only [Function.comp_def] at h'
    exact h'
  have hsw : AEMeasurable (Function.uncurry fun (θ : ℝ) (x : ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ) =>
      F (curveConfig H₀ (squareCurve γ m Cn qc ((h, e), θ) x))) (zeroConePhase.prod ν) := by
    have h' := hΛ.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd :
      Measurable fun p : ℝ × (ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ) => (((h, e), p.1), p.2))
    simp only [Function.comp_def] at h'
    exact h'.aemeasurable
  rw [lintegral_lintegral_swap hsw]
  refine lintegral_congr fun x => ?_
  set Z : ℂ := rootPoint γ m (h, x.1, x.2.1)
  set τ : ℝ := firstHit (qc (h, e)) Z
  have hτ : qc (rerootField γ m Cn (h, x), rerootCurve γ m Cn ((h, x), e)) =
      curveSimilarityPullback (Cn (h, x)) Z (curveTimeTranslate τ (qc (h, e))) :=
    he (Cn (h, x)) (hpos _) Z
  have hg : Measurable fun θ : ℝ => F (curveConfig H₀ (curveTimeTranslate θ
      (qc (rerootField γ m Cn (h, x), rerootCurve γ m Cn ((h, x), e))))) := by
    have h' := (hF.comp (measurable_curveConfig hK)).comp (measurable_curveTimeTranslate.comp
      (measurable_const.prodMk measurable_id : Measurable fun θ : ℝ =>
        (qc (rerootField γ m Cn (h, x), rerootCurve γ m Cn ((h, x), e)), θ)))
    simp only [Function.comp_def] at h'
    exact h'
  calc ∫⁻ θ, F (curveConfig H₀ (squareCurve γ m Cn qc ((h, e), θ) x)) ∂zeroConePhase
      = ∫⁻ θ, F (curveConfig H₀ (curveTimeTranslate (toIcoMod (zero_lt_one' ℝ) 0 (θ + -τ))
          (qc (rerootField γ m Cn (h, x), rerootCurve γ m Cn ((h, x), e))))) ∂zeroConePhase := by
        refine lintegral_congr fun θ => ?_
        rw [hτ, curveConfig_toIcoMod]
        rfl
    _ = _ := lintegral_zeroConePhase_toIcoMod hg (-τ)

/-- **The average over the root square through its affine parametrization**: for the field `h`, the curve `e`, the
phase `θ`, the dyadic system `q` and `v`, the average over the root square `Ŝ_m` of `F` at the configuration of the
shifted quantum-time curve rerooted at `z` with the scale `Cn (h, q, u(z), v)` is the mean over a uniform `u` in
`[0, 1)²` of `F` at the configuration of `squareCurve`. -/
theorem setLAverage_rootSq_eq (γ : ℝ) (m : ℝ≥0∞) (H₀ : GMSSpace) (hK : Measurable (polygonalConfig H₀))
    {F : GMSSpace → ℝ≥0∞} (hF : Measurable F) {Cn : Field × ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ → ℝ}
    (hCn : Measurable Cn) (qc : Field × C(ℝ, ℂ) → C(ℝ, ℂ)) (h : Field) (e : C(ℝ, ℂ)) (θ : ℝ)
    (q : ZeroConeRoot.DyCoord) (v : ℝ) :
    ⨍⁻ z in planeSquare (rootSqRe (ZeroConeRoot.fieldArea γ h) q m) (rootSqIm (ZeroConeRoot.fieldArea γ h) q m)
        (rootSqSide (ZeroConeRoot.fieldArea γ h) q m),
        F (curveConfig H₀ (curveSimilarityPullback (Cn (h, (q, (sqCoord (ZeroConeRoot.fieldArea γ h) q m z, v))))
          (Complex.orthonormalBasisOneI.repr.symm z) (curveTimeTranslate θ (qc (h, e))))) ∂volume =
      ∫⁻ u, F (curveConfig H₀ (squareCurve γ m Cn qc ((h, e), θ) (q, (u, v)))) ∂ZeroConeRoot.unifSquareLaw := by
  set ν := ZeroConeRoot.fieldArea γ h
  have hℓ : 0 < rootSqSide ν q m := rootSqSide_pos _ _ _
  have hu : Measurable fun z : ReflectedGMS.Plane => sqCoord ν q m z := by
    have h' := (measurable_sqCoord m).comp (measurable_const.prodMk measurable_id :
      Measurable fun z : ReflectedGMS.Plane => ((ν, q), z))
    simp only [Function.comp_def] at h'
    exact h'
  have hC : Measurable fun z : ReflectedGMS.Plane => Cn (h, (q, (sqCoord ν q m z, v))) := by
    have h' := hCn.comp (measurable_const.prodMk (measurable_const.prodMk (hu.prodMk measurable_const)) :
      Measurable fun z : ReflectedGMS.Plane => (h, (q, (sqCoord ν q m z, v))))
    simp only [Function.comp_def] at h'
    exact h'
  have hg : Measurable fun z : ReflectedGMS.Plane =>
      F (curveConfig H₀ (curveSimilarityPullback (Cn (h, (q, (sqCoord ν q m z, v))))
        (Complex.orthonormalBasisOneI.repr.symm z) (curveTimeTranslate θ (qc (h, e))))) := by
    have h' := (hF.comp (measurable_curveConfig hK)).comp (measurable_curveSimilarityPullback_joint.comp
      ((hC.prodMk Complex.orthonormalBasisOneI.repr.symm.continuous.measurable).prodMk measurable_const :
        Measurable fun z : ReflectedGMS.Plane => ((Cn (h, (q, (sqCoord ν q m z, v))),
          Complex.orthonormalBasisOneI.repr.symm z), curveTimeTranslate θ (qc (h, e)))))
    simp only [Function.comp_def] at h'
    exact h'
  rw [setLAverage_planeSquare_eq_lintegral hℓ hg]
  refine lintegral_congr fun u => ?_
  have hsq : sqCoord ν q m (Complex.orthonormalBasisOneI.repr
      (((rootSqRe ν q m + rootSqSide ν q m * u.1 : ℝ) : ℂ) +
        ((rootSqIm ν q m + rootSqSide ν q m * u.2 : ℝ) : ℂ) * Complex.I)) = u := by
    refine Prod.ext ?_ ?_
    · show (Complex.orthonormalBasisOneI.repr
          (((rootSqRe ν q m + rootSqSide ν q m * u.1 : ℝ) : ℂ) +
            ((rootSqIm ν q m + rootSqSide ν q m * u.2 : ℝ) : ℂ) * Complex.I) 0 - rootSqRe ν q m) /
          rootSqSide ν q m = u.1
      rw [repr_ofReal_add_mul_I_zero, add_sub_cancel_left, mul_div_cancel_left₀ _ hℓ.ne']
    · show (Complex.orthonormalBasisOneI.repr
          (((rootSqRe ν q m + rootSqSide ν q m * u.1 : ℝ) : ℂ) +
            ((rootSqIm ν q m + rootSqSide ν q m * u.2 : ℝ) : ℂ) * Complex.I) 1 - rootSqIm ν q m) /
          rootSqSide ν q m = u.2
      rw [repr_ofReal_add_mul_I_one, add_sub_cancel_left, mul_div_cancel_left₀ _ hℓ.ne']
  rw [hsq, LinearIsometryEquiv.symm_apply_apply]
  rfl

/-! ## The squares and the scales on the extended space -/

/-- The real part of the lower left corner of the capped square `Ŝ_{n+1}` at the point `w = ((ω, θ), (q, v))` of the
extended space, for the area measure of the field `H' ω`. -/
def extSqRe {Ω : Type} (γ : ℝ) (H' : Ω → Field) (n : ℕ) (w : (Ω × ℝ) × (ZeroConeRoot.DyCoord × ℝ)) : ℝ :=
  rootSqRe (ZeroConeRoot.fieldArea γ (H' w.1.1)) w.2.1 ((n : ℝ≥0∞) + 1)

/-- The imaginary part of the lower left corner of the capped square `Ŝ_{n+1}` on the extended space. -/
def extSqIm {Ω : Type} (γ : ℝ) (H' : Ω → Field) (n : ℕ) (w : (Ω × ℝ) × (ZeroConeRoot.DyCoord × ℝ)) : ℝ :=
  rootSqIm (ZeroConeRoot.fieldArea γ (H' w.1.1)) w.2.1 ((n : ℝ≥0∞) + 1)

/-- The side of the capped square `Ŝ_{n+1}` on the extended space. -/
def extSqSide {Ω : Type} (γ : ℝ) (H' : Ω → Field) (n : ℕ) (w : (Ω × ℝ) × (ZeroConeRoot.DyCoord × ℝ)) : ℝ :=
  rootSqSide (ZeroConeRoot.fieldArea γ (H' w.1.1)) w.2.1 ((n : ℝ≥0∞) + 1)

/-- The logarithmic scale `−log Cn n (h, q, u(z), v)` of the rerooting at the point `z` of the capped square `Ŝ_{n+1}`,
with `u(z)` the coordinates of `z` in the square. -/
def extScale {Ω : Type} (γ : ℝ) (H' : Ω → Field) (Cn : ℕ → Field × ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ → ℝ) (n : ℕ)
    (y : ((Ω × ℝ) × (ZeroConeRoot.DyCoord × ℝ)) × ReflectedGMS.Plane) : ℝ :=
  -Real.log (Cn n (H' y.1.1.1, (y.1.2.1,
    (sqCoord (ZeroConeRoot.fieldArea γ (H' y.1.1.1)) y.1.2.1 ((n : ℝ≥0∞) + 1) y.2, y.1.2.2))))

theorem measurable_extSq {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) {H' : Ω → Field} (hH' : Measurable H') (n : ℕ) :
    Measurable (extSqRe γ H' n) ∧ Measurable (extSqIm γ H' n) ∧ Measurable (extSqSide γ H' n) := by
  have hNq : Measurable fun w : (Ω × ℝ) × (ZeroConeRoot.DyCoord × ℝ) =>
      (ZeroConeRoot.fieldArea γ (H' w.1.1), w.2.1) :=
    ((ZeroConeRoot.measurable_fieldArea γ).comp (hH'.comp measurable_fst.fst)).prodMk measurable_snd.fst
  have h1 := (measurable_rootSqRe ((n : ℝ≥0∞) + 1)).comp hNq
  have h2 := (measurable_rootSqIm ((n : ℝ≥0∞) + 1)).comp hNq
  have h3 := (measurable_rootSqSide ((n : ℝ≥0∞) + 1)).comp hNq
  simp only [Function.comp_def] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

theorem measurable_extScale {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) {H' : Ω → Field} (hH' : Measurable H')
    {Cn : ℕ → Field × ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ → ℝ} (hCn : ∀ n, Measurable (Cn n)) (n : ℕ) :
    Measurable (extScale γ H' Cn n) := by
  have hN : Measurable fun y : ((Ω × ℝ) × (ZeroConeRoot.DyCoord × ℝ)) × ReflectedGMS.Plane =>
      ((ZeroConeRoot.fieldArea γ (H' y.1.1.1), y.1.2.1), y.2) :=
    (((ZeroConeRoot.measurable_fieldArea γ).comp (hH'.comp measurable_fst.fst.fst)).prodMk
      measurable_fst.snd.fst).prodMk measurable_snd
  have hu : Measurable fun y : ((Ω × ℝ) × (ZeroConeRoot.DyCoord × ℝ)) × ReflectedGMS.Plane =>
      sqCoord (ZeroConeRoot.fieldArea γ (H' y.1.1.1)) y.1.2.1 ((n : ℝ≥0∞) + 1) y.2 :=
    (measurable_sqCoord ((n : ℝ≥0∞) + 1)).comp hN
  have hx : Measurable fun y : ((Ω × ℝ) × (ZeroConeRoot.DyCoord × ℝ)) × ReflectedGMS.Plane =>
      (H' y.1.1.1, (y.1.2.1,
        (sqCoord (ZeroConeRoot.fieldArea γ (H' y.1.1.1)) y.1.2.1 ((n : ℝ≥0∞) + 1) y.2, y.1.2.2))) :=
    (hH'.comp measurable_fst.fst.fst).prodMk (measurable_fst.snd.fst.prodMk (hu.prodMk measurable_fst.snd.snd))
  exact (Real.measurable_log.comp ((hCn n).comp hx)).neg

section ZeroCone

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {X X₀ hIG₀ : Ω → Field} {B B' B₀ B₀' : ℝ≥0 → Ω → ℝ} {U : Ω → ℝ}
  {ηL η η₀ : Ω → C(ℝ, ℂ)} {bm : Ω → Path2}

/-- **The polygonal configuration of the shifted data is that of the shifted curve**, and it is valid, almost
surely. -/
theorem ae_polygonalConfig_eq_curveConfig_and_valid
    (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm) (hγ : γ ∈ Ioo (0 : ℝ) 2)
    {G : Ω → Path2} (hG : IsZeroConeBoundaryPair D hγ G) (H₀ : GMSSpace) :
    ∀ᵐ p ∂P.prod zeroConePhase,
      polygonalConfig H₀ (phaseShiftedData η₀ G 1 p) = curveConfig H₀ (curveTimeTranslate p.2 (η₀ p.1)) ∧
      UnitMeshValid (curveDatum (curveTimeTranslate p.2 (η₀ p.1))) := by
  filter_upwards [ae_phaseShiftedData_eq_curveDatum correlatedBMNoCommonLocalMin_holds
    PeanosphereTriplePoints.correlatedBMPeanosphereTriplePointsNoContinuum_holds D hγ hG,
    ae_unitMeshValid_phaseShifted D hγ hG] with p h1 h2
  rw [phaseShiftedCurve_one] at h1
  rw [h1] at h2
  exact ⟨by rw [h1]; rfl, h2⟩

/-- **The law of the configuration of the rerooted shifted curve**: with Lemma A.4 at the uniform roots of the capped
squares `Ŝ_m` (`hCnlaw`), the scale and translation invariance of the law of whole-plane space-filling SLE (`hS`), the
independence of the field and the curve (`hpair`) and the covariance of the quantum-time curve with the first visit
time (`hqcov`), the configuration of `squareCurve` under `P ⊗ Unif[0, 1]` and the independent dyadic system and
uniform points has the law of the configuration of the shifted quantum-time curve under `P ⊗ Unif[0, 1]`. -/
theorem lintegral_squareCurve_eq (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm)
    (hγ : γ ∈ Ioo (0 : ℝ) 2) (hS : SpaceFillingSLESimilarityLaw D hγ) (H₀ : GMSSpace)
    (hK : Measurable (polygonalConfig H₀)) {F : GMSSpace → ℝ≥0∞} (hF : Measurable F) {m : ℝ≥0∞}
    {H' : Ω → Field} (hH'm : Measurable H')
    (hpair : P.map (fun ω => (H' ω, ηL ω)) = (P.map (zeroConeFieldOf γ X₀ B₀ B₀')).prod (P.map ηL))
    {qc : Field × C(ℝ, ℂ) → C(ℝ, ℂ)} (hqcm : Measurable qc)
    (hqcov : ∀ᵐ h ∂P.map (zeroConeFieldOf γ X₀ B₀ B₀'), ∀ᵐ e ∂P.map ηL, ∀ C : ℝ, 0 < C → ∀ z : ℂ,
      qc (lqgSimilarityField γ C z h, affineReroot z C 0 e) =
        curveSimilarityPullback C z (curveTimeTranslate (firstHit (qc (h, e)) z) (qc (h, e))))
    {Cn : Field × ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ → ℝ} (hCnm : Measurable Cn) (hCnpos : ∀ x, 0 < Cn x)
    (hCnlaw : ((P.map (zeroConeFieldOf γ X₀ B₀ B₀')).prod (ZeroConeRoot.uniformDyadicLaw.prod
        (ZeroConeRoot.unifSquareLaw.prod (unifIco 1)))).map (rerootField γ m Cn) =
      P.map (zeroConeFieldOf γ X₀ B₀ B₀')) :
    ∫⁻ p, ∫⁻ x, F (curveConfig H₀ (squareCurve γ m Cn qc ((H' p.1, ηL p.1), p.2) x))
        ∂(ZeroConeRoot.uniformDyadicLaw.prod (ZeroConeRoot.unifSquareLaw.prod (unifIco 1))) ∂(P.prod zeroConePhase) =
      ∫⁻ p, F (curveConfig H₀ (curveTimeTranslate p.2 (qc (H' p.1, ηL p.1)))) ∂(P.prod zeroConePhase) := by
  have hP : IsProbabilityMeasure P := D.isProbabilityMeasure
  have hηm : Measurable ηL := D.measurable_curves.1
  have hpm : Measurable fun ω => (H' ω, ηL ω) := hH'm.prodMk hηm
  have hfT : Measurable (rerootField γ m Cn) := measurable_rerootField γ m hCnm hCnpos
  have hgT : Measurable (rerootCurve γ m Cn) := measurable_rerootCurve γ m hCnm
  have hsec : ∀ x, (P.map ηL).map (fun y => rerootCurve γ m Cn (x, y)) = P.map ηL := by
    intro x
    have hg : Measurable fun y => rerootCurve γ m Cn (x, y) := by
      have h : Measurable (rerootCurve γ m Cn ∘ Prod.mk x) := hgT.comp measurable_prodMk_left
      simp only [Function.comp_def] at h
      exact h
    have hS' : P.map (fun ω => rerootCurve γ m Cn (x, ηL ω)) = P.map ηL :=
      (hS (Cn x) (hCnpos x) (rootPoint γ m (x.1, x.2.1, x.2.2.1))).map_eq
    rw [Measure.map_map hg hηm]
    simp only [Function.comp_def]
    exact hS'
  have hΛ : Measurable fun p : ((Field × C(ℝ, ℂ)) × ℝ) × (ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ) =>
      F (curveConfig H₀ (squareCurve γ m Cn qc p.1 p.2)) := by
    have h := (hF.comp (measurable_curveConfig hK)).comp (measurable_squareCurve γ m hCnm hqcm)
    simp only [Function.comp_def] at h
    exact h
  have hΨm : Measurable fun y : (Field × C(ℝ, ℂ)) × ℝ =>
      ∫⁻ x, F (curveConfig H₀ (squareCurve γ m Cn qc y x))
        ∂(ZeroConeRoot.uniformDyadicLaw.prod (ZeroConeRoot.unifSquareLaw.prod (unifIco 1))) :=
    hΛ.lintegral_prod_right'
  have hm4 : Measurable fun p : Ω × ℝ =>
      ∫⁻ x, F (curveConfig H₀ (squareCurve γ m Cn qc ((H' p.1, ηL p.1), p.2) x))
        ∂(ZeroConeRoot.uniformDyadicLaw.prod (ZeroConeRoot.unifSquareLaw.prod (unifIco 1))) := by
    have h := hΨm.comp ((hpm.comp measurable_fst).prodMk measurable_snd :
      Measurable fun p : Ω × ℝ => ((H' p.1, ηL p.1), p.2))
    simp only [Function.comp_def] at h
    exact h
  have hΘm : Measurable fun he : Field × C(ℝ, ℂ) =>
      ∫⁻ θ, ∫⁻ x, F (curveConfig H₀ (squareCurve γ m Cn qc (he, θ) x))
        ∂(ZeroConeRoot.uniformDyadicLaw.prod (ZeroConeRoot.unifSquareLaw.prod (unifIco 1))) ∂zeroConePhase :=
    hΨm.lintegral_prod_right'
  have hΞm : Measurable fun he : Field × C(ℝ, ℂ) =>
      ∫⁻ θ, F (curveConfig H₀ (curveTimeTranslate θ (qc he))) ∂zeroConePhase := by
    have h := (hF.comp (measurable_curveConfig hK)).comp (measurable_curveTimeTranslate.comp
      ((hqcm.comp measurable_fst).prodMk measurable_snd :
        Measurable fun p : (Field × C(ℝ, ℂ)) × ℝ => (qc p.1, p.2)))
    simp only [Function.comp_def] at h
    exact h.lintegral_prod_right'
  have hfT1 : Measurable fun y : (Field × ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ) × C(ℝ, ℂ) =>
      rerootField γ m Cn y.1 := by
    have h : Measurable (rerootField γ m Cn ∘
        (Prod.fst : (Field × ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ) × C(ℝ, ℂ) → _)) :=
      hfT.comp measurable_fst
    simp only [Function.comp_def] at h
    exact h
  have hTm : Measurable fun y : (Field × ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ) × C(ℝ, ℂ) =>
      (rerootField γ m Cn y.1, rerootCurve γ m Cn y) := hfT1.prodMk hgT
  have hm7 : Measurable fun p : Field × C(ℝ, ℂ) =>
      ∫⁻ x, ∫⁻ θ, F (curveConfig H₀ (curveTimeTranslate θ
        (qc (rerootField γ m Cn (p.1, x), rerootCurve γ m Cn ((p.1, x), p.2))))) ∂zeroConePhase
        ∂(ZeroConeRoot.uniformDyadicLaw.prod (ZeroConeRoot.unifSquareLaw.prod (unifIco 1))) := by
    have h := (hΞm.comp hTm).comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd :
      Measurable fun p : (Field × C(ℝ, ℂ)) × (ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ) => ((p.1.1, p.2), p.1.2))
    simp only [Function.comp_def] at h
    exact h.lintegral_prod_right'
  have hm10 : Measurable fun p : Ω × ℝ =>
      F (curveConfig H₀ (curveTimeTranslate p.2 (qc (H' p.1, ηL p.1)))) := by
    have h := (hF.comp (measurable_curveConfig hK)).comp (measurable_curveTimeTranslate.comp
      ((hqcm.comp (hpm.comp measurable_fst)).prodMk measurable_snd :
        Measurable fun p : Ω × ℝ => (qc (H' p.1, ηL p.1), p.2)))
    simp only [Function.comp_def] at h
    exact h
  calc _ = ∫⁻ ω, ∫⁻ θ, ∫⁻ x, F (curveConfig H₀ (squareCurve γ m Cn qc ((H' ω, ηL ω), θ) x))
          ∂(ZeroConeRoot.uniformDyadicLaw.prod (ZeroConeRoot.unifSquareLaw.prod (unifIco 1))) ∂zeroConePhase ∂P :=
        lintegral_prod _ hm4.aemeasurable
    _ = ∫⁻ he, ∫⁻ θ, ∫⁻ x, F (curveConfig H₀ (squareCurve γ m Cn qc (he, θ) x))
          ∂(ZeroConeRoot.uniformDyadicLaw.prod (ZeroConeRoot.unifSquareLaw.prod (unifIco 1))) ∂zeroConePhase
          ∂((P.map (zeroConeFieldOf γ X₀ B₀ B₀')).prod (P.map ηL)) := by
        rw [← hpair, lintegral_map hΘm hpm]
    _ = ∫⁻ h, ∫⁻ e, ∫⁻ θ, ∫⁻ x, F (curveConfig H₀ (squareCurve γ m Cn qc ((h, e), θ) x))
          ∂(ZeroConeRoot.uniformDyadicLaw.prod (ZeroConeRoot.unifSquareLaw.prod (unifIco 1))) ∂zeroConePhase
          ∂(P.map ηL) ∂(P.map (zeroConeFieldOf γ X₀ B₀ B₀')) :=
        lintegral_prod _ hΘm.aemeasurable
    _ = ∫⁻ h, ∫⁻ e, ∫⁻ x, ∫⁻ θ, F (curveConfig H₀ (curveTimeTranslate θ
          (qc (rerootField γ m Cn (h, x), rerootCurve γ m Cn ((h, x), e))))) ∂zeroConePhase
          ∂(ZeroConeRoot.uniformDyadicLaw.prod (ZeroConeRoot.unifSquareLaw.prod (unifIco 1)))
          ∂(P.map ηL) ∂(P.map (zeroConeFieldOf γ X₀ B₀ B₀')) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hqcov] with h hh
        refine lintegral_congr_ae ?_
        filter_upwards [hh] with e he
        exact lintegral_squareCurve_phase γ m H₀ hK hF hCnm hCnpos hqcm h e he
    _ = ∫⁻ p, ∫⁻ x, ∫⁻ θ, F (curveConfig H₀ (curveTimeTranslate θ
          (qc (rerootField γ m Cn (p.1, x), rerootCurve γ m Cn ((p.1, x), p.2))))) ∂zeroConePhase
          ∂(ZeroConeRoot.uniformDyadicLaw.prod (ZeroConeRoot.unifSquareLaw.prod (unifIco 1)))
          ∂((P.map (zeroConeFieldOf γ X₀ B₀ B₀')).prod (P.map ηL)) :=
        (lintegral_prod _ hm7.aemeasurable).symm
    _ = ∫⁻ he, ∫⁻ θ, F (curveConfig H₀ (curveTimeTranslate θ (qc he))) ∂zeroConePhase
          ∂((P.map (zeroConeFieldOf γ X₀ B₀ B₀')).prod (P.map ηL)) :=
        lintegral_reroot_law hfT hgT hCnlaw hsec hΞm
    _ = ∫⁻ ω, ∫⁻ θ, F (curveConfig H₀ (curveTimeTranslate θ (qc (H' ω, ηL ω)))) ∂zeroConePhase ∂P := by
        rw [← hpair, lintegral_map hΞm hpm]
    _ = _ := (lintegral_prod _ hm10.aemeasurable).symm

/-- **The capped squares eventually contain every ball around the origin**, almost surely on the extended space:
the area measure of the zero-cone field is locally finite, and the dyadic system is compatible, exhausting and
off-grid at the origin, with capped squares at all masses (Lemma A.4). -/
theorem ae_eventually_ball_subset_extSq (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm)
    (hγ : γ ∈ Ioo (0 : ℝ) 2) (hA4 : ZeroConeUniformRootLemmaA4 γ hγ) {H' : Ω → Field} (hH'm : Measurable H')
    (hμH' : P.map H' = P.map (zeroConeFieldOf γ X₀ B₀ B₀')) :
    ∀ᵐ w ∂((P.prod zeroConePhase).prod (ZeroConeRoot.uniformDyadicLaw.prod (unifIco 1))), ∀ r : ℝ,
      ∀ᶠ n : ℕ in atTop, Metric.ball (0 : ReflectedGMS.Plane) r ⊆
        planeSquare (extSqRe γ H' n w) (extSqIm γ H' n w) (extSqSide γ H' n w) := by
  have hP : IsProbabilityMeasure P := D.isProbabilityMeasure
  have hMv := ZeroConeRoot.ae_isVagueLimitC_fieldArea hγ D.gff₀ D.bm_B₀ D.bm_B₀' D.indep_cone₀.1
    D.indep_cone₀.2
  obtain ⟨hA2, -⟩ := hA4 P X₀ B₀ B₀' hP D.gff₀ D.bm_B₀ D.bm_B₀' D.indep_cone₀.1 D.indep_cone₀.2
    (ZeroConeRoot.fieldArea γ) (ZeroConeRoot.measurable_fieldArea γ) hMv
  have hgood := ZeroConeRoot.ae_goodPair (M := ZeroConeRoot.fieldArea γ) (hMv.mono fun _ hh => hh.1) hA2
  set μh : Measure Field := P.map (zeroConeFieldOf γ X₀ B₀ B₀')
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

/-- **Exact rerooting of the zero-cone polygonal configuration at uniform points of capped squares**: the clauses
of `ExactSquareRerooting` for the law of `Φ_G p = polygonalConfig H₀ (phaseShiftedData η₀ G 1 p)` under
`P ⊗ Unif[0, 1]`. The squares are the capped squares `Ŝ_{n+1}` of an independent uniform dyadic system (largest
squares of the chain at the origin of zero-cone quantum mass at most `n + 1`), the roots are uniform in them, the
scales are those of Lemma A.4 of Gwynne–Miller–Sheffield (arXiv:1705.11161v5, p. 38), and the configuration of the
rerooted curve is the similarity image of the configuration (`isSimilar_polygonalConfig_curveCode`). -/
theorem exactSquareRerooting_polygonal (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm)
    (hγ : γ ∈ Ioo (0 : ℝ) 2) (H₀ : GMSSpace) (hA4 : ZeroConeUniformRootLemmaA4 γ hγ)
    (hS : SpaceFillingSLESimilarityLaw D hγ)
    (hK : Measurable (polygonalConfig H₀))
    {G : Ω → Path2} (hG : IsZeroConeBoundaryPair D hγ G) :
    ExactSquareRerooting ((P.prod zeroConePhase).map fun p =>
      polygonalConfig H₀ (phaseShiftedData η₀ G 1 p)) := by
  have hP : IsProbabilityMeasure P := D.isProbabilityMeasure
  obtain ⟨H', hH'm, hH'ind, hH'eq⟩ := exists_zeroConeField_version_indepFun_igCurve D hγ
  obtain ⟨qc, hqcm, hqca, hqcov⟩ := exists_quantumCurve_firstHit D hγ
  have hηm : Measurable ηL := D.measurable_curves.1
  have hμH' : P.map H' = P.map (zeroConeFieldOf γ X₀ B₀ B₀') := Measure.map_congr hH'eq
  have hpair : P.map (fun ω => (H' ω, ηL ω)) = (P.map (zeroConeFieldOf γ X₀ B₀ B₀')).prod (P.map ηL) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hH'm.aemeasurable hηm.aemeasurable).1 hH'ind, hμH']
  have hm0 : ∀ n : ℕ, ((n : ℝ≥0∞) + 1) ≠ 0 := fun n => (zero_lt_one.trans_le le_add_self).ne'
  have hmtop : ∀ n : ℕ, ((n : ℝ≥0∞) + 1) ≠ ∞ := fun n =>
    ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩
  choose Cn hCnm hCnpos hCnlaw using fun n : ℕ => exists_rerootScales D hγ hA4 (hm0 n) (hmtop n)
  -- almost surely `Φ` is the configuration of the shifted quantum-time curve, which is valid
  have hqa' : ∀ᵐ ω ∂P, qc (H' ω, ηL ω) = η₀ ω := by
    filter_upwards [hqca, hH'eq] with ω h1 h2
    rw [h2, h1]
  have hR1 : ∀ᵐ p ∂P.prod zeroConePhase,
      polygonalConfig H₀ (phaseShiftedData η₀ G 1 p) =
        curveConfig H₀ (curveTimeTranslate p.2 (qc (H' p.1, ηL p.1))) ∧
      UnitMeshValid (curveDatum (curveTimeTranslate p.2 (qc (H' p.1, ηL p.1)))) := by
    filter_upwards [ae_polygonalConfig_eq_curveConfig_and_valid D hγ hG H₀,
      Measure.quasiMeasurePreserving_fst.ae hqa'] with p h1 h2
    rw [h2]
    exact h1
  have hQm : Measurable fun p : Ω × ℝ => curveTimeTranslate p.2 (qc (H' p.1, ηL p.1)) := by
    have h := measurable_curveTimeTranslate.comp
      ((hqcm.comp ((hH'm.prodMk hηm).comp measurable_fst)).prodMk measurable_snd :
        Measurable fun p : Ω × ℝ => (qc (H' p.1, ηL p.1), p.2))
    simp only [Function.comp_def] at h
    exact h
  have hcQ : Measurable fun p : Ω × ℝ => curveConfig H₀ (curveTimeTranslate p.2 (qc (H' p.1, ηL p.1))) :=
    (measurable_curveConfig hK).comp hQm
  have hΦae : (fun p => polygonalConfig H₀ (phaseShiftedData η₀ G 1 p)) =ᵐ[P.prod zeroConePhase]
      fun p => curveConfig H₀ (curveTimeTranslate p.2 (qc (H' p.1, ηL p.1))) :=
    hR1.mono fun p hp => hp.1
  have hΦm : AEMeasurable (fun p => polygonalConfig H₀ (phaseShiftedData η₀ G 1 p)) (P.prod zeroConePhase) :=
    ⟨_, hcQ, hΦae⟩
  have hcQ' : Measurable fun w : (Ω × ℝ) × (ZeroConeRoot.DyCoord × ℝ) =>
      curveConfig H₀ (curveTimeTranslate w.1.2 (qc (H' w.1.1, ηL w.1.1))) := hcQ.comp measurable_fst
  unfold ExactSquareRerooting
  refine ⟨(Ω × ℝ) × (ZeroConeRoot.DyCoord × ℝ), inferInstance,
    (P.prod zeroConePhase).prod (ZeroConeRoot.uniformDyadicLaw.prod (unifIco 1)),
    fun w => polygonalConfig H₀ (phaseShiftedData η₀ G 1 w.1), inferInstance,
    ⟨_, hcQ', Measure.quasiMeasurePreserving_fst.ae_eq_comp hΦae⟩,
    extSqRe γ H', extSqIm γ H', extSqSide γ H', fun n => measurable_extSq γ hH'm n,
    fun n w => rootSqSide_pos _ _ _, ae_eventually_ball_subset_extSq D hγ hA4 hH'm hμH',
    extScale γ H' Cn, measurable_extScale γ hH'm hCnm, ?_⟩
  intro n F hF
  -- the integrand in terms of the rerooted curve
  have hstep1 : ∀ᵐ w ∂(P.prod zeroConePhase).prod (ZeroConeRoot.uniformDyadicLaw.prod (unifIco 1)), ∀ z,
      F (similarityConfig (extScale γ H' Cn n (w, z)) z (polygonalConfig H₀ (phaseShiftedData η₀ G 1 w.1))) =
        F (curveConfig H₀ (curveSimilarityPullback
          (Cn n (H' w.1.1, (w.2.1, (sqCoord (ZeroConeRoot.fieldArea γ (H' w.1.1)) w.2.1 ((n : ℝ≥0∞) + 1) z,
            w.2.2)))) (Complex.orthonormalBasisOneI.repr.symm z)
          (curveTimeTranslate w.1.2 (qc (H' w.1.1, ηL w.1.1))))) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hR1] with w hw z
    obtain ⟨hΦw, hval⟩ := hw
    set x : Field × ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ := (H' w.1.1, (w.2.1,
      (sqCoord (ZeroConeRoot.fieldArea γ (H' w.1.1)) w.2.1 ((n : ℝ≥0∞) + 1) z, w.2.2)))
    have hsc : (Cn n x)⁻¹ = Real.exp (extScale γ H' Cn n (w, z)) := by
      rw [show extScale γ H' Cn n (w, z) = -Real.log (Cn n x) from rfl, Real.exp_neg,
        Real.exp_log (hCnpos n x)]
    rw [hΦw]
    congr 1
    have h := isSimilar_polygonalConfig_curveCode H₀ hval 0 (hCnpos n x) (Complex.orthonormalBasisOneI.repr.symm z)
    rw [curveTimeTranslate_intCast_zero] at h
    exact similarityConfig_eq_of_isSimilar h hsc (LinearIsometryEquiv.apply_symm_apply _ z)
  have hΛ : Measurable fun p : ((Field × C(ℝ, ℂ)) × ℝ) × (ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ) =>
      F (curveConfig H₀ (squareCurve γ ((n : ℝ≥0∞) + 1) (Cn n) qc p.1 p.2)) := by
    have h := (hF.comp (measurable_curveConfig hK)).comp (measurable_squareCurve γ ((n : ℝ≥0∞) + 1) (hCnm n) hqcm)
    simp only [Function.comp_def] at h
    exact h
  have hinner : Measurable fun w : (Ω × ℝ) × (ZeroConeRoot.DyCoord × ℝ) =>
      ∫⁻ u, F (curveConfig H₀ (squareCurve γ ((n : ℝ≥0∞) + 1) (Cn n) qc ((H' w.1.1, ηL w.1.1), w.1.2)
        (w.2.1, (u, w.2.2)))) ∂ZeroConeRoot.unifSquareLaw := by
    have h := hΛ.comp ((((hH'm.comp measurable_fst.fst.fst).prodMk (hηm.comp measurable_fst.fst.fst)).prodMk
        measurable_fst.fst.snd).prodMk (measurable_fst.snd.fst.prodMk (measurable_snd.prodMk measurable_fst.snd.snd)) :
      Measurable fun p : ((Ω × ℝ) × (ZeroConeRoot.DyCoord × ℝ)) × (ℝ × ℝ) =>
        (((H' p.1.1.1, ηL p.1.1.1), p.1.1.2), (p.1.2.1, (p.2, p.1.2.2))))
    simp only [Function.comp_def] at h
    exact h.lintegral_prod_right'
  calc _ = ∫⁻ w, (⨍⁻ z in planeSquare (extSqRe γ H' n w) (extSqIm γ H' n w) (extSqSide γ H' n w),
          F (curveConfig H₀ (curveSimilarityPullback
            (Cn n (H' w.1.1, (w.2.1, (sqCoord (ZeroConeRoot.fieldArea γ (H' w.1.1)) w.2.1 ((n : ℝ≥0∞) + 1) z,
              w.2.2)))) (Complex.orthonormalBasisOneI.repr.symm z)
            (curveTimeTranslate w.1.2 (qc (H' w.1.1, ηL w.1.1))))) ∂volume)
          ∂((P.prod zeroConePhase).prod (ZeroConeRoot.uniformDyadicLaw.prod (unifIco 1))) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hstep1] with w hw
        simp only [hw]
    _ = ∫⁻ w, ∫⁻ u, F (curveConfig H₀ (squareCurve γ ((n : ℝ≥0∞) + 1) (Cn n) qc ((H' w.1.1, ηL w.1.1), w.1.2)
          (w.2.1, (u, w.2.2)))) ∂ZeroConeRoot.unifSquareLaw
          ∂((P.prod zeroConePhase).prod (ZeroConeRoot.uniformDyadicLaw.prod (unifIco 1))) :=
        lintegral_congr fun w =>
          setLAverage_rootSq_eq γ ((n : ℝ≥0∞) + 1) H₀ hK hF (hCnm n) qc (H' w.1.1) (ηL w.1.1) w.1.2 w.2.1 w.2.2
    _ = ∫⁻ p, ∫⁻ w₂, ∫⁻ u, F (curveConfig H₀ (squareCurve γ ((n : ℝ≥0∞) + 1) (Cn n) qc ((H' p.1, ηL p.1), p.2)
          (w₂.1, (u, w₂.2)))) ∂ZeroConeRoot.unifSquareLaw ∂(ZeroConeRoot.uniformDyadicLaw.prod (unifIco 1))
          ∂(P.prod zeroConePhase) := lintegral_prod _ hinner.aemeasurable
    _ = ∫⁻ p, ∫⁻ x, F (curveConfig H₀ (squareCurve γ ((n : ℝ≥0∞) + 1) (Cn n) qc ((H' p.1, ηL p.1), p.2) x))
          ∂(ZeroConeRoot.uniformDyadicLaw.prod (ZeroConeRoot.unifSquareLaw.prod (unifIco 1)))
          ∂(P.prod zeroConePhase) := by
        refine lintegral_congr fun p => lintegral_prod_swap_mid
          (f := fun x => F (curveConfig H₀ (squareCurve γ ((n : ℝ≥0∞) + 1) (Cn n) qc ((H' p.1, ηL p.1), p.2) x))) ?_
        have h := hΛ.comp (measurable_const.prodMk measurable_id :
          Measurable fun x : ZeroConeRoot.DyCoord × (ℝ × ℝ) × ℝ => (((H' p.1, ηL p.1), p.2), x))
        simp only [Function.comp_def] at h
        exact h
    _ = ∫⁻ p, F (curveConfig H₀ (curveTimeTranslate p.2 (qc (H' p.1, ηL p.1)))) ∂(P.prod zeroConePhase) :=
        lintegral_squareCurve_eq D hγ hS H₀ hK hF hH'm hpair hqcm hqcov (hCnm n) (hCnpos n) (hCnlaw n)
    _ = ∫⁻ p, F (polygonalConfig H₀ (phaseShiftedData η₀ G 1 p)) ∂(P.prod zeroConePhase) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hR1] with p hp
        rw [hp.1]
    _ = _ := (lintegral_map' hF.aemeasurable hΦm).symm

end ZeroCone

end MatedCRT.ZeroConePolygonal
