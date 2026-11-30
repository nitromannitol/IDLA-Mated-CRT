import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawHolds
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawCellCov
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawDyadic

/-!
# The rooting law is unchanged by the mass normalization at the origin

For the law clause of Gwynne–Miller–Sheffield (arXiv:1705.11161, Lemma A.4, p. 38): rooting a field `f` at the uniform
point of the capped square at `0` of an independent uniform dyadic system, and normalizing the mass at the root, gives
the same law as doing so for `f₁ = massRoot γ f 0` with a fresh independent system. Almost surely the root of `f` is the
root of `f₁` for the transported system `c⁻¹ 𝒟`, `c = massScale γ f 0`, with the same coordinates in the cell
(`massRoot_cellPoint_eq`), and the transported system is again uniform and independent of the field
(Gwynne–Miller–Sheffield, arXiv:1807.07515, Lemma 2.1, `measurePreserving_simCoord`).

The covariance of the area measure used for `massRoot_cellPoint_eq` is pathwise: `ConeAreaCovariance.areaMap_spec`
(`areaMap_lqgSimilarityField`) holds for every field of the good set and every similarity `h ↦ h(C · + z) + Q log C`
at once. In print, the almost sure covariance for all conformal maps simultaneously is discussed in
Duplantier–Miller–Sheffield (arXiv:1409.7055, p. 7, the remark on Sheffield–Wang after the coordinate change) and
is Sheffield–Wang (arXiv:1605.06171), Theorem 1.4.

## Main statements

* `ZeroConeLaw.rootSample_eq_cellPoint_cellAt`: the uniform root sampler is the point of the cell at `0`.
* `ZeroConeLaw.ae_massRoot_rootSample_eq_simCoord`: almost surely the mass rooting at the root of `f` is the mass
  rooting at the root of `massRoot γ f 0` for the transported system.
* `ZeroConeLaw.measurePreserving_simCoord_triple`: the transport of the system preserves the product law of the field,
  the system and the uniform point of the square.
* `ZeroConeLaw.map_massRoot_rootSample_eq`: the law of the mass rooting at the root of the `0`-quantum cone is the law
  obtained from the mass rooting at the origin with a fresh independent system.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace MatedCRT.ZeroConeLaw

open MatedCRTHarmonic MatedCRTHarmonic.MatedCRT
open ZeroConeRoot (DyCoord uniformDyadicLaw unifSquareLaw)
open LatticeProb.DyadicOffset (IsCompatible IsOffGrid dyadicSquares)
open LatticeProb.CappedSquare (IsCappedSquare)

/-! ### The root sampler as the point of the cell at the origin -/

/-- **The uniform root sampler is the point with coordinates `u` of the capped-square cell at `0`.** -/
theorem rootSample_eq_cellPoint_cellAt (ν : Measure ℂ) (q : DyCoord) (m : ℝ≥0∞) (u : ℝ × ℝ) :
    ZeroConeRoot.rootSample ν q m u = cellPoint (cellAt ν q m 0) u := by
  have hg : rootGenAt ν q m 0 = ZeroConeRoot.rootGen ν q m := by
    unfold rootGenAt ZeroConeRoot.rootGen chainMassAt ZeroConeRoot.chainMass
    simp only [Complex.zero_re, Complex.zero_im]
  unfold ZeroConeRoot.rootSample ZeroConeRoot.chainPoint cellPoint cellAt
  simp only [hg, Complex.zero_re, Complex.zero_im]

/-! ### Lifting almost sure statements through a forgotten factor -/

/-- An almost sure statement about the first two factors of a triple product with a probability measure last. -/
theorem ae_prod_assoc_of_ae {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ρ : Measure β) (σ : Measure γ) [SFinite μ] [SFinite ρ] [SFinite σ]
    [IsProbabilityMeasure σ] {p : α × β → Prop} (h : ∀ᵐ y ∂μ.prod ρ, p y) :
    ∀ᵐ x ∂μ.prod (ρ.prod σ), p (x.1, x.2.1) := by
  have h0 : ∀ᵐ y ∂(μ.prod (ρ.prod σ)).map (fun x => (x.1, x.2.1)), p y := by
    rw [map_forget_last₁]
    exact h
  exact ae_of_ae_map (measurable_fst.prodMk measurable_snd.fst).aemeasurable h0

/-! ### Almost sure invariance of the root under the dilation -/

/-- **Almost surely the mass rooting at the root of `f` is the mass rooting at the root of `massRoot γ f 0`** for the
dyadic system `simCoord (massScale γ f 0) 0 D` and the same coordinates `U` in the cell. -/
theorem ae_massRoot_rootSample_eq_simCoord (γ : ℝ) (hγ : γ ≠ 0) (μ : Measure Field) [SFinite μ]
    (hdata : ∀ᵐ f ∂μ, f ∈ ConeAreaCovariance.goodSet γ ∧ ConeAreaCovariance.areaMap γ f Set.univ = ⊤ ∧
      ConeAreaCovariance.areaMap γ f {0} = 0)
    (hA2 : ∀ᵐ p ∂μ.prod uniformDyadicLaw, ∀ m : ℝ≥0∞, m ≠ 0 → m ≠ ∞ →
      ∃ S, IsCappedSquare (dyadicSquares p.2.1 p.2.2.1 p.2.2.2) (⇑(ConeAreaCovariance.areaMap γ p.1)) m 0 S)
    {m : ℝ≥0∞} (hm0 : m ≠ 0) (hmT : m ≠ ∞) :
    ∀ᵐ x ∂μ.prod (uniformDyadicLaw.prod unifSquareLaw),
      massRoot γ x.1 (ZeroConeRoot.rootSample (ConeAreaCovariance.areaMap γ x.1) x.2.1 m x.2.2) =
        massRoot γ (massRoot γ x.1 0)
          (ZeroConeRoot.rootSample (ConeAreaCovariance.areaMap γ (massRoot γ x.1 0))
            (simCoord (massScale γ x.1 0) 0 x.2.1) m x.2.2) := by
  have hloc : ∀ᵐ f ∂μ, ∀ K : Set ℂ, IsCompact K → ConeAreaCovariance.areaMap γ f K < ⊤ :=
    hdata.mono fun f hf => areaMap_lt_top_of_mem_goodSet hf.1
  have hgp := ZeroConeRoot.ae_goodPair (M := ConeAreaCovariance.areaMap γ) hloc hA2
  have haff := ZeroConeRoot.ae_rootSample_affine hgp hm0 hmT
  -- positivity of the mass radius at the root
  have hpos2 : ∀ᵐ p ∂μ.prod uniformDyadicLaw,
      ∀ᵐ u ∂unifSquareLaw, 0 < massScale γ p.1
        (ZeroConeRoot.rootSample (ConeAreaCovariance.areaMap γ p.1) p.2 m u) := by
    have hd1 : ∀ᵐ p ∂μ.prod uniformDyadicLaw, p.1 ∈ ConeAreaCovariance.goodSet γ ∧
        ConeAreaCovariance.areaMap γ p.1 Set.univ = ⊤ :=
      ZeroConeRoot.ae_prod_fst_of_ae (p := fun f : Field => f ∈ ConeAreaCovariance.goodSet γ ∧
        ConeAreaCovariance.areaMap γ f Set.univ = ⊤) (hdata.mono fun f hf => ⟨hf.1, hf.2.1⟩)
    filter_upwards [hd1, haff] with p hp ha
    obtain ⟨a, c, ℓ, hℓ, -, hr⟩ := ha
    exact ae_massScale_pos_affine hp.1 (by rw [hp.2]; exact ENNReal.one_lt_top)
      (Zq := ZeroConeRoot.rootSample (ConeAreaCovariance.areaMap γ p.1) p.2 m) hℓ hr
  have hRm : Measurable fun x : Field × DyCoord × (ℝ × ℝ) =>
      ZeroConeRoot.rootSample (ConeAreaCovariance.areaMap γ x.1) x.2.1 m x.2.2 :=
    ZeroConeRoot.measurable_rootSample_comp ((ConeAreaCovariance.measurable_areaMap γ).comp measurable_fst)
      measurable_snd.fst measurable_snd.snd m
  have hmeas : MeasurableSet {x : Field × DyCoord × (ℝ × ℝ) |
      0 < massScale γ x.1 (ZeroConeRoot.rootSample (ConeAreaCovariance.areaMap γ x.1) x.2.1 m x.2.2)} :=
    measurableSet_lt measurable_const (measurable_massScale_comp γ measurable_fst hRm)
  have hpos3 : ∀ᵐ x ∂μ.prod (uniformDyadicLaw.prod unifSquareLaw),
      0 < massScale γ x.1 (ZeroConeRoot.rootSample (ConeAreaCovariance.areaMap γ x.1) x.2.1 m x.2.2) := by
    refine (Measure.ae_prod_iff_ae_ae hmeas).2 ?_
    filter_upwards [Measure.ae_ae_of_ae_prod hpos2] with f hf
    refine (Measure.ae_prod_iff_ae_ae (measurable_prodMk_left hmeas)).2 ?_
    exact hf
  -- the other almost sure properties
  have hdata3 : ∀ᵐ x ∂μ.prod (uniformDyadicLaw.prod unifSquareLaw), x.1 ∈ ConeAreaCovariance.goodSet γ ∧
      ConeAreaCovariance.areaMap γ x.1 Set.univ = ⊤ ∧ ConeAreaCovariance.areaMap γ x.1 {0} = 0 :=
    ZeroConeRoot.ae_prod_fst_of_ae hdata
  have hD1 : ∀ᵐ y ∂uniformDyadicLaw.prod unifSquareLaw, IsCompatible y.1.2.1 ∧ IsCompatible y.1.2.2 ∧
      IsOffGrid y.1.1 y.1.2.1 y.1.2.2 0 :=
    ZeroConeRoot.ae_prod_fst_of_ae (LatticeProb.DyadicOffset.ae_isCompatible_isOffGrid_system 0)
  have hD3 : ∀ᵐ x ∂μ.prod (uniformDyadicLaw.prod unifSquareLaw), IsCompatible x.2.1.2.1 ∧
      IsCompatible x.2.1.2.2 ∧ IsOffGrid x.2.1.1 x.2.1.2.1 x.2.1.2.2 0 :=
    ZeroConeRoot.ae_prod_snd_of_ae hD1
  have hS3 := ae_prod_assoc_of_ae μ uniformDyadicLaw unifSquareLaw
    (p := fun p : Field × DyCoord => ∃ S, IsCappedSquare (dyadicSquares p.2.1 p.2.2.1 p.2.2.2)
      (⇑(ConeAreaCovariance.areaMap γ p.1)) m 0 S) (hA2.mono fun p hp => hp m hm0 hmT)
  filter_upwards [hdata3, hD3, hS3, hpos3] with x hx hD hS hpos
  obtain ⟨hf, hinf, hno⟩ := hx
  obtain ⟨h₁, h₂, hw⟩ := hD
  obtain ⟨S, hS⟩ := hS
  have hc : 0 < massScale γ x.1 0 :=
    massRadius_pos_of_one_lt (areaMap_lt_top_of_mem_goodSet hf) hno (by rw [hinf]; exact ENNReal.one_lt_top)
  have hpos' : 0 < massScale γ x.1 (cellPoint (cellAt (ConeAreaCovariance.areaMap γ x.1) x.2.1 m 0) x.2.2) := by
    rw [← rootSample_eq_cellPoint_cellAt]
    exact hpos
  have key := massRoot_cellPoint_eq hγ hf h₁ h₂ hw hS hc x.2.2 hpos'
  rw [rootSample_eq_cellPoint_cellAt, rootSample_eq_cellPoint_cellAt]
  exact key

/-! ### The transport of the system preserves the law -/

/-- **The transport of the dyadic system by `c⁻¹ (· − 0)` preserves the law of the field, the system and the point of
the square**: `(a, q, u) ↦ (a, simCoord (c a) 0 q, u)` preserves `μ ⊗ (uniformDyadicLaw ⊗ unifSquareLaw)`
(Gwynne–Miller–Sheffield, arXiv:1807.07515, Lemma 2.1). -/
theorem measurePreserving_simCoord_triple {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {c : α → ℝ} (hc : Measurable c) :
    MeasurePreserving (fun x : α × DyCoord × (ℝ × ℝ) => (x.1, simCoord (c x.1) 0 x.2.1, x.2.2))
      (μ.prod (uniformDyadicLaw.prod unifSquareLaw)) (μ.prod (uniformDyadicLaw.prod unifSquareLaw)) := by
  have h1 := measurePreserving_simCoord (μ := μ) (z := fun _ => (0 : ℂ)) hc measurable_const
  have h2 := h1.prod (MeasurePreserving.id unifSquareLaw)
  have h3 := (measurePreserving_prodAssoc μ uniformDyadicLaw unifSquareLaw).comp
    (h2.comp (measurePreserving_prodAssoc μ uniformDyadicLaw unifSquareLaw).symm)
  exact h3

/-! ### The law of the rooting -/

/-- **The law of the mass rooting at the root of a random field is unchanged by the mass normalization at the
origin**, for a field law whose capped squares exist: the root of `f` is the root of `massRoot γ f 0` for the dyadic
system `c⁻¹ 𝒟`, which is again uniform and independent of the field. -/
theorem map_massRoot_rootSample_eq_of_ae (γ : ℝ) (hγ : γ ≠ 0) (μ : Measure Field) [SFinite μ]
    (hdata : ∀ᵐ f ∂μ, f ∈ ConeAreaCovariance.goodSet γ ∧ ConeAreaCovariance.areaMap γ f Set.univ = ⊤ ∧
      ConeAreaCovariance.areaMap γ f {0} = 0)
    (hA2 : ∀ᵐ p ∂μ.prod uniformDyadicLaw, ∀ m : ℝ≥0∞, m ≠ 0 → m ≠ ∞ →
      ∃ S, IsCappedSquare (dyadicSquares p.2.1 p.2.2.1 p.2.2.2) (⇑(ConeAreaCovariance.areaMap γ p.1)) m 0 S)
    {m : ℝ≥0∞} (hm0 : m ≠ 0) (hmT : m ≠ ∞) :
    (μ.prod (uniformDyadicLaw.prod unifSquareLaw)).map
        (fun x => massRoot γ x.1 (ZeroConeRoot.rootSample (ConeAreaCovariance.areaMap γ x.1) x.2.1 m x.2.2)) =
      ((μ.map fun f => massRoot γ f 0).prod (uniformDyadicLaw.prod unifSquareLaw)).map
        (fun x => massRoot γ x.1 (ZeroConeRoot.rootSample (ConeAreaCovariance.areaMap γ x.1) x.2.1 m x.2.2)) := by
  have hae := ae_massRoot_rootSample_eq_simCoord γ hγ μ hdata hA2 hm0 hmT
  have hΞ : Measurable fun x : Field × DyCoord × (ℝ × ℝ) =>
      massRoot γ x.1 (ZeroConeRoot.rootSample (ConeAreaCovariance.areaMap γ x.1) x.2.1 m x.2.2) :=
    measurable_massRoot_comp γ measurable_fst
      (ZeroConeRoot.measurable_rootSample_comp ((ConeAreaCovariance.measurable_areaMap γ).comp measurable_fst)
        measurable_snd.fst measurable_snd.snd m)
  have hF : Measurable fun f : Field => massRoot γ f 0 :=
    measurable_massRoot_comp γ measurable_id measurable_const
  have hc : Measurable fun f : Field => massScale γ f 0 :=
    measurable_massScale_comp γ measurable_id measurable_const
  have hG : Measurable fun x : Field × DyCoord × (ℝ × ℝ) => ((massRoot γ x.1 0, x.2) : Field × DyCoord × (ℝ × ℝ)) :=
    (hF.comp measurable_fst).prodMk measurable_snd
  have hT := measurePreserving_simCoord_triple (μ := μ) hc
  have hΞG : Measurable fun x : Field × DyCoord × (ℝ × ℝ) =>
      massRoot γ (massRoot γ x.1 0) (ZeroConeRoot.rootSample
        (ConeAreaCovariance.areaMap γ (massRoot γ x.1 0)) x.2.1 m x.2.2) := by
    have h := hΞ.comp hG
    simp only [Function.comp_def] at h
    exact h
  have hid : (fun x : Field × DyCoord × (ℝ × ℝ) =>
      massRoot γ x.1 (ZeroConeRoot.rootSample (ConeAreaCovariance.areaMap γ x.1) x.2.1 m x.2.2)) =ᵐ[
        μ.prod (uniformDyadicLaw.prod unifSquareLaw)]
      fun x => (fun y : Field × DyCoord × (ℝ × ℝ) =>
        massRoot γ (massRoot γ y.1 0) (ZeroConeRoot.rootSample
          (ConeAreaCovariance.areaMap γ (massRoot γ y.1 0)) y.2.1 m y.2.2))
        (x.1, simCoord (massScale γ x.1 0) 0 x.2.1, x.2.2) := hae
  have hmap : ((μ.map fun f => massRoot γ f 0).prod (uniformDyadicLaw.prod unifSquareLaw)) =
      (μ.prod (uniformDyadicLaw.prod unifSquareLaw)).map
        (fun x : Field × DyCoord × (ℝ × ℝ) => ((massRoot γ x.1 0, x.2) : Field × DyCoord × (ℝ × ℝ))) := by
    have h := Measure.map_prod_map μ (uniformDyadicLaw.prod unifSquareLaw) (f := fun f : Field => massRoot γ f 0)
      (g := id) hF measurable_id
    rw [Measure.map_id] at h
    exact h
  rw [Measure.map_congr hid, hmap, Measure.map_map hΞ hG]
  have e1 := Measure.map_map (μ := μ.prod (uniformDyadicLaw.prod unifSquareLaw)) hΞG hT.measurable
  rw [hT.map_eq] at e1
  exact e1.symm

/-- **The rooting law for the mass normalization at the origin with a fresh system**: rooting the `0`-quantum cone at
the uniform point of its capped square and normalizing the mass at the root has the same law as doing so for the mass
rooting `massRoot γ f 0` with an independent uniform dyadic system and an independent uniform point of the square
(Gwynne–Miller–Sheffield, arXiv:1705.11161, Lemma A.4, p. 38; the transported system is uniform by
arXiv:1807.07515, Lemma 2.1). -/
theorem map_massRoot_rootSample_eq (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) {Ω' : Type} [MeasurableSpace Ω']
    (P' : Measure Ω') (X₀' : Ω' → Field) (b b' : ℝ≥0 → Ω' → ℝ) (hP : IsProbabilityMeasure P')
    (hX : LQGMetric.IsWholePlaneGFF X₀' P') (hb : IsBrownianReal b P') (hb' : IsBrownianReal b' P')
    (hXbb : IndepFun X₀' (fun ω => ((fun t => b t ω), (fun t => b' t ω))) P')
    (hbb' : IndepFun (fun ω t => b t ω) (fun ω t => b' t ω) P') {m : ℝ≥0∞} (hm0 : m ≠ 0) (hmT : m ≠ ∞) :
    ((P'.map (zeroConeFieldOf γ X₀' b b')).prod (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)).map
        (fun x => massRoot γ x.1 (ZeroConeRoot.rootSample (ConeAreaCovariance.areaMap γ x.1) x.2.1 m x.2.2)) =
      (((P'.map (zeroConeFieldOf γ X₀' b b')).map fun f => massRoot γ f 0).prod
          (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)).map
        (fun x => massRoot γ x.1 (ZeroConeRoot.rootSample (ConeAreaCovariance.areaMap γ x.1) x.2.1 m x.2.2)) := by
  have hdata := ae_zeroCone_areaData γ hγ P' X₀' b b' hP hX hb hb' hXbb hbb'
  have hgoodμ : ∀ᵐ f ∂P'.map (zeroConeFieldOf γ X₀' b b'), f ∈ ConeAreaCovariance.goodSet γ :=
    hdata.mono fun f hf => hf.1
  have hMv0 := hgoodμ.mono fun f hf => (ConeAreaCovariance.areaMap_spec hγ.1.ne' hf).1
  have hA2 := ae_exists_isCappedSquare_zeroCone γ hγ P' X₀' b b' hP hX hb hb' hXbb hbb'
    (ConeAreaCovariance.areaMap γ) (ConeAreaCovariance.measurable_areaMap γ) hMv0
  exact map_massRoot_rootSample_eq_of_ae γ hγ.1.ne' _ hdata hA2 hm0 hmT

end MatedCRT.ZeroConeLaw
