import MatedCRT.FirstPass.Derived.ZeroConeEdgeCountCodeProof
import MatedCRT.FirstPass.Derived.ZeroConePolygonalConfig

/-!
# The edge counts of the zero-cone cells as the frontier-side multiplicities of the curve

For a measurable version `G` of the boundary-length pair of the zero-cone curve and every mesh `1/n`, almost surely
in the sample and the phase `θ`, the contour edge counts at mesh `1/n` of `t ↦ G(t + θ/n)` are the
frontier-side multiplicities `cellSideMult 1` of the curve `t ↦ η₀((t + θ)/n)` (Gwynne–Miller–Sheffield,
arXiv:1705.11161v5, (1.2) and the proof of Proposition 2.2, pp. 20-21). This is the body of the proof of
`zeroConeEdgeCountCode` (`ZeroConeEdgeCountCodeProof.lean`) with the decoder `Ψ = cellSideMult 1` made explicit,
which the statement of `ZeroConeEdgeCountCode` hides behind an existential.

* `ae_phaseShiftedEdgeCount_eq_cellSideMult`: the identity at mesh `1/n`;
* `ae_phaseShiftedEdgeCount_one_eq_cellSideMult`, `ae_phaseShiftedData_eq_curveDatum`: at mesh `1`, the shifted
  unit-mesh datum is almost surely the curve `t ↦ η₀(t + θ)` with the multiplicities read off the curve.
* `curveConfig H₀ q`: the polygonal configuration of a curve `q` with the multiplicities read off the curve;
  `ae_polygonalConfig_eq_curveConfig`: almost surely the polygonal configuration of the shifted zero-cone data
  is `curveConfig H₀` of the shifted curve `phaseShiftedCurve 1 θ η₀`.

Named inputs, as for `zeroConeEdgeCountCode`: `CorrelatedBMNoCommonLocalMin` and
`CorrelatedBMPeanosphereTriplePointsNoContinuum`.
-/

set_option autoImplicit false

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MatedCRT.ZeroConePolygonal

open MatedCRTHarmonic MatedCRTHarmonic.MatedCRT MatedCRT.GMS310Transfer ReflectedGMS.GMS

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {X X₀ hIG₀ : Ω → Field} {B B' B₀ B₀' : ℝ≥0 → Ω → ℝ} {U : Ω → ℝ}
  {ηL η η₀ : Ω → C(ℝ, ℂ)} {bm : Ω → Path2}

/-- **The edge counts at mesh `1/n` are the frontier-side multiplicities of the rescaled shifted curve** (the body of
the proof of `zeroConeEdgeCountCode`, with `Ψ = cellSideMult 1`): for every measurable version `G` of the
boundary-length pair and every `n ≥ 1`, for almost every `(ω, θ)` under `P ⊗ Unif[0, 1]`, the edge counts at mesh
`1/n` of `t ↦ G(ω)(t + θ/n)` are `cellSideMult 1` of the curve `t ↦ η₀(ω)((t + θ)/n)`. -/
theorem ae_phaseShiftedEdgeCount_eq_cellSideMult (hcone : CorrelatedBMNoCommonLocalMin)
    (htriple : CorrelatedBMPeanosphereTriplePointsNoContinuum)
    (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm) (hγ : γ ∈ Ioo (0 : ℝ) 2)
    {G : Ω → Path2} (hG : IsZeroConeBoundaryPair D hγ G) (n : ℕ) (hn : 0 < n) :
    ∀ᵐ p ∂P.prod zeroConePhase, phaseShiftedEdgeCount (1 / (n : ℝ)) p.2 (G p.1) =
      fun j k => cellSideMult 1 ⇑(phaseShiftedCurve 1 p.2 (curveMeshRescale n (η₀ p.1))) j k := by
  have : IsProbabilityMeasure P := D.isProbabilityMeasure
  obtain ⟨-, hGae⟩ := hG
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hbm : AEMeasurable bm P := D.measurable_curves.2.2.2.aemeasurable
  have hη₀m : Measurable η₀ := D.measurable_curves.2.2.1
  -- the fibres of the curve are finite
  have hfinAE : ∀ᵐ ω ∂P, ∀ z, (⇑(η ω) ⁻¹' {z}).Finite := by
    obtain ⟨kv, hkv⟩ := D.visitBound
    filter_upwards [hkv, D.areaParam] with ω hk harea
    obtain ⟨⟨φ, -, hφ⟩, -⟩ := harea
    intro z
    have hset : ⇑(η ω) ⁻¹' {z} = φ ⁻¹' (ηL ω ⁻¹' {z}) := by
      ext t
      show η ω t = z ↔ ηL ω (φ t) = z
      rw [hφ]
    rw [hset]
    exact (Set.encard_lt_top_iff.1 ((hk z).trans_lt (ENat.natCast_lt_top kv))).preimage φ.injective.injOn
  -- almost every time is visited once by the zero-cone curve
  have hMV : ∀ᵐ ω ∂P, volume (multipleVisitWitness ⇑(η₀ ω)) = 0 := by
    filter_upwards [MesoModel.FrozenIdentities.ae_exists_isVagueLimitC_cone₀ D hγ, D.areaParam₀]
      with ω hv hpar
    obtain ⟨μ, hμ⟩ := hv
    exact volume_multipleVisitWitness_eq_zero (η₀ ω).continuous hμ.1 (hpar.2 μ hμ)
  -- the phases for which a cell endpoint is visited twice form a null set
  set E : Set (Ω × ℝ) :=
    {p | ∃ k : ℤ, (n : ℝ)⁻¹ * ((k : ℝ) + p.2) ∈ multipleVisitWitness ⇑(η₀ p.1)} with hE
  have hEm : MeasurableSet E := by
    rw [hE, ofPred_exists]
    exact MeasurableSet.iUnion fun k => measurableSet_multipleVisitWitness.preimage
      (f := fun p : Ω × ℝ => (η₀ p.1, (n : ℝ)⁻¹ * ((k : ℝ) + p.2))) (by fun_prop)
  have hE0 : (P.prod zeroConePhase) E = 0 := by
    rw [Measure.measure_prod_null hEm]
    filter_upwards [hMV] with ω hω
    have hsub : Prod.mk ω ⁻¹' E ⊆ ⋃ k : ℤ, (fun θ : ℝ => (k : ℝ) + θ) ⁻¹'
        ((fun x : ℝ => (n : ℝ)⁻¹ * x) ⁻¹' multipleVisitWitness ⇑(η₀ ω)) := by
      rintro θ ⟨k, hk⟩
      exact mem_iUnion.2 ⟨k, hk⟩
    have hnull : volume (⋃ k : ℤ, (fun θ : ℝ => (k : ℝ) + θ) ⁻¹'
        ((fun x : ℝ => (n : ℝ)⁻¹ * x) ⁻¹' multipleVisitWitness ⇑(η₀ ω))) = 0 :=
      measure_iUnion_null fun k => by
        rw [measure_preimage_add, Real.volume_preimage_mul_left (inv_ne_zero hn'.ne'), hω, mul_zero]
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self (measure_mono_null hsub hnull)
  have hEc : ∀ᵐ p ∂P.prod zeroConePhase, p ∉ E :=
    ae_iff.2 (by simpa only [not_not, ofPred_mem_eq] using hE0)
  have hlift : ∀ {Q : Ω → Prop}, (∀ᵐ ω ∂P, Q ω) → ∀ᵐ p ∂P.prod zeroConePhase, Q p.1 :=
    fun h => Measure.quasiMeasurePreserving_fst.ae h
  filter_upwards [hlift (ae_peanosphere_of_isMatingOfTreesCoupling D),
    hlift (LatticeProb.ae_coupled_area_clock D hγ), hlift hGae, hlift hfinAE,
    hlift (ae_of_ae_map hbm (htriple γ hγ.1 hγ.2 _ D.boundaryLawBM)),
    hlift (ae_of_ae_map hbm (hcone γ hγ.1 hγ.2 _ D.boundaryLawBM)), hEc]
    with p hPe hclk hGω hfin htr hcn hp
  set ω := p.1
  set θ := p.2
  obtain ⟨ψ, -, hη₀ψ, hψ⟩ := hclk
  -- the cell endpoints are visited once
  have hunique : ∀ k : ℤ, ∀ s, η₀ ω s = η₀ ω ((n : ℝ)⁻¹ * ((k : ℝ) + θ)) →
      s = (n : ℝ)⁻¹ * ((k : ℝ) + θ) :=
    fun k s hs => eq_of_notMem_multipleVisitWitness (fun hk => hp ⟨k, hk⟩) hs
  -- the time change `e t = ψ ((t + θ)/n)`
  have hmono : StrictMono fun t : ℝ => ψ ((n : ℝ)⁻¹ * (t + θ)) :=
    ψ.strictMono.comp fun a b hab => mul_lt_mul_of_pos_left (by linarith) (inv_pos.2 hn')
  have hsurj : Function.Surjective fun t : ℝ => ψ ((n : ℝ)⁻¹ * (t + θ)) := fun y =>
    ⟨(n : ℝ) * ψ.symm y - θ, by
      show ψ ((n : ℝ)⁻¹ * ((n : ℝ) * ψ.symm y - θ + θ)) = y
      rw [sub_add_cancel, inv_mul_cancel_left₀ hn'.ne', ψ.apply_symm_apply]⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ ≃o ℝ, ∀ t, e t = ψ ((n : ℝ)⁻¹ * (t + θ)) :=
    ⟨StrictMono.orderIsoOfSurjective _ hmono hsurj, fun t => rfl⟩
  have Pe := hPe.comp_orderIso e
  set w : Path2 := ⟨fun t => bm ω (e t), (bm ω).continuous.comp e.continuous⟩
  -- the hypotheses of the deterministic identity
  have hfin' : ∀ z, ((fun t => η ω (e t)) ⁻¹' {z}).Finite := fun z =>
    (hfin z).preimage (f := ⇑e) e.injective.injOn
  have htr' : ¬ ContainsNondegenerateContinuum (curveTriplePoints fun t => η ω (e t)) := by
    rintro ⟨K, hK, hKc⟩
    exact htr _ hPe ⟨K, hK.trans fun z ⟨t₁, t₂, t₃, h12, h23, h1, h2, h3⟩ =>
      ⟨e t₁, e t₂, e t₃, e.strictMono h12, e.strictMono h23, h1, h2, h3⟩, hKc⟩
  have hmin : ∀ (Y : ℝ → ℝ) (x : ℝ), IsLocalMin (fun t => Y (e t)) x → IsLocalMin Y (e x) := by
    intro Y x hx
    have hx₀ : IsLocalMin (Y ∘ e) (e.symm (e x)) := by
      rw [e.symm_apply_apply]
      exact hx
    have h := hx₀.comp_continuous (e.symm.continuous.continuousAt (x := e x))
    simpa only [Function.comp_def, e.apply_symm_apply] using h
  have hcone' : ∀ u, ¬ (IsLocalMin (RouteM.lCoord w) u ∧ IsLocalMin (RouteM.rCoord w) u) := fun u hu =>
    hcn (e u) ⟨hmin (fun s => lrCoord 0 s (bm ω)) u hu.1, hmin (fun s => lrCoord 1 s (bm ω)) u hu.2⟩
  have hdesc' : ∀ k : ℤ, IsTwoSidedDescent (RouteM.lCoord w) ((1 : ℝ) * k) ∧
      IsTwoSidedDescent (RouteM.rCoord w) ((1 : ℝ) * k) := by
    intro k
    rw [one_mul]
    have hu : ∀ t, η ω t = η ω (e k) → t = e k := by
      intro t ht
      have h1 := hunique k (ψ.symm t) (by rw [hη₀ψ, hη₀ψ, ψ.apply_symm_apply, ht, he])
      rw [he, ← h1, ψ.apply_symm_apply]
    obtain ⟨hl, hr⟩ := isTwoSidedDescent_of_forall_eq hPe hu
    exact ⟨isTwoSidedDescent_comp_orderIso e hl, isTwoSidedDescent_comp_orderIso e hr⟩
  have hcurve : ⇑(phaseShiftedCurve 1 θ (curveMeshRescale n (η₀ ω))) = fun t => η ω (e t) := by
    funext t
    show η₀ ω ((t + 1 * θ) / n) = η ω (e t)
    rw [hη₀ψ, he]
    exact congrArg (fun x => η ω (ψ x)) (by ring)
  have hG' : ∀ t, G ω (1 / (n : ℝ) * t + 1 / (n : ℝ) * θ) = bm ω (e t) := fun t => by
    rw [hGω, hψ, he]
    exact congrArg (fun x => bm ω (ψ x)) (by ring)
  funext j k
  calc phaseShiftedEdgeCount (1 / (n : ℝ)) θ (G ω) j k
      = bmEdgeCount 1 (fun t => (G ω (1 / (n : ℝ) * t + 1 / (n : ℝ) * θ)).1)
          (fun t => (G ω (1 / (n : ℝ) * t + 1 / (n : ℝ) * θ)).2) j k :=
        (bmEdgeCount_comp_mul_left (L := fun t => (G ω (t + 1 / (n : ℝ) * θ)).1)
          (R := fun t => (G ω (t + 1 / (n : ℝ) * θ)).2) (one_div_pos.2 hn') j k).symm
    _ = bmEdgeCount 1 (RouteM.lCoord w) (RouteM.rCoord w) j k := by
        congr 1
        · funext t
          exact congrArg Prod.fst (hG' t)
        · funext t
          exact congrArg Prod.snd (hG' t)
    _ = cellSideMult 1 (fun t => η ω (e t)) j k :=
        bmEdgeCount_eq_cellSideMult Pe hfin' htr' hcone' one_pos hdesc' j k
    _ = cellSideMult 1 ⇑(phaseShiftedCurve 1 θ (curveMeshRescale n (η₀ ω))) j k := by
        rw [hcurve]

/-- **At mesh `1`, the edge counts are the frontier-side multiplicities of the shifted curve.** -/
theorem ae_phaseShiftedEdgeCount_one_eq_cellSideMult (hcone : CorrelatedBMNoCommonLocalMin)
    (htriple : CorrelatedBMPeanosphereTriplePointsNoContinuum)
    (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm) (hγ : γ ∈ Ioo (0 : ℝ) 2)
    {G : Ω → Path2} (hG : IsZeroConeBoundaryPair D hγ G) :
    ∀ᵐ p ∂P.prod zeroConePhase, phaseShiftedEdgeCount 1 p.2 (G p.1) =
      fun j k => cellSideMult 1 ⇑(phaseShiftedCurve 1 p.2 (η₀ p.1)) j k := by
  filter_upwards [ae_phaseShiftedEdgeCount_eq_cellSideMult hcone htriple D hγ hG 1 one_pos] with p hp
  rw [Nat.cast_one, div_one, curveMeshRescale_one] at hp
  exact hp

/-- The unit-mesh datum of a curve with the frontier-side multiplicities read off the curve. -/
def curveDatum (q : C(ℝ, ℂ)) : C(ℝ, ℂ) × (ℤ → ℤ → ℕ) := (q, fun j k => cellSideMult 1 ⇑q j k)

theorem measurable_curveDatum : Measurable curveDatum :=
  measurable_id.prodMk
    (Measurable.of_eval fun j => Measurable.of_eval fun k => measurable_cellSideMult 1 j k)

/-- **The shifted unit-mesh datum is almost surely the datum of the shifted curve**: for almost every
`(ω, θ)`, `phaseShiftedData η₀ G 1 (ω, θ)` is the curve `t ↦ η₀(ω)(t + θ)` with the multiplicities read off
the curve. -/
theorem ae_phaseShiftedData_eq_curveDatum (hcone : CorrelatedBMNoCommonLocalMin)
    (htriple : CorrelatedBMPeanosphereTriplePointsNoContinuum)
    (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm) (hγ : γ ∈ Ioo (0 : ℝ) 2)
    {G : Ω → Path2} (hG : IsZeroConeBoundaryPair D hγ G) :
    ∀ᵐ p ∂P.prod zeroConePhase,
      phaseShiftedData η₀ G 1 p = curveDatum (phaseShiftedCurve 1 p.2 (η₀ p.1)) := by
  filter_upwards [ae_phaseShiftedEdgeCount_one_eq_cellSideMult hcone htriple D hγ hG] with p hp
  show (phaseShiftedCurve 1 p.2 (η₀ p.1), phaseShiftedEdgeCount 1 p.2 (G p.1)) = _
  rw [hp]
  rfl

/-- **The polygonal configuration of a curve** `q`, with the frontier-side multiplicities `cellSideMult 1` read
off the curve as edge counts (the default point `H₀` off the valid data). -/
def curveConfig (H₀ : GMSSpace) (q : C(ℝ, ℂ)) : GMSSpace :=
  polygonalConfig H₀ (q, fun j k => cellSideMult 1 ⇑q j k)

theorem curveConfig_eq_polygonalConfig_curveDatum (H₀ : GMSSpace) (q : C(ℝ, ℂ)) :
    curveConfig H₀ q = polygonalConfig H₀ (curveDatum q) := rfl

theorem measurable_curveConfig {H₀ : GMSSpace} (hK : Measurable (polygonalConfig H₀)) :
    Measurable (curveConfig H₀) :=
  hK.comp measurable_curveDatum

/-- **The polygonal configuration of the shifted zero-cone data is almost surely the polygonal configuration of
the shifted curve**: for every measurable version `G` of the boundary-length pair and every default point `H₀`,
for almost every `(ω, θ)`, `polygonalConfig H₀ (phaseShiftedData η₀ G 1 (ω, θ))` is `curveConfig H₀` of the
curve `t ↦ η₀(ω)(t + θ)`. -/
theorem ae_polygonalConfig_eq_curveConfig (hcone : CorrelatedBMNoCommonLocalMin)
    (htriple : CorrelatedBMPeanosphereTriplePointsNoContinuum)
    (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm) (hγ : γ ∈ Ioo (0 : ℝ) 2)
    (H₀ : GMSSpace) {G : Ω → Path2} (hG : IsZeroConeBoundaryPair D hγ G) :
    ∀ᵐ p ∂P.prod zeroConePhase, polygonalConfig H₀ (phaseShiftedData η₀ G 1 p) =
      curveConfig H₀ (phaseShiftedCurve 1 p.2 (η₀ p.1)) := by
  filter_upwards [ae_phaseShiftedData_eq_curveDatum hcone htriple D hγ hG] with p hp
  rw [hp]
  rfl

end MatedCRT.ZeroConePolygonal
