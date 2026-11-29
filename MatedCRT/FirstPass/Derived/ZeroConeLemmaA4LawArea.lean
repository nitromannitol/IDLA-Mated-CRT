import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawDefs
import LatticeProb.Bonanno.MatedCRTHarmonic.GMS4c.LocalAreaLimit
import LatticeProb.Bonanno.MatedCRTHarmonic.LQGCoord.WPArea

/-!
# Coordinate change, good set and locality for the law clause of Lemma A.4

Deterministic facts about the LQG coordinate change `h ↦ h(C · + z) + Q log C` (`lqgSimilarityField`) on the good
set of `ConeAreaCovariance` (fields whose mollified circle averages extend continuously to scale `0` and whose area
approximations converge):

* `ZeroConeLaw.lqgSimilarityField_mem_goodSet`, `ZeroConeLaw.areaMap_lqgSimilarityField`: the good set is invariant
  and the area map is covariant (`ConeAreaCovariance.areaMap_spec`).
* `ZeroConeLaw.ae_addConst_mem_goodSet`: a whole-plane GFF plus any constant lies in the good set almost surely.
* `ZeroConeLaw.areaMap_restrict_eq_of_restrictTo_eq`: the area map on an open set `V` depends only on the field near
  `V` (`GMS4c.lqgArea_restrict_eq_of_localField_eq`).
* `ZeroConeLaw.lqgSimilarityField_comp_center`: composition of coordinate changes.
* `ZeroConeLaw.circleAvg_lqgSimilarityField`, `ZeroConeLaw.massScale_lqgSimilarityField`,
  `ZeroConeLaw.massRoot_lqgSimilarityField`: covariance of circle averages, mass radii and mass rootings.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Pointwise

namespace MatedCRT.ZeroConeLaw

open MatedCRTHarmonic MatedCRTHarmonic.MatedCRT ConeAreaCovariance

/-- `LQGMetric.affineComp 1 0` is the identity on fields.

Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations,
`LQGMetric/Papers/GM/S1/WeakStrong.lean`, `affineComp_one_zero`, commit fdb5cad). -/
theorem affineComp_one_zero (g : Field) : LQGMetric.affineComp 1 0 g = g := by
  refine DFunLike.ext _ _ fun φ => ?_
  have e : LQGMetric.testAffinePull 1 0 φ = φ := TestFunction.ext fun x => by
    rw [LQGMetric.testAffinePull_apply _ _ one_ne_zero]; simp
  rw [LQGMetric.GFFInv.affineComp_apply, e]; simp

/-- **The good set is invariant under the LQG coordinate change.** -/
theorem lqgSimilarityField_mem_goodSet {γ : ℝ} (hγ : γ ≠ 0) {h : Field} (hh : h ∈ goodSet γ) {C : ℝ}
    (hC : 0 < C) (z : ℂ) : lqgSimilarityField γ C z h ∈ goodSet γ := by
  obtain ⟨hsr, μ, hμ⟩ := hh
  have htr := fun (ρ : ℝ) (hρ : 0 < ρ) (w : ℂ) => tendsto_mollAvgS_circleAvg_of_scaleRegular hsr hρ w
  have hlim := hasAreaLimitS_simField hγ htr hμ hC z 0
  rw [add_zero] at hlim
  exact ⟨scaleRegular_simField hsr hC z _, _, hlim⟩

/-- **Covariance of the area map under the LQG coordinate change.** -/
theorem areaMap_lqgSimilarityField {γ : ℝ} (hγ : γ ≠ 0) {h : Field} (hh : h ∈ goodSet γ) {C : ℝ}
    (hC : 0 < C) (z : ℂ) :
    areaMap γ (lqgSimilarityField γ C z h) = (areaMap γ h).map fun w => ((C⁻¹ : ℝ) : ℂ) * (w - z) :=
  (areaMap_spec hγ hh).2 C hC z

/-- **A whole-plane GFF plus any constant lies in the good set almost surely.** -/
theorem ae_addConst_mem_goodSet {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Field} (hX : LQGMetric.IsWholePlaneGFF X P) :
    ∀ᵐ ω ∂P, ∀ c : ℝ, LQGMetric.addConst (X ω) c ∈ goodSet γ := by
  filter_upwards [ae_scaleRegular_wp hX, LQGCoord.ae_hasAreaLimitS_wp hX hγ.1 hγ.2] with ω hsr hμ c
  have htr := fun (ρ : ℝ) (hρ : 0 < ρ) (w : ℂ) => tendsto_mollAvgS_circleAvg_of_scaleRegular hsr hρ w
  have hlim := hasAreaLimitS_simField hγ.1.ne' htr hμ one_pos 0 c
  rw [Real.log_one, mul_zero, zero_add, affineComp_one_zero] at hlim
  have hsr' := scaleRegular_simField hsr one_pos 0 c
  rw [affineComp_one_zero] at hsr'
  exact ⟨hsr', _, hlim⟩

/-- **Locality of the area map**: on an open set `V` it depends only on the field near `V`. -/
theorem areaMap_restrict_eq_of_restrictTo_eq {γ : ℝ} {h h' : Field} (hh : h ∈ goodSet γ)
    (hh' : h' ∈ goodSet γ) (V : TopologicalSpace.Opens ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hloc : LQGMetric.restrictTo (GMS4c.thickOpen V δ) h = LQGMetric.restrictTo (GMS4c.thickOpen V δ) h') :
    (areaMap γ h).restrict V = (areaMap γ h').restrict V := by
  rw [areaMap_of_mem hh, areaMap_of_mem hh']
  obtain ⟨-, μ, hμ⟩ := hh
  obtain ⟨-, μ', hμ'⟩ := hh'
  exact GMS4c.lqgArea_restrict_eq_of_localField_eq γ V hδ hloc ⟨μ, isVagueLimitC_of_hasAreaLimitS hμ⟩
    ⟨μ', isVagueLimitC_of_hasAreaLimitS hμ'⟩

/-- **Composition of LQG coordinate changes** at a general centre. -/
theorem lqgSimilarityField_comp_center (γ : ℝ) {C C' : ℝ} (hC : 0 < C) (hC' : 0 < C') (z u : ℂ)
    (h : Field) :
    lqgSimilarityField γ C' u (lqgSimilarityField γ C z h) = lqgSimilarityField γ (C * C') ((C : ℂ) * u + z) h := by
  unfold lqgSimilarityField
  rw [LQGMetric.GM.affineComp_addConst hC', LQGMetric.GM.affineComp_comp hC'.ne' hC.ne',
    LQGMetric.GFFLaw.addConst_addConst, Real.log_mul hC.ne' hC'.ne', mul_add]

/-- **Circle averages under the LQG coordinate change**, for scale regular fields. -/
theorem circleAvg_lqgSimilarityField (γ : ℝ) {h : Field} (hh : ScaleRegular h) {C : ℝ} (hC : 0 < C) (z : ℂ)
    {ρ : ℝ} (hρ : 0 < ρ) (u : ℂ) :
    LQGMetric.circleAvg (lqgSimilarityField γ C z h) ρ u =
      LQGMetric.circleAvg h (C * ρ) ((C : ℂ) * u + z) + MatedCRTHarmonic.MatedCRT.lqgQ γ * Real.log C :=
  LQGCoord.circleAvg_addConst_affineComp_of_tendsto hC _
    (tendsto_mollAvgS_circleAvg_of_scaleRegular hh (mul_pos hC hρ) _)

/-- The preimage of the ball `B_r(u)` under `w ↦ C⁻¹ (w − z)` is the ball `B_{C r}(C u + z)`. -/
theorem preimage_similarity_ball_center {C : ℝ} (hC : 0 < C) (z u : ℂ) (r : ℝ) :
    (fun w : ℂ => ((C⁻¹ : ℝ) : ℂ) * (w - z)) ⁻¹' Metric.ball u r = Metric.ball ((C : ℂ) * u + z) (C * r) := by
  have hC' : ((C : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  ext w
  have e : ((C⁻¹ : ℝ) : ℂ) * (w - z) - u = ((C⁻¹ : ℝ) : ℂ) * (w - ((C : ℂ) * u + z)) := by
    push_cast
    field_simp
    ring
  simp only [mem_preimage, Metric.mem_ball, dist_eq_norm, e, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_inv, abs_of_pos hC]
  rw [inv_mul_lt_iff₀ hC]

/-- **Covariance of the mass radius at a general point**: for `ν' = ν ∘ ψ`, `ψ(w) = C w + z`, the mass radii of
`ν'` at `u` are those of `ν` at `C u + z` divided by `C`. -/
theorem massRadius_map_similarity_center (ν : Measure ℂ) (s : ℝ) {C : ℝ} (hC : 0 < C) (z u : ℂ) :
    ZeroConeRoot.massRadius (ν.map fun w => ((C⁻¹ : ℝ) : ℂ) * (w - z)) s u =
      ZeroConeRoot.massRadius ν s ((C : ℂ) * u + z) / C := by
  have hmeas : Measurable fun w : ℂ => ((C⁻¹ : ℝ) : ℂ) * (w - z) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).measurable
  have hball : ∀ r, (ν.map fun w => ((C⁻¹ : ℝ) : ℂ) * (w - z)) (Metric.ball u r) =
      ν (Metric.ball ((C : ℂ) * u + z) (C * r)) := by
    intro r
    rw [Measure.map_apply hmeas measurableSet_ball, preimage_similarity_ball_center hC]
  have hset : {r : ℝ | 0 < r ∧ ENNReal.ofReal s <
        (ν.map fun w => ((C⁻¹ : ℝ) : ℂ) * (w - z)) (Metric.ball u r)} =
      C⁻¹ • {r : ℝ | 0 < r ∧ ENNReal.ofReal s < ν (Metric.ball ((C : ℂ) * u + z) r)} := by
    ext r
    rw [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hC.ne'), inv_inv, smul_eq_mul]
    simp only [mem_ofPred_eq, hball]
    constructor
    · rintro ⟨hr, h⟩
      exact ⟨mul_pos hC hr, h⟩
    · rintro ⟨hr, h⟩
      exact ⟨pos_of_mul_pos_right hr hC.le, h⟩
  unfold ZeroConeRoot.massRadius
  rw [hset, Real.sInf_smul_of_nonneg (inv_nonneg.2 hC.le), smul_eq_mul, div_eq_inv_mul]

/-- **Covariance of the mass radius under the LQG coordinate change.** -/
theorem massScale_lqgSimilarityField {γ : ℝ} (hγ : γ ≠ 0) {h : Field} (hh : h ∈ goodSet γ) {C : ℝ}
    (hC : 0 < C) (z u : ℂ) :
    massScale γ (lqgSimilarityField γ C z h) u = massScale γ h ((C : ℂ) * u + z) / C := by
  unfold massScale
  rw [areaMap_lqgSimilarityField hγ hh hC z, massRadius_map_similarity_center _ _ hC]

/-- **Covariance of the mass rooting**: rooting `h(C · + z) + Q log C` at `u` is rooting `h` at `C u + z`. -/
theorem massRoot_lqgSimilarityField {γ : ℝ} (hγ : γ ≠ 0) {h : Field} (hh : h ∈ goodSet γ) {C : ℝ}
    (hC : 0 < C) (z u : ℂ) (hpos : 0 < massScale γ h ((C : ℂ) * u + z)) :
    massRoot γ (lqgSimilarityField γ C z h) u = massRoot γ h ((C : ℂ) * u + z) := by
  have hs := massScale_lqgSimilarityField hγ hh hC z u
  have hpos' : 0 < massScale γ (lqgSimilarityField γ C z h) u := by
    rw [hs]
    exact div_pos hpos hC
  rw [massRoot_of_pos hpos', massRoot_of_pos hpos, hs, lqgSimilarityField_comp_center γ hC (div_pos hpos hC),
    mul_div_cancel₀ _ hC.ne']

end MatedCRT.ZeroConeLaw
