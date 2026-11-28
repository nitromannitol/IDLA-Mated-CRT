import MatedCRT.FirstPass.Derived.ZeroConeTailOfLemmaA1
import MatedCRT.FirstPass.Derived.ZeroConeAreaCoordinateChangeProof

/-!
# Mass of the unit disc of the rescaled zero cone against the total mass

Let `h` be the circle-average embedding of the `0`-quantum cone, `M h` the vague limit of its dyadic area
approximations, `b₀ > 0`, `R_{b₀}` the cone scale radius and `h_{b₀} = h(R_{b₀} ·) + Q log R_{b₀} - γ⁻¹ log b₀` the
rescaled field. The LQG coordinate change multiplies the area measure by `b₀⁻¹` and pulls it back along
`w ↦ R_{b₀} w`, so `M h_{b₀}(B_1(0)) = b₀⁻¹ M h(B_{R_{b₀}}(0)) ≤ b₀⁻¹ M h(ℂ)`.

Given that the law of `h_{b₀}` is the law of `h` (so that the vague limit `M` is also the area measure of `h_{b₀}`),
this gives, almost surely, `b₀ M h_{b₀}(B_1(0)) ≤ M h(ℂ)`
(`ae_ofReal_mul_measure_ball_le_univ`).
-/

set_option autoImplicit false

noncomputable section

namespace MatedCRT

open MeasureTheory ProbabilityTheory Set Filter Topology MatedCRTHarmonic MatedCRTHarmonic.MatedCRT
open scoped NNReal ENNReal

/-- **The unit-disc mass of the rescaled `0`-quantum cone is at most `b₀⁻¹` times the total mass of the cone.**
If the rescaled field `h_{b₀} = h(R_{b₀} ·) + Q log R_{b₀} - γ⁻¹ log b₀` of the circle-average embedding `h` of the
`0`-quantum cone has the law of `h`, then almost surely `b₀ · M h_{b₀}(B_1(0)) ≤ M h(ℂ)`, for every measurable choice
`M` of the vague limit of the dyadic area approximations. -/
theorem ae_ofReal_mul_measure_ball_le_univ {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) {Ω' : Type}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {X₀' : Ω' → Field}
    {b b' : ℝ≥0 → Ω' → ℝ} (hX : LQGMetric.IsWholePlaneGFF X₀' P') (hb : IsBrownianReal b P')
    (hb' : IsBrownianReal b' P')
    (hXbb : IndepFun X₀' (fun ω => ((fun t => b t ω), (fun t => b' t ω))) P')
    (hbb' : IndepFun (fun ω t => b t ω) (fun ω t => b' t ω) P') (M : Field → Measure ℂ)
    (hM : Measurable M)
    (hMv : ∀ᵐ h ∂P'.map (zeroConeFieldOf γ X₀' b b'), IsVagueLimitC (lqgAreaApprox γ h) (M h))
    {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hlaw : AEMeasurable (fun ω => coneRescaleField γ
        (coneScale γ 0 (fun t => b t ω) (fun t => b' t ω) b₀) b₀ (zeroConeFieldOf γ X₀' b b' ω)) P' ∧
      P'.map (fun ω => coneRescaleField γ
        (coneScale γ 0 (fun t => b t ω) (fun t => b' t ω) b₀) b₀ (zeroConeFieldOf γ X₀' b b' ω)) =
        P'.map (zeroConeFieldOf γ X₀' b b')) :
    ∀ᵐ ω ∂P', ENNReal.ofReal b₀ * M (coneRescaleField γ
        (coneScale γ 0 (fun t => b t ω) (fun t => b' t ω) b₀) b₀ (zeroConeFieldOf γ X₀' b b' ω))
        (Metric.ball 0 1) ≤ M (zeroConeFieldOf γ X₀' b b' ω) Set.univ := by
  have _ := hXbb
  have _ := hbb'
  have _ := hM
  have hQ : (0 : ℝ) < MatedCRTHarmonic.CellScaling.lqgQ γ := MatedCRTHarmonic.LQGCoord.lqgQ_pos hγ.1
  have hZm : AEMeasurable (zeroConeFieldOf γ X₀' b b') P' :=
    ConeAreaCovariance.aemeasurable_coneField_alpha hQ hX hb hb'
  have hgood : ∀ᵐ ω ∂P', zeroConeFieldOf γ X₀' b b' ω ∈ ConeAreaCovariance.goodSet γ :=
    ConeAreaCovariance.ae_coneField_mem_goodSet hγ.1 hγ.2 hQ hX hb hb'
  have h1 := ae_of_ae_map hZm hMv
  have h2 := ae_of_ae_map hlaw.1 (hlaw.2.symm ▸ hMv)
  filter_upwards [hgood, h1, h2] with ω hg hv1 hv2
  obtain ⟨hsr, μ, hμ⟩ := hg
  set Z := zeroConeFieldOf γ X₀' b b' ω with hZ
  set R := coneScale γ 0 (fun t => b t ω) (fun t => b' t ω) b₀ with hRdef
  have hR : 0 < R := Real.exp_pos _
  have hMZ : M Z = μ :=
    MatedCRTHarmonic.LQGCoord.isVagueLimitC_unique hv1
      (ConeAreaCovariance.isVagueLimitC_of_hasAreaLimitS hμ)
  have hγne : γ ≠ 0 := hγ.1.ne'
  have hexp : Real.exp (γ * -(γ⁻¹ * Real.log b₀)) = b₀⁻¹ := by
    have : γ * -(γ⁻¹ * Real.log b₀) = -Real.log b₀ := by field_simp
    rw [this, Real.exp_neg, Real.exp_log hb₀]
  have hfield : coneRescaleField γ R b₀ Z =
      LQGMetric.addConst (LQGMetric.affineComp R 0 Z)
        (MatedCRTHarmonic.CellScaling.lqgQ γ * Real.log R + -(γ⁻¹ * Real.log b₀)) := by
    simp only [coneRescaleField, MatedCRTHarmonic.MatedCRT.lqgQ, MatedCRTHarmonic.CellScaling.lqgQ,
      sub_eq_add_neg]
  have hMF : M (coneRescaleField γ R b₀ Z) =
      MatedCRTHarmonic.CellScaling.lqgArea γ (coneRescaleField γ R b₀ Z) :=
    (MatedCRTHarmonic.LQGCoord.lqgArea_eq_of_isVagueLimitC hv2).symm
  have happ := MatedCRTHarmonic.LQGCoord.lqgArea_affine_apply hγne
    (ConeAreaCovariance.hasScaleCircleAvgs_of_scaleRegular hsr) hμ hR 0
    (-(γ⁻¹ * Real.log b₀)) (Metric.ball 0 1)
  rw [← hfield, hexp, MatedCRTHarmonic.LQGCoord.lqgArea_eq_of_hasAreaLimitS hμ] at happ
  rw [hMF, happ, hMZ, ← mul_assoc, ← ENNReal.ofReal_mul hb₀.le, mul_inv_cancel₀ hb₀.ne',
    ENNReal.ofReal_one, one_mul]
  exact measure_mono (subset_univ _)

end MatedCRT
