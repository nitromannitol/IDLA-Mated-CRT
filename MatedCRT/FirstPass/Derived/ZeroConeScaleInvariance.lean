import MatedCRT.FirstPass.Derived.ZeroConeTailOfLemmaA1
import LatticeProb.Bonanno.MatedCRTHarmonic.IGLaw.OConeZero
import LatticeProb.Bonanno.MatedCRTHarmonic.IGLaw.OConeScale

/-!
# Scale invariance of the `0`-quantum cone at its mass scales

Duplantier–Miller–Sheffield (arXiv:1409.7055, Proposition 4.13 (i)): for the circle-average embedding `h` of the
`0`-quantum cone and `b₀ ∈ ℝ`, the field `h_b = h(R_b ·) + Q log R_b − γ⁻¹ log b₀`, re-centred at the radius `R_b`
where the radial process `s ↦ h_{e^s}(0) + Q s` last hits the level `γ⁻¹ log b₀`, has the law of `h`.

The cone field splits into the lateral part of the whole-plane GFF and the radial function of the radial path `W`.
The re-centring replaces `W` by `radShift Q y W`, which has the law of `W`, and the lateral part by its dilation
by `R_b`, a function of `W`; the dilation preserves the law of the lateral part, which is independent of `W`.

## Main statement

* `map_coneRescaleField_zeroConeFieldOf`: both `h` and `h_b` are almost everywhere measurable and `h_b` has the law
  of `h`, for `h = zeroConeFieldOf γ X B B'`.
-/

set_option autoImplicit false

noncomputable section

namespace MatedCRT

open MeasureTheory ProbabilityTheory Set Filter Topology ReflectedGMS.GMS MatedCRTHarmonic
open MatedCRTHarmonic.MatedCRT MatedCRTHarmonic.GMS4b
open scoped NNReal ENNReal

/-- **Scale invariance of the `0`-quantum cone** (DMS Proposition 4.13 (i), `α = 0`): for a whole-plane GFF `X`
and independent standard Brownian motions `B, B'` independent of `X`, the re-centred field
`coneRescaleField γ R_b b₀ h = h(R_b ·) + Q log R_b − γ⁻¹ log b₀`, `R_b = coneScale γ 0 B B' b₀`, of the cone field
`h = zeroConeFieldOf γ X B B'` is almost everywhere measurable and has the law of `h`. -/
theorem map_coneRescaleField_zeroConeFieldOf {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Field} {B B' : ℝ≥0 → Ω → ℝ}
    (hX : LQGMetric.IsWholePlaneGFF X P) (hB : IsBrownianReal B P) (hB' : IsBrownianReal B' P)
    (hind : IndepFun X (fun ω => ((fun t => B t ω), (fun t => B' t ω))) P ∧
      IndepFun (fun ω t => B t ω) (fun ω t => B' t ω) P) (b₀ : ℝ) :
    AEMeasurable (fun ω => coneRescaleField γ (coneScale γ 0 (fun t => B t ω) (fun t => B' t ω) b₀) b₀
      (zeroConeFieldOf γ X B B' ω)) P ∧
    P.map (fun ω => coneRescaleField γ (coneScale γ 0 (fun t => B t ω) (fun t => B' t ω) b₀) b₀
      (zeroConeFieldOf γ X B B' ω)) = P.map (zeroConeFieldOf γ X B B') := by
  have _ := hγ2
  have hQ0 : (0 : ℝ) < CellScaling.lqgQ γ - 0 := by
    rw [sub_zero]; exact LQGCoord.lqgQ_pos hγ
  have hQpos : (0 : ℝ) < CellScaling.lqgQ γ := by linarith
  have hη : IndepFun (fun _ : Ω => ()) (fun ω => (X ω, ((fun t => B t ω), (fun t => B' t ω)))) P :=
    indepFun_const_left () _
  obtain ⟨W, hWm, hXW, -, hW⟩ := IGLaw.exists_radialPath_alpha (α := 0) hQ0 hB hB' hind.1 hη
  have hXm := hX.measurable
  set y : ℝ := γ⁻¹ * Real.log b₀ with hy
  have hBB' : IndepFun (QuantumZipper.pathOf B) (QuantumZipper.pathOf B') P := hind.2
  have hrad := IGLaw.map_radShift_coneRadial_alpha (α := 0) hQpos hB hB' hBB' hWm hW y
  have hQ : CellScaling.lqgQ γ = QuantumZipper.Qc γ := by dsimp [CellScaling.lqgQ, QuantumZipper.Qc]
  have hA : MoTPort.IsConeProcess (0 : ℝ) (QuantumZipper.Qc γ)
      (fun t ω => LQGCone.motConeRadial γ 0 (fun s => B s ω) (fun s => B' s ω) t) P :=
    LQGCone.isConeProcess_motConeRadial hB hB' hBB'
  have hli : ∀ᵐ ω ∂P, LocallyIntegrable (ConeScaling.radialOf (W ω)) volume := by
    filter_upwards [hW, MoTPort.ConeArea4.ae_locallyIntegrable_coneProfile hA] with ω hω hl
    refine hl.congr (Eventually.of_forall fun z => ?_)
    simp only [ConeScaling.radialOf, hω, LQGCone.coneRadial_eq_Q_add_motConeRadial, hQ]
  set hh : Ω → Field := fun ω => ConeScaling.fieldOf (CellScaling.lateralPart (X ω)) (W ω) with hhh
  set hb : Ω → Field := fun ω => ConeScaling.fieldOf
    (LQGMetric.affineComp (Real.exp (ConeScaling.lastLevel (CellScaling.lqgQ γ) y (W ω))) 0
      (CellScaling.lateralPart (X ω))) (ConeScaling.radShift (CellScaling.lqgQ γ) y (W ω)) with hhb
  have hhm : Measurable hh :=
    ConeScaling.measurable_fieldOf.comp ((ConeScaling.measurable_lateralPart.comp hXm).prodMk hWm)
  have hbm : Measurable hb := by
    refine ConeScaling.measurable_fieldOf.comp (Measurable.prodMk ?_
      ((ConeScaling.measurable_radShift _ _).comp hWm))
    exact MoTPort.ConeMeas.measurable_affineComp_joint.comp
      ((Real.measurable_exp.comp ((ConeScaling.measurable_lastLevel _ _).comp hWm)).prodMk
        (ConeScaling.measurable_lateralPart.comp hXm))
  have ehh : zeroConeFieldOf γ X B B' =ᵐ[P] hh := by
    filter_upwards [hW] with ω hω
    exact IGLaw.coneField_eq_fieldOf_alpha (b := fun t => B t ω)
        (b' := fun t => B' t ω) γ 0 (X ω) hω
  have ehb : (fun ω => coneRescaleField γ (coneScale γ 0 (fun t => B t ω) (fun t => B' t ω) b₀) b₀
      (zeroConeFieldOf γ X B B' ω)) =ᵐ[P] hb := by
    filter_upwards [hW, hli] with ω hω hl
    have e1 : coneScale γ 0 (fun t => B t ω) (fun t => B' t ω) b₀ =
        Real.exp (ConeScaling.lastLevel (CellScaling.lqgQ γ) y (W ω)) :=
      IGLaw.coneScale_eq_exp_lastLevel_alpha (b := fun t => B t ω)
        (b' := fun t => B' t ω) γ 0 b₀ hω
    have e2 : zeroConeFieldOf γ X B B' ω = ConeScaling.fieldOf (CellScaling.lateralPart (X ω)) (W ω) :=
      IGLaw.coneField_eq_fieldOf_alpha (b := fun t => B t ω)
        (b' := fun t => B' t ω) γ 0 (X ω) hω
    rw [e1, e2]
    exact ConeScaling.coneRescaleField_fieldOf γ b₀ _ hl
  refine ⟨hbm.aemeasurable.congr ehb.symm, ?_⟩
  rw [Measure.map_congr ehb, Measure.map_congr ehh]
  exact ConeScaling.map_fieldOf_shift_eq hX hWm hXW.symm hrad

end MatedCRT

end
