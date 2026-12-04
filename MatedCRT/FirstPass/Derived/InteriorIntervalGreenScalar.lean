import MatedCRT.FirstPass.Derived.InteriorIntervalSubchart
import MatedCRT.FirstPass.Derived.InteriorIntervalMixedStart
import HarmonicBalls.Proofs.Potential.GreenBall
import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Green scalar of the interior experiment

The averaged disk Green function is a fixed Borel test of the observed area.
The chart identity identifies its values with the killed Green integral in the
physical subdomain.
-/

set_option autoImplicit false

open Filter MeasureTheory Metric ProbabilityTheory Set
open _root_.HarmonicBalls
open scoped ENNReal

namespace MatedCRT

/-- The disk Green function is Borel in its pole and evaluation point jointly. -/
theorem measurable_diskGreenKernel (r : ℝ) :
    Measurable fun q : ℂ × ℂ => greenFunction (ball 0 r) q.1 q.2 := by
  classical
  have hset : MeasurableSet {q : ℂ × ℂ | q.1 ∈ ball (0 : ℂ) r ∧ q.2 ∈ ball 0 r ∧ q.1 ≠ q.2} :=
    (isOpen_ball.measurableSet.preimage measurable_fst).inter
      ((isOpen_ball.measurableSet.preimage measurable_snd).inter
        (measurableSet_eq_fun measurable_fst measurable_snd).compl)
  have heq : (fun q : ℂ × ℂ => greenFunction (ball 0 r) q.1 q.2) =
      fun q => if q.1 ∈ ball (0 : ℂ) r ∧ q.2 ∈ ball 0 r ∧ q.1 ≠ q.2 then
        greenBall r q.1 q.2 else 0 := by
    funext q
    by_cases h : q.1 ∈ ball (0 : ℂ) r ∧ q.2 ∈ ball 0 r ∧ q.1 ≠ q.2
    · rw [ite_eq_left h, greenFunction_ball h.1 h.2.1 h.2.2]
    · simp only [greenFunction, h, ite_false]
  rw [heq]
  apply Measurable.ite hset _ measurable_const
  unfold greenBall
  have hconj : Measurable fun q : ℂ × ℂ => star q.1 :=
    Complex.continuous_conj.measurable.comp measurable_fst
  exact measurable_const.mul
    (((measurable_const.sub (hconj.mul measurable_snd)).norm.div
      (measurable_const.mul ((measurable_fst.sub measurable_snd).norm))).log)

/-- The average of twice the disk Green function against the starting-mark law
and against observed area in the disk. -/
noncomputable def interiorDiskGreenScalar (r : ℝ) (ρ : ProbabilityMeasure ℂ) (M : Measure ℂ) : ℝ≥0∞ :=
  ∫⁻ v, ∫⁻ w, ENNReal.ofReal (greenFunction (ball 0 r) w v * 2)
    ∂(ρ : Measure ℂ) ∂M

theorem measurable_interiorDiskGreenScalar (r : ℝ) (ρ : ProbabilityMeasure ℂ) :
    Measurable (interiorDiskGreenScalar r ρ) :=
  Measure.measurable_lintegral (((measurable_diskGreenKernel r).mul_const 2).ennreal_ofReal.lintegral_prod_left')

theorem interiorDiskGreenScalar_eq (r : ℝ) (ρ : ProbabilityMeasure ℂ) (M : Measure ℂ) [SFinite M] :
    interiorDiskGreenScalar r ρ M =
      ∫⁻ w, ∫⁻ v, ENNReal.ofReal (greenFunction (ball 0 r) w v * 2) ∂M ∂(ρ : Measure ℂ) :=
  (lintegral_lintegral_swap (f := fun w v => ENNReal.ofReal (greenFunction (ball 0 r) w v * 2))
    (((measurable_diskGreenKernel r).mul_const 2).ennreal_ofReal.aemeasurable)).symm

/-- At a starting mark in the unit disk, the Green integral against the
pushed-forward restricted area equals the physical killed Green integral. -/
theorem lintegral_diskGreenKernel_map_inverseChart {U : Set ℂ} {z x : ℂ}
    {ψ : C(ℂ, ℂ)} (hψ : IsInverseChart U z ψ) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hx : x ∈ U) (μ : Measure ℂ) :
    (∫⁻ v, ENNReal.ofReal (greenFunction (ball 0 1) (ψ x) v * 2) ∂((μ.restrict U).map ψ)) =
      ∫⁻ y, ENNReal.ofReal (greenFunction U x y * 2) ∂μ := by
  have hm : Measurable fun v : ℂ => ENNReal.ofReal (greenFunction (ball 0 1) (ψ x) v * 2) :=
    (((measurable_diskGreenKernel 1).comp (measurable_const.prodMk measurable_id)).mul_const 2).ennreal_ofReal
  rw [lintegral_map hm ψ.continuous.measurable]
  have hs : MeasurableSet U := hU.measurableSet
  have hcongr : (fun y => ENNReal.ofReal (greenFunction (ball 0 1) (ψ x) (ψ y) * 2)) =ᵐ[μ.restrict U]
      (fun y => ENNReal.ofReal (greenFunction U x y * 2)) := by
    filter_upwards [ae_restrict_mem hs] with y hy
    rw [greenFunction_chart hψ hU hUb hx hy]
  rw [lintegral_congr_ae hcongr, ← lintegral_indicator hs]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ U
  · rw [Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hy, greenFunction_of_notMem_right hy x, zero_mul, ENNReal.ofReal_zero]


/-- A positive amount of observed area in the disk gives a positive Green
scalar for any atomless starting law supported in the disk. -/
theorem interiorDiskGreenScalar_pos (r : ℝ) (ρ : ProbabilityMeasure ℂ) (M : Measure ℂ)
    [NullSingletonClass (ρ : Measure ℂ)] (hρ : ∀ᵐ w ∂(ρ : Measure ℂ), w ∈ ball (0 : ℂ) r)
    (hM : 0 < M (ball (0 : ℂ) r)) : 0 < interiorDiskGreenScalar r ρ M := by
  have hm := ((measurable_diskGreenKernel r).mul_const 2).ennreal_ofReal
  refine (lintegral_pos_iff_support hm.lintegral_prod_left').mpr (hM.trans_le (measure_mono ?_))
  intro v hv
  change (∫⁻ w, ENNReal.ofReal (greenFunction (ball 0 r) w v * 2) ∂(ρ : Measure ℂ)) ≠ 0
  intro hzero
  have hb := (lintegral_eq_zero_iff (hm.comp (measurable_id.prodMk measurable_const))).mp hzero
  have hne : ∀ᵐ w ∂(ρ : Measure ℂ), w ≠ v := by simp [ae_iff, measure_singleton]
  have hfalse : ∀ᵐ _ ∂(ρ : Measure ℂ), False := by
    filter_upwards [hb, hρ, hne] with w hw hwr hwne
    exact (ENNReal.ofReal_pos.mpr (mul_pos (greenFunction_ball_pos hwr hv hwne) zero_lt_two)).ne' hw
  exact hfalse.exists.elim fun _ h => h

/-- At each fixed mesh the two Green-scalar and lifetime observations are
independent, on the original probability space. -/
theorem indepFun_interiorGreenExitExperiments {𝒮 : SpaceFillingSLEModel}
    (hI : WindowInteriorIntervalInput 𝒮) (hDMS : DMS21IntrinsicPastFutureIndependence 𝒮)
    {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {Ω : Type} [MeasurableSpace Ω]
    (S : MatedCRTEnv Ω) (hS : S.IsValid 𝒮 γ)
    (η' : Ω → C(ℝ, ℂ)) (hη : Measurable η') (hηae : ∀ᵐ ω ∂S.P, ⇑(η' ω) = S.η ω)
    (H : Ω → LQGMetric.DistC) (hH : Measurable H)
    (hHae : ∀ᵐ ω ∂S.P, ∀ φ : LQGMetric.TestC, S.hC ω φ = H ω φ)
    {ε : ℝ} (hε : 0 < ε) (r speed : ℝ) (labels₁ labels₂ : Finset ℤ)
    (ρ : ProbabilityMeasure ℂ) :
    IndepFun (fun ω =>
      let C := interiorIntervalObs (-3) (-2) (-1) ε (η' ω) (S.mult ε ω)
      (interiorDiskGreenScalar r ρ C.visitMeasure, interiorMixedExitKernel ε r speed labels₁ ρ C))
      (fun ω =>
      let C := interiorIntervalObs 1 2 3 ε (η' ω) (S.mult ε ω)
      (interiorDiskGreenScalar r ρ C.visitMeasure, interiorMixedExitKernel ε r speed labels₂ ρ C)) S.P := by
  have hm : Measurable (fun q : Measure ℂ × Measure ℝ≥0∞ => (interiorDiskGreenScalar r ρ q.1, q.2)) :=
    ((measurable_interiorDiskGreenScalar r ρ).comp measurable_fst).prodMk measurable_snd
  exact (indepFun_interiorMixedExitExperiments hI hDMS hγ hγ2 S hS η' hη hηae H hH hHae hε
    r speed labels₁ labels₂ ρ).comp hm hm

end MatedCRT
