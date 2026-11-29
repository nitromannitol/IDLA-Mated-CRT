import MatedCRT.FirstPass.Derived.ZeroConeLemmaA1Exterior
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawDefs

/-!
# Ball versions of the area and of the extension of a local distribution

For the law clause of Gwynne–Miller–Sheffield (arXiv:1705.11161, Lemma A.4): the constructions of the exterior
file, with the open ball `B_{k+3}(0)` in place of the exterior `{|w| > k}`.

## Main statements

* `localArea_restrictTo`: the area measure of a field of the good set, restricted to `B_{k+1}(0)`, is a measurable
  function (`localArea γ k`) of the restriction of the field to `B_{k+3}(0)`.
* `ballExtend`: the extension of a distribution on `B_{k+3}(0)` to the plane by the smooth cut-off `ballChi k`,
  a measurable function of the distribution, which agrees with the field on test functions supported in
  `{|w| ≤ k + 1}` (`ballExtend_restrictTo`).
* `restrictTo_similarity_ballExtend`, `measurable_ballFieldRestrict`: the change of coordinates of the extension of a
  restriction, restricted to a disc, agrees with the one of the field when the pulled-back disc lies in
  `{|w| ≤ k + 1}`, and is jointly measurable in the parameters and the distribution.

The decoder reads the dyadic circle averages at scales below `1` on `B_{k+1}(0)` from the restriction to `B_{k+3}(0)`,
cuts them off by a partition of unity of `B_{k+1}(0)` into continuous functions supported in balls, and decodes the
vague limits of the cut-off approximations by the measurable decoder `vagueLimitOrZero` of Lattice-Probability.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace MatedCRT.ZeroConeLaw

open MatedCRTHarmonic MatedCRTHarmonic.MatedCRT

/-! ### The partition of unity of the ball -/

/-- The partition of unity of the open ball `B_{k+1}(0)` into continuous functions `ballPOU k n`, `n ∈ ℕ`. -/
def ballPOU (k n : ℕ) (z : ℂ) : ℝ := annulusPOU (ball (0 : ℂ) ((k : ℝ) + 1)) n z

theorem ballPOU_nonneg (k n : ℕ) (z : ℂ) : 0 ≤ ballPOU k n z := annulusPOU_nonneg _ n z

theorem ballPOU_le_one (k n : ℕ) (z : ℂ) : ballPOU k n z ≤ 1 := annulusPOU_le_one _ n z

theorem continuous_ballPOU (k n : ℕ) : Continuous (ballPOU k n) := continuous_annulusPOU _ n

theorem ballPOU_of_notMem {k : ℕ} {z : ℂ} (hz : z ∉ ball (0 : ℂ) ((k : ℝ) + 1)) (n : ℕ) :
    ballPOU k n z = 0 := annulusPOU_of_notMem hz n

theorem tsum_ofReal_ballPOU (k : ℕ) (z : ℂ) :
    ∑' n, ENNReal.ofReal (ballPOU k n z) = (ball (0 : ℂ) ((k : ℝ) + 1)).indicator 1 z :=
  tsum_ofReal_annulusPOU isOpen_ball (isBounded_ball) z

/-! ### The decoded area approximations -/

/-- The dyadic version of the local circle process of a restriction to `B_{k+3}(0)`, jointly measurable in the
restriction and the centre. -/
def ballLocalCircle (k : ℕ) (T : LQGMetric.DistOn (ballOpen ((k : ℝ) + 3))) (ρ : ℝ) (z : ℂ) : ℝ :=
  LQGMetric.GMCIdent.dyVer
    (fun w S => GMS4c.localCircleProcess (ballOpen ((k : ℝ) + 3)) S ρ w) z T

theorem measurable_ballLocalCircle (k : ℕ) (ρ : ℝ) :
    Measurable fun p : LQGMetric.DistOn (ballOpen ((k : ℝ) + 3)) × ℂ => ballLocalCircle k p.1 ρ p.2 := by
  have hcoord : ∀ w, Measurable fun S : LQGMetric.DistOn (ballOpen ((k : ℝ) + 3)) =>
      GMS4c.localCircleProcess (ballOpen ((k : ℝ) + 3)) S ρ w := fun w =>
    (measurable_pi_apply w).comp
      ((measurable_pi_apply ρ).comp (GMS4c.measurable_localCircleProcess (ballOpen ((k : ℝ) + 3))))
  change Measurable ((fun p : ℂ × LQGMetric.DistOn (ballOpen ((k : ℝ) + 3)) =>
    LQGMetric.GMCIdent.dyVer
      (fun w S => GMS4c.localCircleProcess (ballOpen ((k : ℝ) + 3)) S ρ w) p.1 p.2) ∘ Prod.swap)
  exact (LQGMetric.GMCIdent.measurable_dyVer (m := inferInstance) hcoord).comp measurable_swap

/-- The dyadic version of the circle average of a restriction to `B_{k+3}(0)` is the circle average of the field, at
points of `B_{k+1}(0)` and radii below `1`, for a field with continuous circle averages. -/
theorem ballLocalCircle_restrictTo {k : ℕ} {h : LQGMetric.DistC} (hh : ConeAreaCovariance.ScaleRegular h)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) ((k : ℝ) + 1)) :
    ballLocalCircle k (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) h) ρ z =
      LQGMetric.circleAvg h ρ z := by
  have hz' : ‖z‖ < (k : ℝ) + 1 := by simpa using hz
  have hopen : IsOpen {w : ℂ | ‖w‖ + ρ < (k : ℝ) + 3} :=
    isOpen_lt (continuous_norm.add continuous_const) continuous_const
  have hcongr : ∀ w ∈ {w : ℂ | ‖w‖ + ρ < (k : ℝ) + 3},
      GMS4c.localCircleProcess (ballOpen ((k : ℝ) + 3)) (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) h) ρ w =
        LQGMetric.circleAvg h ρ w := by
    intro w hw
    have hball : closedBall w ρ ⊆ ((ballOpen ((k : ℝ) + 3) : TopologicalSpace.Opens ℂ) : Set ℂ) := by
      intro x hx
      rw [mem_closedBall, dist_eq_norm] at hx
      have h1 := norm_sub_norm_le x w
      change dist x 0 < (k : ℝ) + 3
      rw [dist_zero_right]
      have hw' : ‖w‖ + ρ < (k : ℝ) + 3 := hw
      linarith
    have := congrFun (congrFun (GMS4c.localCircleProcess_restrictTo (ballOpen ((k : ℝ) + 3)) h) ρ) w
    simpa [restrictCircles, hρ0, hball] using this
  have hcont : ContinuousAt (fun w => GMS4c.localCircleProcess (ballOpen ((k : ℝ) + 3))
      (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) h) ρ w) z := by
    have hc : ContinuousAt (fun w => LQGMetric.circleAvg h ρ w) z :=
      ((ConeAreaCovariance.continuousOn_circleAvg_of_scaleRegular hh).comp_continuous
        (f := fun w : ℂ => (ρ, w)) (continuous_const.prodMk continuous_id)
        (fun w => ⟨hρ0, mem_univ _⟩)).continuousAt
    refine hc.congr ?_
    filter_upwards [hopen.mem_nhds (show z ∈ {w : ℂ | ‖w‖ + ρ < (k : ℝ) + 3} by
      change ‖z‖ + ρ < (k : ℝ) + 3
      linarith)] with w hw
    exact (hcongr w hw).symm
  have ht : Tendsto (fun j : ℕ => GMS4c.localCircleProcess (ballOpen ((k : ℝ) + 3))
      (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) h) ρ (QuantumZipper.dyadicRoundC j z)) atTop
      (𝓝 (GMS4c.localCircleProcess (ballOpen ((k : ℝ) + 3))
        (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) h) ρ z)) :=
    hcont.tendsto.comp (QuantumZipper.RegClosure.tendsto_dyadicRoundC z)
  unfold ballLocalCircle LQGMetric.GMCIdent.dyVer
  rw [ht.limUnder_eq]
  exact hcongr z (by
    change ‖z‖ + ρ < (k : ℝ) + 3
    linarith)

/-- The density of the `n`-th cut-off local area approximation at the dyadic scale `2^{-j}`. -/
def ballDensity (γ : ℝ) (k n j : ℕ) (T : LQGMetric.DistOn (ballOpen ((k : ℝ) + 3))) (z : ℂ) : ℝ :=
  ballPOU k n z *
    (MatedCRTHarmonic.CellScaling.dyadicScale j ^ (γ ^ 2 / 2) *
      Real.exp (γ * ballLocalCircle k T (MatedCRTHarmonic.CellScaling.dyadicScale j) z))

theorem ballDensity_nonneg (γ : ℝ) (k n j : ℕ) (T : LQGMetric.DistOn (ballOpen ((k : ℝ) + 3))) (z : ℂ) :
    0 ≤ ballDensity γ k n j T z :=
  mul_nonneg (ballPOU_nonneg k n z) (mul_nonneg (Real.rpow_nonneg (by
    unfold MatedCRTHarmonic.CellScaling.dyadicScale; positivity) _) (Real.exp_pos _).le)

theorem measurable_ballDensity (γ : ℝ) (k n j : ℕ) :
    Measurable fun q : LQGMetric.DistOn (ballOpen ((k : ℝ) + 3)) × ℂ => ballDensity γ k n j q.1 q.2 :=
  ((continuous_ballPOU k n).measurable.comp measurable_snd).mul
    (measurable_const.mul (Real.measurable_exp.comp
      ((measurable_ballLocalCircle k (MatedCRTHarmonic.CellScaling.dyadicScale j)).const_mul γ)))

/-- The `n`-th cut-off local area approximation at the dyadic scale `2^{-j}`. -/
def ballApprox (γ : ℝ) (k n j : ℕ) (T : LQGMetric.DistOn (ballOpen ((k : ℝ) + 3))) : Measure ℂ :=
  volume.withDensity fun z => ENNReal.ofReal (ballDensity γ k n j T z)

open Classical in
/-- `ballApprox` when it has finite total mass, and zero otherwise. -/
def ballApproxFin (γ : ℝ) (k n j : ℕ) (T : LQGMetric.DistOn (ballOpen ((k : ℝ) + 3))) : Measure ℂ :=
  if ballApprox γ k n j T univ < ⊤ then ballApprox γ k n j T else 0

/-- The local area decoder: the sum over `n` of the decoded vague limits of the cut-off approximations. -/
def localArea (γ : ℝ) (k : ℕ) (T : LQGMetric.DistOn (ballOpen ((k : ℝ) + 3))) : Measure ℂ :=
  Measure.sum fun n => LatticeProb.VagueLimit.vagueLimitOrZero fun j => ballApproxFin γ k n j T

instance isFiniteMeasureOnCompacts_ballApproxFin (γ : ℝ) (k n j : ℕ)
    (T : LQGMetric.DistOn (ballOpen ((k : ℝ) + 3))) : IsFiniteMeasureOnCompacts (ballApproxFin γ k n j T) := by
  unfold ballApproxFin
  split_ifs with h
  · have : IsFiniteMeasure (ballApprox γ k n j T) := ⟨h⟩
    infer_instance
  · infer_instance

theorem measurable_mass_ballApprox (γ : ℝ) (k n j : ℕ) :
    Measurable fun T : LQGMetric.DistOn (ballOpen ((k : ℝ) + 3)) => ballApprox γ k n j T univ := by
  simp_rw [ballApprox, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact Measurable.lintegral_prod_right'
    (f := fun q : LQGMetric.DistOn (ballOpen ((k : ℝ) + 3)) × ℂ =>
      ENNReal.ofReal (ballDensity γ k n j q.1 q.2))
    (ENNReal.measurable_ofReal.comp (measurable_ballDensity γ k n j))

theorem measurable_integral_ballApproxFin (γ : ℝ) (k n j : ℕ) {f : ℂ → ℝ} (hf : Continuous f) :
    Measurable fun T : LQGMetric.DistOn (ballOpen ((k : ℝ) + 3)) => ∫ z, f z ∂(ballApproxFin γ k n j T) := by
  classical
  have e : (fun T : LQGMetric.DistOn (ballOpen ((k : ℝ) + 3)) => ∫ z, f z ∂(ballApproxFin γ k n j T)) =
      fun T => if ballApprox γ k n j T univ < ⊤ then ∫ z, f z ∂(ballApprox γ k n j T) else 0 := by
    funext T
    unfold ballApproxFin
    split_ifs <;> simp
  rw [e]
  refine Measurable.ite (measurableSet_lt (measurable_mass_ballApprox γ k n j) measurable_const) ?_
    measurable_const
  exact LatticeProb.LQG.measurable_integral_withDensity_ofReal_uncurry_param
    (d := fun T z => ballDensity γ k n j T z) (measurable_ballDensity γ k n j)
    (ballDensity_nonneg γ k n j) (f := fun _ z => f z) (hf.measurable.comp measurable_snd)

/-- **Measurability of the local area decoder.** -/
theorem measurable_localArea (γ : ℝ) (k : ℕ) : Measurable (localArea γ k) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp_rw [localArea, Measure.sum_apply _ hs]
  refine Measurable.tsum fun n => ?_
  have hm := LatticeProb.VagueLimit.measurable_vagueLimitOrZero
    (m := fun j T => ballApproxFin γ k n j T) (fun j T => inferInstance)
    (fun j f hf _ => measurable_integral_ballApproxFin γ k n j hf)
  exact (Measure.measurable_coe hs).comp hm

/-! ### Identification of the decoded measure -/

theorem withDensity_ballApprox {γ : ℝ} (k n j : ℕ) {h : LQGMetric.DistC}
    (hcirc : ∀ z ∈ ball (0 : ℂ) ((k : ℝ) + 1),
      ballLocalCircle k (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) h)
          (MatedCRTHarmonic.CellScaling.dyadicScale j) z =
        LQGMetric.circleAvg h (MatedCRTHarmonic.CellScaling.dyadicScale j) z) :
    ballApprox γ k n j (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) h) =
      (MatedCRTHarmonic.CellScaling.lqgAreaApprox γ h j).withDensity
        fun z => ENNReal.ofReal (ballPOU k n z) := by
  have hm : Measurable fun z : ℂ => ENNReal.ofReal (MatedCRTHarmonic.CellScaling.dyadicScale j ^ (γ ^ 2 / 2) *
      Real.exp (γ * LQGMetric.circleAvg h (MatedCRTHarmonic.CellScaling.dyadicScale j) z)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp
      ((LQGMetric.measurable_circleAvg.comp (f := fun z : ℂ =>
        (h, MatedCRTHarmonic.CellScaling.dyadicScale j, z))
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))).const_mul γ)))
  have hψ : Measurable fun z : ℂ => ENNReal.ofReal (ballPOU k n z) :=
    ENNReal.measurable_ofReal.comp (continuous_ballPOU k n).measurable
  unfold MatedCRTHarmonic.CellScaling.lqgAreaApprox
  rw [← withDensity_mul _ hm hψ]
  unfold ballApprox
  congr 1
  funext z
  simp only [Pi.mul_apply, ballDensity]
  by_cases hz : z ∈ ball (0 : ℂ) ((k : ℝ) + 1)
  · rw [hcirc z hz, ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by
      unfold MatedCRTHarmonic.CellScaling.dyadicScale; positivity) _) (Real.exp_pos _).le), mul_comm]
  · simp [ballPOU_of_notMem hz]

/-- The cut-off approximations of the restriction have finite total mass for large `j`. -/
theorem ballApprox_univ_lt_top {γ : ℝ} {k : ℕ} (n j : ℕ) {h : LQGMetric.DistC}
    (hh : ConeAreaCovariance.ScaleRegular h)
    (hE : ballApprox γ k n j (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) h) =
      (MatedCRTHarmonic.CellScaling.lqgAreaApprox γ h j).withDensity
        fun z => ENNReal.ofReal (ballPOU k n z)) :
    ballApprox γ k n j (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) h) univ < ⊤ := by
  rw [hE, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ z, ENNReal.ofReal (ballPOU k n z) ∂MatedCRTHarmonic.CellScaling.lqgAreaApprox γ h j
      ≤ ∫⁻ z, (closedBall (0 : ℂ) ((k : ℝ) + 1)).indicator (1 : ℂ → ℝ≥0∞) z
          ∂MatedCRTHarmonic.CellScaling.lqgAreaApprox γ h j := by
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ closedBall (0 : ℂ) ((k : ℝ) + 1)
        · simp only [Set.indicator_of_mem hz, Pi.one_apply]
          exact ENNReal.ofReal_le_one.2 (ballPOU_le_one k n z)
        · have hz' : z ∉ ball (0 : ℂ) ((k : ℝ) + 1) := fun hz'' => hz (ball_subset_closedBall hz'')
          simp [Set.indicator_of_notMem hz, ballPOU_of_notMem hz']
    _ = MatedCRTHarmonic.CellScaling.lqgAreaApprox γ h j (closedBall (0 : ℂ) ((k : ℝ) + 1)) :=
        lintegral_indicator_one measurableSet_closedBall
    _ < ⊤ := lqgAreaApprox_closedBall_lt_top hh j _

/-- **The decoded local measure.** For a field with continuous circle averages whose dyadic area approximations
converge vaguely to `μ`, the local decoder applied to the restriction to `B_{k+3}(0)` is `μ` restricted to
`B_{k+1}(0)`. -/
theorem localArea_eq {γ : ℝ} {k : ℕ} {h : LQGMetric.DistC} (hh : ConeAreaCovariance.ScaleRegular h)
    {μ : Measure ℂ}
    (hμ : MatedCRTHarmonic.CellScaling.IsVagueLimitC (MatedCRTHarmonic.CellScaling.lqgAreaApprox γ h) μ) :
    localArea γ k (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) h) =
      μ.restrict (ball (0 : ℂ) ((k : ℝ) + 1)) := by
  classical
  set W : Set ℂ := ball (0 : ℂ) ((k : ℝ) + 1) with hW
  have hWo : IsOpen W := isOpen_ball
  have hsmall : ∀ᶠ j : ℕ in atTop, MatedCRTHarmonic.CellScaling.dyadicScale j < 1 :=
    ((tendsto_nhdsWithin_iff.1 MatedCRTHarmonic.LQGCoord.tendsto_dyadicScale).1).eventually
      (gt_mem_nhds one_pos)
  have hcirc : ∀ᶠ j : ℕ in atTop, ∀ z ∈ W,
      ballLocalCircle k (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) h)
          (MatedCRTHarmonic.CellScaling.dyadicScale j) z =
        LQGMetric.circleAvg h (MatedCRTHarmonic.CellScaling.dyadicScale j) z := by
    filter_upwards [hsmall] with j hj z hz
    have hpos : 0 < MatedCRTHarmonic.CellScaling.dyadicScale j := by
      unfold MatedCRTHarmonic.CellScaling.dyadicScale
      positivity
    exact ballLocalCircle_restrictTo hh hpos hj hz
  have step : ∀ n, LatticeProb.VagueLimit.vagueLimitOrZero
      (fun j => ballApproxFin γ k n j (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) h)) =
        μ.withDensity fun z => ENNReal.ofReal (ballPOU k n z) := by
    intro n
    have hlim := isVagueLimitC_withDensity hμ (continuous_ballPOU k n) (ballPOU_nonneg k n)
      (ballPOU_le_one k n)
    have hev : ∀ᶠ j : ℕ in atTop,
        ballApproxFin γ k n j (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) h) =
          (MatedCRTHarmonic.CellScaling.lqgAreaApprox γ h j).withDensity
            fun z => ENNReal.ofReal (ballPOU k n z) := by
      filter_upwards [hcirc] with j hc
      have hE := withDensity_ballApprox (γ := γ) k n j hc
      have hlt := ballApprox_univ_lt_top (γ := γ) (k := k) n j hh hE
      simp only [ballApproxFin, hlt, ↓reduceIte]
      exact hE
    have hlim' : MatedCRTHarmonic.MatedCRT.IsVagueLimitC
        (fun j => ballApproxFin γ k n j (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) h))
        (μ.withDensity fun z => ENNReal.ofReal (ballPOU k n z)) := by
      refine ⟨hlim.1, fun g hg hgc => (hlim.2 g hg hgc).congr' ?_⟩
      filter_upwards [hev] with j hj
      rw [hj]
    have hex : ∃ ν, LatticeProb.VagueLimit.IsVagueLimit
        (fun j => ballApproxFin γ k n j (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) h)) ν :=
      ⟨_, hlim'⟩
    have h2 := LatticeProb.VagueLimit.isVagueLimit_vagueLimitOrZero hex
    have : IsFiniteMeasureOnCompacts (LatticeProb.VagueLimit.vagueLimitOrZero
        (fun j => ballApproxFin γ k n j (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) h))) := inferInstance
    have : IsFiniteMeasureOnCompacts (μ.withDensity fun z => ENNReal.ofReal (ballPOU k n z)) :=
      ⟨hlim'.1⟩
    refine Measure.ext_of_integral_eq_on_compactlySupported fun g => ?_
    exact tendsto_nhds_unique (h2.2 g g.continuous g.hasCompactSupport)
      (hlim'.2 g g.continuous g.hasCompactSupport)
  unfold localArea
  simp_rw [step]
  rw [← withDensity_tsum (μ := μ) (f := fun n z => ENNReal.ofReal (ballPOU k n z))
    (fun n => ENNReal.measurable_ofReal.comp (continuous_ballPOU k n).measurable)]
  have : (∑' n, fun z => ENNReal.ofReal (ballPOU k n z)) = W.indicator 1 := by
    funext z
    rw [ENNReal.tsum_apply]
    exact tsum_ofReal_ballPOU k z
  rw [this, withDensity_indicator_one hWo.measurableSet]

/-- **Locality of the area on a ball** (area locality). The area measure of a field of the good set, restricted to
`B_{k+1}(0)`, is the measurable function `localArea γ k` of the restriction of the field to `B_{k+3}(0)`. -/
theorem localArea_restrictTo {γ : ℝ} (hγ : γ ≠ 0) {k : ℕ} {h : LQGMetric.DistC}
    (hh : h ∈ ConeAreaCovariance.goodSet γ) :
    localArea γ k (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) h) =
      (ConeAreaCovariance.areaMap γ h).restrict (ball (0 : ℂ) ((k : ℝ) + 1)) :=
  localArea_eq hh.1 (ConeAreaCovariance.areaMap_spec hγ hh).1

/-! ### The extension of a local distribution by a cut-off -/

section Cutoff

open scoped Distributions

/-- The smooth bump equal to `1` on `|w| ≤ k + 1` and to `0` on `|w| ≥ k + 2`. -/
def ballBump (k : ℕ) : ContDiffBump (0 : ℂ) :=
  ⟨(k : ℝ) + 1, (k : ℝ) + 2, by positivity, by linarith⟩

/-- The smooth cut-off function of the bump `ballBump k`. -/
def ballChi (k : ℕ) (w : ℂ) : ℝ := ballBump k w

theorem contDiff_ballChi (k : ℕ) {n : ℕ∞} : ContDiff ℝ n (ballChi k) :=
  (ballBump k).contDiff

theorem ballChi_of_le {k : ℕ} {w : ℂ} (hw : ‖w‖ ≤ (k : ℝ) + 1) : ballChi k w = 1 :=
  (ballBump k).one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hw)

theorem ballChi_of_ge {k : ℕ} {w : ℂ} (hw : (k : ℝ) + 2 ≤ ‖w‖) : ballChi k w = 0 :=
  (ballBump k).zero_of_le_dist (by rw [dist_zero_right]; exact hw)

theorem tsupport_ballChi_subset (k : ℕ) : tsupport (ballChi k) ⊆ {w : ℂ | ‖w‖ ≤ (k : ℝ) + 2} := by
  refine closure_minimal (fun w hw => ?_) (isClosed_le continuous_norm continuous_const)
  by_contra hlt
  exact hw (ballChi_of_ge (not_le.1 hlt).le)

theorem tsupport_ballChi_subset_ball (k : ℕ) :
    tsupport (ballChi k) ⊆ ((ballOpen ((k : ℝ) + 3) : TopologicalSpace.Opens ℂ) : Set ℂ) := fun w hw => by
  have := tsupport_ballChi_subset k hw
  change dist w 0 < (k : ℝ) + 3
  rw [dist_zero_right]
  have h2 : ‖w‖ ≤ (k : ℝ) + 2 := this
  linarith

/-- The product of a test function with the cut-off `ballChi k`, a test function on `B_{k+3}(0)`. -/
def ballCutFun (k : ℕ) (φ : LQGMetric.TestC) : LQGMetric.TestOn (ballOpen ((k : ℝ) + 3)) :=
  ⟨fun w => φ w * ballChi k w, φ.contDiff.mul (contDiff_ballChi k), φ.hasCompactSupport.mul_right,
    tsupport_mul_subset_right.trans (tsupport_ballChi_subset_ball k)⟩

/-- The compact set `K ∩ tsupport (ballChi k)`. -/
def ballK (k : ℕ) (K : TopologicalSpace.Compacts ℂ) : TopologicalSpace.Compacts ℂ :=
  ⟨(K : Set ℂ) ∩ tsupport (ballChi k), K.isCompact.inter_right (isClosed_tsupport _)⟩

theorem ballK_subset (k : ℕ) (K : TopologicalSpace.Compacts ℂ) :
    ((ballK k K : TopologicalSpace.Compacts ℂ) : Set ℂ) ⊆
      ((ballOpen ((k : ℝ) + 3) : TopologicalSpace.Opens ℂ) : Set ℂ) :=
  fun _ hw => tsupport_ballChi_subset_ball k hw.2

/-- Multiplication by the cut-off, from test functions supported in `K` to test functions supported in
`K ∩ tsupport (ballChi k)` (the Leibniz estimate of `ContDiffMapSupportedIn.bilinLeftCLM`). -/
noncomputable def ballCutLM (k : ℕ) (K : TopologicalSpace.Compacts ℂ) :
    𝓓_{K}(ℂ, ℝ) →L[ℝ] 𝓓_{ballK k K}(ℂ, ℝ) :=
  ContDiffMapSupportedIn.mkCLM ℝ (fun f w => f w * ballChi k w)
    (fun f g x => by simp [add_mul]) (fun c f x => by simp [mul_assoc])
    (fun f => f.contDiff.mul (contDiff_ballChi k))
    (fun f w hw => by
      by_cases hwK : w ∈ (K : Set ℂ)
      · have hw' : w ∉ tsupport (ballChi k) := fun h => hw ⟨hwK, h⟩
        simp [image_eq_zero_of_notMem_tsupport hw']
      · simp [f.zero_on_compl hwK])
    (fun i _ => by
      have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ballChi k) := contDiff_ballChi k
      have hcont : Continuous fun x ↦ (Finset.range (i + 1)).sup' Finset.nonempty_range_add_one
          (fun j ↦ ‖iteratedFDeriv ℝ j (ballChi k) x‖) :=
        Continuous.finset_sup'_apply Finset.nonempty_range_add_one fun j _ =>
          (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
      obtain ⟨C₀, hC₀⟩ := K.isCompact.exists_bound_of_continuousOn hcont.continuousOn
      have hgC₀ : ∀ j ≤ i, ∀ x ∈ (K : Set ℂ), ‖iteratedFDeriv ℝ j (ballChi k) x‖ ≤ ‖C₀‖ :=
        fun j hj x hx ↦ (Finset.le_sup' _ (Finset.mem_range_succ_iff.2 hj)).trans
          ((Real.le_norm_self _).trans ((hC₀ x hx).trans (Real.le_norm_self C₀)))
      refine ⟨Finset.Iic i, ‖ContinuousLinearMap.mul ℝ ℝ‖ * 2 ^ i * ‖C₀‖, by positivity,
        fun φ x hx ↦ ?_⟩
      calc ‖iteratedFDeriv ℝ i (fun y ↦ ContinuousLinearMap.mul ℝ ℝ (φ y) (ballChi k y)) x‖
          ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ * ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
              ‖iteratedFDeriv ℝ j φ x‖ * ‖iteratedFDeriv ℝ (i - j) (ballChi k) x‖ := by
            simpa using (ContinuousLinearMap.mul ℝ ℝ).norm_iteratedFDeriv_le_of_bilinear
              φ.contDiff hg x (by exact_mod_cast le_top)
        _ ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ * ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
              ((Finset.Iic i).sup fun m ↦ N[ℝ]_{K, ⊤, m}) φ * ‖C₀‖ := by
            gcongr with j hj
            · exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ).trans
                (Seminorm.le_finset_sup_apply (Finset.mem_Iic.2 (Finset.mem_range_succ_iff.mp hj)))
            · exact hgC₀ (i - j) (Nat.sub_le i j) x hx.1
        _ = ‖ContinuousLinearMap.mul ℝ ℝ‖ * 2 ^ i * ‖C₀‖ *
              ((Finset.Iic i).sup fun m ↦ N[ℝ]_{K, ⊤, m}) φ := by
            simp_rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
            push_cast
            ring)

/-- **The cut-off**: `φ ↦ φ · ballChi k`, a continuous linear map from test functions on the plane to test
functions on `B_{k+3}(0)`. -/
noncomputable def ballCutCLM (k : ℕ) :
    LQGMetric.TestC →L[ℝ] LQGMetric.TestOn (ballOpen ((k : ℝ) + 3)) :=
  TestFunction.limitCLM ℝ (ballCutFun k)
    (fun K _ => TestFunction.ofSupportedInCLM ℝ (ballK_subset k K) ∘L ballCutLM k K)
    (fun _ _ _ => TestFunction.ext fun _ => rfl)

theorem ballCutCLM_apply (k : ℕ) (φ : LQGMetric.TestC) (w : ℂ) :
    ballCutCLM k φ w = φ w * ballChi k w := by
  simp [ballCutCLM, ballCutFun]

/-- The extension of a distribution on `B_{k+3}(0)` to the plane: `φ ↦ T(φ · ballChi k)`. -/
def ballExtend (k : ℕ) (T : LQGMetric.DistOn (ballOpen ((k : ℝ) + 3))) : LQGMetric.DistC :=
  T.comp (ballCutCLM k)

theorem ballExtend_apply (k : ℕ) (T : LQGMetric.DistOn (ballOpen ((k : ℝ) + 3))) (φ : LQGMetric.TestC) :
    ballExtend k T φ = T (ballCutCLM k φ) := rfl

theorem measurable_ballExtend (k : ℕ) : Measurable (ballExtend k) :=
  LQGMetric.measurable_distOn_iff.2 fun φ => LQGMetric.measurable_distOn_apply (ballCutCLM k φ)

/-- The extension of the restriction of a field agrees with the field on test functions supported in
`{|w| ≤ k + 1}`. -/
theorem ballExtend_restrictTo (k : ℕ) (h : LQGMetric.DistC) {ψ : LQGMetric.TestC}
    (hψ : ∀ w, ψ w ≠ 0 → ‖w‖ ≤ (k : ℝ) + 1) :
    ballExtend k (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) h) ψ = h ψ := by
  have hmono : (TestFunction.monoCLM ℝ (ballCutCLM k ψ) : LQGMetric.TestC) = ψ := by
    refine TestFunction.ext fun w => ?_
    have h1 : ((TestFunction.monoCLM ℝ (ballCutCLM k ψ) : LQGMetric.TestC) : ℂ → ℝ) w =
        ballCutCLM k ψ w := by simp
    rw [h1, ballCutCLM_apply]
    by_cases hw : ψ w = 0
    · rw [hw, zero_mul]
    · rw [ballChi_of_le (hψ w hw), mul_one]
  change h (TestFunction.monoCLM ℝ (ballCutCLM k ψ)) = h ψ
  rw [hmono]

end Cutoff

/-- **The change of coordinates of the extension of a restriction, restricted to a disc**: for `B_{rC}(z)` in
`{|w| ≤ k + 1}` it is the restriction to the disc `B_r(0)` of the change of coordinates of the field. -/
theorem restrictTo_similarity_ballExtend (γ : ℝ) (k : ℕ) (r : ℝ) (h : LQGMetric.DistC) {C : ℝ} (hC : 0 < C)
    {z : ℂ} (hz : ‖z‖ + r * C ≤ (k : ℝ) + 1) :
    LQGMetric.restrictTo (ballOpen r)
        (lqgSimilarityField γ C z (ballExtend k (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) h))) =
      LQGMetric.restrictTo (ballOpen r) (lqgSimilarityField γ C z h) := by
  refine DFunLike.ext _ _ fun φ => ?_
  have hψ : ∀ w, LQGMetric.testAffinePull C z (TestFunction.monoCLM ℝ φ) w ≠ 0 →
      ‖w‖ ≤ (k : ℝ) + 1 := by
    intro w hw
    rw [LQGMetric.testAffinePull_apply C z hC.ne'] at hw
    have hmem : (w - z) / (C : ℂ) ∈ tsupport (φ : ℂ → ℝ) := subset_tsupport _ (by simpa using hw)
    have hlt : ‖(w - z) / (C : ℂ)‖ < r := by
      have := φ.tsupport_subset hmem
      simpa [ballOpen] using this
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC, div_lt_iff₀ hC] at hlt
    have h1 := norm_sub_norm_le w z
    linarith
  change LQGMetric.addConst (LQGMetric.affineComp C z
      (ballExtend k (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) h)))
        (MatedCRTHarmonic.MatedCRT.lqgQ γ * Real.log C) (TestFunction.monoCLM ℝ φ) =
    LQGMetric.addConst (LQGMetric.affineComp C z h) (MatedCRTHarmonic.MatedCRT.lqgQ γ * Real.log C)
      (TestFunction.monoCLM ℝ φ)
  rw [LQGMetric.GFFInv.addConst_apply, LQGMetric.GFFInv.addConst_apply,
    LQGMetric.GFFInv.affineComp_apply, LQGMetric.GFFInv.affineComp_apply, ballExtend_restrictTo k h hψ]

/-- The change of coordinates of the extension of a local distribution, restricted to the disc `B_r(0)`, is jointly
measurable in the parameters and the distribution. -/
theorem measurable_ballFieldRestrict (γ : ℝ) (k : ℕ) (r : ℝ) :
    Measurable fun p : (ℝ × ℂ) × LQGMetric.DistOn (ballOpen ((k : ℝ) + 3)) =>
      LQGMetric.restrictTo (ballOpen r) (lqgSimilarityAction γ p.1 (ballExtend k p.2)) :=
  (LQGMetric.measurable_restrictTo _).comp ((measurable_lqgSimilarityAction γ).comp
    (measurable_fst.prodMk ((measurable_ballExtend k).comp measurable_snd)))

end MatedCRT.ZeroConeLaw
