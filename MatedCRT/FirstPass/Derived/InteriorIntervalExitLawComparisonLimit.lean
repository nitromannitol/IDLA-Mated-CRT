import MatedCRT.FirstPass.Derived.InteriorIntervalExitLawComparisonGridExit
import MatedCRT.FirstPass.Derived.InteriorIntervalCrossing
import MatedCRT.FirstPass.Derived.InteriorIntervalSubdiskKernel
import MatedCRT.FirstPass.Derived.BG20FrozenWindowLawComparisonCrossing

/-!
# Crossing of the interior subdisc and convergence of the grid exit laws along admissible sequences

* `ae_interiorSubdisk_crossing_of_definesTimeChangedBM`: if a path law family defines a time-changed Brownian motion,
  almost every path from a point of the subdisc image `(Φ ∘ discToPlane) '' ball 0 r` of a normalized window chart
  leaves the closure of the subdisc no later than the subdisc.
* `tendsto_integral_interiorExit_of_admissible`: along good windows whose chart codes converge, and path laws
  converging to a law that crosses, the integrals of a bounded continuous test function against the grid exit laws
  of the subdiscs converge to the integral against the exit law of the limit subdisc.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Set Metric MarkovProcess
open scoped NNReal ENNReal BoundedContinuousFunction

namespace MatedCRT

/-- The set where the signed gap of a nonempty set is nonnegative is its closure. -/
theorem setOf_nonneg_signedGap_eq_closure {U : Set ℂ} (hU : U.Nonempty) :
    {z | 0 ≤ signedGap U z} = closure U := by
  refine Subset.antisymm (setOf_nonneg_signedGap_subset hU) fun z hz => ?_
  have h0 : infDist z (closure U) = 0 := infDist_zero_of_mem hz
  rw [mem_ofPred_eq, signedGap_apply, h0, sub_zero]
  exact infDist_nonneg

/-- **Crossing of the interior subdisc for a time-changed Brownian motion.** -/
theorem ae_interiorSubdisk_crossing_of_definesTimeChangedBM {P : PathLawFamily} (hP : DefinesTimeChangedBM P)
    {Φ : C(ℂ, ℂ)} {U : Set ℂ} (h : IsOpenDiscMap U (Φ ∘ discToPlane)) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {z : ℂ} (hz : z ∈ (Φ ∘ discToPlane) '' ball 0 r) :
    ∀ᵐ f ∂(P z : Measure (ContinuousPath ℂ)),
      ContinuousPath.exitTime (closure ((Φ ∘ discToPlane) '' ball 0 r)) f ≤
        ContinuousPath.exitTime ((Φ ∘ discToPlane) '' ball 0 r) f := by
  set V := (Φ ∘ discToPlane) '' ball 0 r with hV
  have hd := h.isDiscMap_subdisk hr hr1
  have hVopen : IsOpen V := hd.isOpen
  have hb : Bornology.IsBounded V := by
    rw [hV, ← hd.image_ball]
    exact ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hd.continuousOn).isBounded.subset
      (image_mono ball_subset_closedBall)
  have hVc : (Vᶜ).Nonempty := by
    rw [nonempty_compl]
    intro h'
    rw [h'] at hb
    exact NormedSpace.unbounded_univ ℂ ℂ hb
  have hVne : V.Nonempty := ⟨z, hz⟩
  set D := signedGap V with hD
  have hgap : gapDomain D = V := gapDomain_signedGap hVopen hVc
  have hnn : {w | 0 ≤ D w} = closure V := setOf_nonneg_signedGap_eq_closure hVne
  obtain ⟨Ω, _, Q, _, B, X, τ, hB, hX, hlaw, hae, hPz⟩ := hP z
  rw [hPz]
  have hset : MeasurableSet {f : ContinuousPath ℂ | ContinuousPath.exitTime (closure V) f ≤
      ContinuousPath.exitTime V f} := by
    have := FrozenPath.measurableSet_crossing D
    rwa [hgap, hnn] at this
  refine (ae_map_iff hX hset).2 ?_
  have hbm : ∀ᵐ b ∂(Q.map B), ContinuousPath.exitTime (closure V) b = ContinuousPath.exitTime V b := by
    rw [hlaw]
    exact (h.ae_exitTime_subdisk hr hr1 hz).mono fun _ hp => hp.1
  filter_upwards [hae, ae_of_ae_map hB hbm] with ω hω hbω
  obtain ⟨hc, hm, h0, hXB⟩ := hω
  have := FrozenPath.crossing_of_timeChange (D := D) hc hm h0 hXB (by rw [hgap, hnn]) (by rw [hgap]; exact hbω)
  rwa [hgap, hnn] at this

private theorem tendsto_inv_toNNReal {m : ℕ → ℝ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => (Real.toNNReal (m n))⁻¹) atTop (𝓝 0) := by
  rw [← NNReal.tendsto_coe]
  have h1 : Tendsto (fun n => (m n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hm
  refine h1.congr' ?_
  filter_upwards [hm.eventually_ge_atTop 0] with n hn
  rw [NNReal.coe_inv, Real.coe_toNNReal _ hn]

/-- The subdisc of a good window is a disc map for the extended code. -/
theorem isDiscMap_gapDomain_interiorSubdiskGap {a u b r : ℝ} (hr : 0 < r) (hr1 : r < 1) {η : C(ℝ, ℂ)}
    (hgood : interiorWindowGood a u b η) :
    IsDiscMap (gapDomain (interiorSubdiskGap a u b r hr hr1 η))
      (interiorSubdiskMap r hr hr1 (openWindowDiscCode a u b η)) := by
  rw [gapDomain_interiorSubdiskGap hgood hr hr1, ← openWindowDiscMap_image_ball_eq_interiorMarked]
  exact (isNormalizedOpenDiscMap_openWindowDiscMap hgood.1).isOpenDiscMap.isDiscMap_interiorSubdiskMap hr hr1

theorem measurable_interiorPathGridExit_gapDomain (d : ℝ≥0) (D : C(ℂ, ℝ)) :
    Measurable (interiorPathGridExit d (gapDomain D)) :=
  (measurable_interiorPathGridExit d).comp (measurable_const.prodMk measurable_id)

/-- **The grid exit laws of the subdiscs converge along admissible sequences.** -/
theorem tendsto_integral_interiorExit_of_admissible {a u b r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {ηlim : C(ℝ, ℂ)} (hgoodlim : interiorWindowGood a u b ηlim) {ηs : ℕ → C(ℝ, ℂ)}
    (hgoods : ∀ l, interiorWindowGood a u b (ηs l))
    (hΦ : Tendsto (fun l => openWindowDiscCode a u b (ηs l)) atTop (𝓝 (openWindowDiscCode a u b ηlim)))
    {m : ℕ → ℝ} (hm : Tendsto m atTop atTop) (hm0 : ∀ l, 0 < m l)
    {P : ProbabilityMeasure (ContinuousPath ℂ)} {Pₙ : ℕ → ProbabilityMeasure (ContinuousPath ℂ)}
    (hP : Tendsto Pₙ atTop (𝓝 P))
    (hcross : ∀ᵐ p ∂(P : Measure (ContinuousPath ℂ)),
      ContinuousPath.exitTime (closure ((openWindowDiscCode a u b ηlim ∘ discToPlane) '' ball 0 r)) p ≤
        ContinuousPath.exitTime ((openWindowDiscCode a u b ηlim ∘ discToPlane) '' ball 0 r) p)
    (g : ℝ≥0∞ →ᵇ ℝ) :
    Tendsto (fun l => ∫ t, g t ∂((Pₙ l : Measure (ContinuousPath ℂ)).map
        (interiorPathGridExit (Real.toNNReal (m l))⁻¹
          (gapDomain (interiorSubdiskGap a u b r hr hr1 (ηs l)))) : Measure ℝ≥0∞)) atTop
      (𝓝 (∫ t, g t ∂((P.map (ContinuousPath.exitTime
        ((openWindowDiscCode a u b ηlim ∘ discToPlane) '' ball 0 r)) : ProbabilityMeasure ℝ≥0∞) :
          Measure ℝ≥0∞))) := by
  have hφ : IsDiscMap ((openWindowDiscCode a u b ηlim ∘ discToPlane) '' ball 0 r)
      (interiorSubdiskMap r hr hr1 (openWindowDiscCode a u b ηlim)) :=
    (isNormalizedOpenDiscMap_openWindowDiscMap hgoodlim.1).isOpenDiscMap.isDiscMap_interiorSubdiskMap hr hr1
  have hf : ∀ᶠ l in atTop, IsDiscMap (gapDomain (interiorSubdiskGap a u b r hr hr1 (ηs l)))
      (interiorSubdiskMap r hr hr1 (openWindowDiscCode a u b (ηs l))) :=
    Eventually.of_forall fun l => isDiscMap_gapDomain_interiorSubdiskGap hr hr1 (hgoods l)
  have hchart : TendstoUniformlyOn (fun l => interiorSubdiskMap r hr hr1 (openWindowDiscCode a u b (ηs l)))
      (interiorSubdiskMap r hr hr1 (openWindowDiscCode a u b ηlim)) atTop (closedBall 0 1) :=
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
      (((continuous_interiorSubdiskMap r hr hr1).tendsto _).comp hΦ)) _ (isCompact_closedBall _ _)
  have hlaw := tendsto_interiorPathGridExitLaw_of_crossing (D := fun l => interiorSubdiskGap a u b r hr hr1 (ηs l))
    hφ hf hchart (d := fun l => (Real.toNNReal (m l))⁻¹)
    (fun l => inv_pos.2 (Real.toNNReal_pos.2 (hm0 l))) (tendsto_inv_toNNReal hm) hP hcross
  have hc := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlaw g
  have hrw : ∀ l, (((Pₙ l).map (interiorPathGridExit (Real.toNNReal (m l))⁻¹
      (gapDomain (interiorSubdiskGap a u b r hr hr1 (ηs l)))) : ProbabilityMeasure ℝ≥0∞) : Measure ℝ≥0∞) =
      (Pₙ l : Measure (ContinuousPath ℂ)).map (interiorPathGridExit (Real.toNNReal (m l))⁻¹
        (gapDomain (interiorSubdiskGap a u b r hr hr1 (ηs l)))) := fun l =>
    ProbabilityMeasure.toMeasure_map (Pₙ l)
  simp only [hrw] at hc
  exact hc

end MatedCRT
