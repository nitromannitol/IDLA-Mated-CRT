import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawCertBase
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawLocal
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawDefs

/-!
# The mass rooting at the origin is local with high probability

For the law clause of Gwynne–Miller–Sheffield (arXiv:1705.11161, Lemma A.4): the mass rooting at the origin, seen in
a ball `B_r(0)`, is a function of the restriction of the field to the larger ball `B_{k+3}(0)` with high
probability, so its laws converge in total variation as soon as the laws of these restrictions do.

## Main statements

* `ZeroConeLaw.rootObs_eq_rootObsLoc`: on the good set, when the local mass radius is positive and
  `(r + 1)` times it is below `k + 1`, the mass rooting restricted to `B_r(0)` is a measurable function
  `rootObsLoc γ r k` of the restriction of the field to `B_{k+3}(0)`.
* `ZeroConeLaw.restrictTo_mem_rootObsSet`: a field with positive mass radius at the origin satisfies this condition
  for all large `k`.
* `ZeroConeLaw.tendsto_tvDist_map_rootObs`: if the laws of the restrictions to `B_{k+3}(0)` converge in total
  variation for every `k`, so do the laws of the mass rooting at the origin restricted to `B_r(0)`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace MatedCRT.ZeroConeLaw

open MatedCRTHarmonic MatedCRTHarmonic.MatedCRT

/-- The mass rooting at the origin, restricted to `B_r(0)`. -/
def rootObs (γ r : ℝ) (g : Field) : LQGMetric.DistOn (ballOpen r) :=
  LQGMetric.restrictTo (ballOpen r) (massRoot γ g 0)

/-- The local mass radius at the origin: the mass radius of the local area decoder of a distribution on
`B_{k+3}(0)`. -/
def rootRad (γ : ℝ) (k : ℕ) (T : LQGMetric.DistOn (ballOpen ((k : ℝ) + 3))) : ℝ :=
  ZeroConeRoot.massRadius (localArea γ k T) 1 0

/-- The local version of the mass rooting at the origin, restricted to `B_r(0)`: the change of coordinates by the
local mass radius of the extension of a distribution on `B_{k+3}(0)`. -/
def rootObsLoc (γ r : ℝ) (k : ℕ) (T : LQGMetric.DistOn (ballOpen ((k : ℝ) + 3))) :
    LQGMetric.DistOn (ballOpen r) :=
  LQGMetric.restrictTo (ballOpen r) (lqgSimilarityAction γ (rootRad γ k T, 0) (ballExtend k T))

/-- The distributions on `B_{k+3}(0)` whose local mass radius is positive and whose pulled-back disc `B_r(0)` lies
in `{|w| < k + 1}`. -/
def rootObsSet (γ r : ℝ) (k : ℕ) : Set (LQGMetric.DistOn (ballOpen ((k : ℝ) + 3))) :=
  {T | 0 < rootRad γ k T ∧ (r + 1) * rootRad γ k T < (k : ℝ) + 1}

/-- The local mass radius is measurable in the distribution. -/
theorem measurable_rootRad (γ : ℝ) (k : ℕ) : Measurable (rootRad γ k) := by
  have h := (ZeroConeRoot.measurable_massRadius 1).comp
    (f := fun T : LQGMetric.DistOn (ballOpen ((k : ℝ) + 3)) => (localArea γ k T, (0 : ℂ)))
    ((measurable_localArea γ k).prodMk measurable_const)
  simp only [Function.comp_def] at h
  exact h

/-- The restricted mass rooting at the origin is measurable in the field. -/
theorem measurable_rootObs (γ r : ℝ) : Measurable (rootObs γ r) := by
  have h := (measurable_massRoot γ).comp (f := fun g : Field => (g, (0 : ℂ)))
    (measurable_id.prodMk measurable_const)
  simp only [Function.comp_def] at h
  exact (LQGMetric.measurable_restrictTo (ballOpen r)).comp h

/-- The local version of the mass rooting is measurable in the distribution. -/
theorem measurable_rootObsLoc (γ r : ℝ) (k : ℕ) : Measurable (rootObsLoc γ r k) := by
  have h := (measurable_ballFieldRestrict γ k r).comp
    (f := fun T : LQGMetric.DistOn (ballOpen ((k : ℝ) + 3)) => ((rootRad γ k T, (0 : ℂ)), T))
    (((measurable_rootRad γ k).prodMk measurable_const).prodMk measurable_id)
  simp only [Function.comp_def] at h
  exact h

/-- The set `rootObsSet γ r k` is measurable. -/
theorem measurableSet_rootObsSet (γ r : ℝ) (k : ℕ) : MeasurableSet (rootObsSet γ r k) :=
  (measurableSet_lt measurable_const (measurable_rootRad γ k)).inter
    (measurableSet_lt (measurable_const.mul (measurable_rootRad γ k)) measurable_const)

/-- On the good set, the local mass radius of the restriction is the mass radius at the origin. -/
theorem rootRad_restrictTo {γ r : ℝ} (hγ : γ ≠ 0) (hr : 0 ≤ r) {k : ℕ} {g : Field}
    (hg : g ∈ ConeAreaCovariance.goodSet γ)
    (hS : LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) g ∈ rootObsSet γ r k) :
    rootRad γ k (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) g) = massScale γ g 0 := by
  obtain ⟨hpos, hlt⟩ := hS
  have hrad : rootRad γ k (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) g) =
      ZeroConeRoot.massRadius ((ConeAreaCovariance.areaMap γ g).restrict (ball (0 : ℂ) ((k : ℝ) + 1))) 1 0 := by
    unfold rootRad
    rw [localArea_restrictTo hγ hg]
  rw [hrad] at hpos hlt ⊢
  have hlt' : ZeroConeRoot.massRadius ((ConeAreaCovariance.areaMap γ g).restrict (ball (0 : ℂ) ((k : ℝ) + 1)))
      1 0 < (k : ℝ) + 1 := by
    refine lt_of_le_of_lt ?_ hlt
    exact le_mul_of_one_le_left hpos.le (by linarith)
  exact (massRadius_eq_massRadius_restrict (subset_refl _) hpos hlt').symm

/-- **The mass rooting is local on the good set.** -/
theorem rootObs_eq_rootObsLoc {γ : ℝ} (hγ : γ ≠ 0) {r : ℝ} (hr : 0 ≤ r) {k : ℕ} {g : Field}
    (hg : g ∈ ConeAreaCovariance.goodSet γ)
    (hS : LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) g ∈ rootObsSet γ r k) :
    rootObs γ r g = rootObsLoc γ r k (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) g) := by
  have hrad := rootRad_restrictTo hγ hr hg hS
  have hpos : 0 < rootRad γ k (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) g) := hS.1
  have hlt : (r + 1) * rootRad γ k (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) g) < (k : ℝ) + 1 := hS.2
  have hmpos : 0 < massScale γ g 0 := hrad ▸ hpos
  unfold rootObs rootObsLoc
  have hact : lqgSimilarityAction γ
      (rootRad γ k (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) g), (0 : ℂ))
      (ballExtend k (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) g)) =
      lqgSimilarityField γ (rootRad γ k (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) g)) 0
        (ballExtend k (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) g)) :=
    lqgSimilarityAction_of_pos γ (t := (rootRad γ k (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) g), (0 : ℂ)))
      hpos _
  rw [massRoot_of_pos hmpos, hact, hrad]
  symm
  refine restrictTo_similarity_ballExtend γ k r g hmpos ?_
  rw [norm_zero, zero_add]
  rw [hrad] at hlt
  nlinarith

/-- **A field with positive mass radius at the origin lies in the local set for all large `k`** (the pointwise
condition). -/
theorem restrictTo_mem_rootObsSet {γ : ℝ} (hγ : γ ≠ 0) {r : ℝ} (hr : 0 ≤ r) {k : ℕ} {g : Field}
    (hg : g ∈ ConeAreaCovariance.goodSet γ) (hc : 0 < massScale γ g 0)
    (hk : (r + 1) * massScale γ g 0 < (k : ℝ) + 1) :
    LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) g ∈ rootObsSet γ r k := by
  have hlt : ZeroConeRoot.massRadius (ConeAreaCovariance.areaMap γ g) 1 0 < (k : ℝ) + 1 := by
    refine lt_of_le_of_lt ?_ hk
    exact le_mul_of_one_le_left hc.le (by linarith)
  have hrad : rootRad γ k (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) g) = massScale γ g 0 := by
    unfold rootRad
    rw [localArea_restrictTo hγ hg]
    exact massRadius_restrict_eq (subset_refl _) hlt
  refine ⟨?_, ?_⟩
  · rw [hrad]; exact hc
  · rw [hrad]; exact hk

/-- **Total variation of the mass rooting at the origin.** If the laws of the restrictions of the fields to
`B_{k+3}(0)` converge in total variation for every `k`, the laws of the mass rooting at the origin restricted to
`B_r(0)` converge in total variation. -/
theorem tendsto_tvDist_map_rootObs {γ : ℝ} (hγ : γ ≠ 0) {r : ℝ} (hr : 0 ≤ r) {ι : Type*} {l : Filter ι}
    {μ : ι → Measure Field} [∀ i, IsProbabilityMeasure (μ i)] {«μ∞» : Measure Field}
    [IsProbabilityMeasure «μ∞»]
    (hgood : ∀ i, ∀ᵐ g ∂μ i, g ∈ ConeAreaCovariance.goodSet γ)
    (hgoodlim : ∀ᵐ g ∂«μ∞», g ∈ ConeAreaCovariance.goodSet γ)
    (hposlim : ∀ᵐ g ∂«μ∞», 0 < massScale γ g 0)
    (hT : ∀ k : ℕ, Tendsto (fun i => QuantumZipper.TV.tvDist
      ((μ i).map (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3))))
      («μ∞».map (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3))))) l (𝓝 0)) :
    Tendsto (fun i => QuantumZipper.TV.tvDist ((μ i).map (rootObs γ r)) («μ∞».map (rootObs γ r))) l
      (𝓝 0) := by
  refine tendsto_tvDist_map_of_local_seq (measurable_rootObs γ r)
    (ConeAreaCovariance.measurableSet_goodSet γ) (fun i => ae_iff.1 (hgood i)) (ae_iff.1 hgoodlim)
    (π := fun k => LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)))
    (φ := fun k => rootObsLoc γ r k) (S := fun k => rootObsSet γ r k)
    (fun k => LQGMetric.measurable_restrictTo _) (fun k => measurable_rootObsLoc γ r k)
    (fun k => measurableSet_rootObsSet γ r k) (fun k g hg hS => rootObs_eq_rootObsLoc hγ hr hg hS) ?_ hT
  filter_upwards [hgoodlim, hposlim] with g hg hc
  obtain ⟨N, hN⟩ := exists_nat_gt ((r + 1) * massScale γ g 0)
  refine eventually_atTop.2 ⟨N, fun k hk => restrictTo_mem_rootObsSet hγ hr hg hc ?_⟩
  have hkN : (N : ℝ) ≤ k := Nat.cast_le.2 hk
  linarith

end MatedCRT.ZeroConeLaw
