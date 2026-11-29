import MatedCRT.FirstPass.Derived.ZeroConePolygonalPhaseSteps
import MatedCRT.FirstPass.Derived.ZeroConePolygonalPhaseWindow
import MatedCRT.FirstPass.Derived.ZeroConePolygonalRerooting
import MatedCRT.FirstPass.Derived.ZeroConePolygonalEdgeCode
import MatedCRT.FirstPass.Derived.ZeroConePolygonalSimilarity

/-!
# The phase observable of a curve: scale invariance, recentring and measurability

For a bounded similarity-invariant observable `Φ` of the GMS space and the default configuration `H₀`, the phase
observable of a curve `q` at the phase `t` is `phaseObs Φ H₀ q t = Φ(curveConfig H₀ (q(· + t)))`
(`ZeroConePolygonalPhaseSteps.lean`). Under the covariance of the polygonal configuration of a curve with its
multiplicities read off the curve under the coordinate changes `q ↦ C⁻¹ (q(· + k) - z)`, `C > 0`, `k ∈ ℤ`, `z ∈ ℂ`
(`PolygonalCodeCovariant`, proved by `isSimilar_polygonalConfig_curveCode` and the invariance of the validity of the
unit-mesh data under similarities and integer shifts), this file proves:

* `phaseObs_smul`: `phaseObs Φ H₀ (c • q) t = phaseObs Φ H₀ q t` for `c > 0` (the observable does not see the scale);
* `phaseObs_recenterAt`: `phaseObs Φ H₀ (recenterAt z q) {θ - τ_z} = phaseObs Φ H₀ q θ`, `τ_z` the first visit time
  of `z` (the observable of the curve recentred at its first visit to `z`, at the phase `{θ - τ_z}`, is the original one);
* `measurable_phaseObs`: the observable is jointly measurable in the curve and the phase.
-/

set_option autoImplicit false

open MeasureTheory Set

noncomputable section

namespace MatedCRT.ZeroConePolygonal

open ReflectedGMS.GMS MatedCRTHarmonic MatedCRTHarmonic.MatedCRT MatedCRTHarmonic.GMS4b

/-- **Covariance of the polygonal configuration of a curve** (with the multiplicities `cellSideMult 1` read off the
curve) under the coordinate changes `q ↦ C⁻¹ (q(· + k) - z)`, `C > 0`, `k ∈ ℤ`, `z ∈ ℂ`: the validity of the unit-mesh
data is invariant, and for valid data the new configuration is the similar image of the old one. -/
def PolygonalCodeCovariant (H₀ : GMSSpace) : Prop :=
  ∀ (q : C(ℝ, ℂ)) (k : ℤ) {C : ℝ} (hC : 0 < C) (z : ℂ),
    (UnitMeshValid (q, fun j l => cellSideMult 1 ⇑q j l) ↔
      UnitMeshValid (curveSimilarityPullback C z (curveTimeTranslate k q),
        fun j l => cellSideMult 1 ⇑(curveSimilarityPullback C z (curveTimeTranslate k q)) j l)) ∧
    (UnitMeshValid (q, fun j l => cellSideMult 1 ⇑q j l) →
      IsSimilar C⁻¹ (Complex.orthonormalBasisOneI.repr z) (inv_pos.2 hC) (curveConfig H₀ q)
        (curveConfig H₀ (curveSimilarityPullback C z (curveTimeTranslate k q))))

/-- **The polygonal configuration of a curve is covariant under the coordinate changes** `q ↦ C⁻¹ (q(· + k) - z)`:
validity of the unit-mesh data is carried by positive similarities and integer shifts in both directions, and the
configuration of a valid curve is carried by the similarity. -/
theorem polygonalCodeCovariant (H₀ : GMSSpace) : PolygonalCodeCovariant H₀ := by
  intro q k C hC z
  have hshift : (curveTimeTranslate k q, fun a b => cellSideMult 1 ⇑(curveTimeTranslate k q) a b) =
      shiftDatum k (q, fun a b => cellSideMult 1 ⇑q a b) :=
    Prod.ext rfl (funext fun a => funext fun b => cellSideMult_comp_add_int q k a b)
  have hcode : (curveSimilarityPullback C z (curveTimeTranslate k q),
      fun a b => cellSideMult 1 ⇑(curveSimilarityPullback C z (curveTimeTranslate k q)) a b) =
      simDatum C⁻¹ (Complex.orthonormalBasisOneI.repr z) (inv_pos.2 hC)
        (shiftDatum k (q, fun a b => cellSideMult 1 ⇑q a b)) := by
    rw [← hshift, simDatum_eq_curveSimilarityPullback hC]
    exact Prod.ext rfl (funext fun a => funext fun b => cellSideMult_curveSimilarityPullback hC z _ a b)
  refine ⟨?_, fun hq => isSimilar_polygonalConfig_curveCode H₀ hq k hC z⟩
  rw [hcode]
  constructor
  · intro h
    exact unitMeshValid_simDatum (unitMeshValid_shiftDatum h)
  · intro h
    have h' := unitMeshValid_simDatum (s := (C⁻¹)⁻¹) (u := -C⁻¹ • Complex.orthonormalBasisOneI.repr z)
      (hs := inv_pos.2 (inv_pos.2 hC)) h
    rw [simDatum_inv_simDatum] at h'
    exact unitMeshValid_shiftDatum_iff.1 h'

theorem curveTimeTranslate_zero (q : C(ℝ, ℂ)) : curveTimeTranslate 0 q = q := by
  ext t
  simp

theorem curveTimeTranslate_translate (a b : ℝ) (q : C(ℝ, ℂ)) :
    curveTimeTranslate a (curveTimeTranslate b q) = curveTimeTranslate (a + b) q := by
  ext t
  simp only [curveTimeTranslate_apply]
  congr 1
  ring

/-- The phase observable is the observable of the configuration of the translated curve. -/
theorem phaseObs_eq (Φ : GMSSpace → ℝ) (H₀ : GMSSpace) (q : C(ℝ, ℂ)) (θ : ℝ) :
    phaseObs Φ H₀ q θ = Φ (curveConfig H₀ (curveTimeTranslate θ q)) := rfl

/-- **Invariance of an observable under the coordinate changes.** -/
theorem observable_pullback {H₀ : GMSSpace} (hcov : PolygonalCodeCovariant H₀) {Φ : GMSSpace → ℝ}
    (hΦ : ∀ (s : ℝ) (u) (hs : 0 < s) (H H' : GMSSpace), IsSimilar s u hs H H' → Φ H' = Φ H)
    (q : C(ℝ, ℂ)) (k : ℤ) {C : ℝ} (hC : 0 < C) (z : ℂ) :
    Φ (curveConfig H₀ (curveSimilarityPullback C z (curveTimeTranslate k q))) = Φ (curveConfig H₀ q) := by
  obtain ⟨hiff, hs⟩ := hcov q k hC z
  by_cases hv : UnitMeshValid (q, fun j l => cellSideMult 1 ⇑q j l)
  · exact hΦ _ _ _ _ _ (hs hv)
  · have hv' := mt hiff.2 hv
    unfold curveConfig
    rw [polygonalConfig_of_not_valid hv', polygonalConfig_of_not_valid hv]

/-- **The observable does not see the scale of the curve.** -/
theorem phaseObs_smul {H₀ : GMSSpace} (hcov : PolygonalCodeCovariant H₀) {Φ : GMSSpace → ℝ}
    (hΦ : ∀ (s : ℝ) (u) (hs : 0 < s) (H H' : GMSSpace), IsSimilar s u hs H H' → Φ H' = Φ H)
    {c : ℝ} (hc : 0 < c) (x : C(ℝ, ℂ)) (t : ℝ) : phaseObs Φ H₀ (c • x) t = phaseObs Φ H₀ x t := by
  have e : curveTimeTranslate t (c • x) =
      curveSimilarityPullback c⁻¹ 0 (curveTimeTranslate ((0 : ℤ) : ℝ) (curveTimeTranslate t x)) := by
    ext s
    simp [curveSimilarityPullback_apply, Complex.real_smul]
  rw [phaseObs_eq, phaseObs_eq, e]
  exact observable_pullback hcov hΦ (curveTimeTranslate t x) 0 (inv_pos.2 hc) 0

/-- **The observable of the curve recentred at its first visit to `z`, at the phase `{θ - τ_z}`, is the original one.** -/
theorem phaseObs_recenterAt {H₀ : GMSSpace} (hcov : PolygonalCodeCovariant H₀) {Φ : GMSSpace → ℝ}
    (hΦ : ∀ (s : ℝ) (u) (hs : 0 < s) (H H' : GMSSpace), IsSimilar s u hs H H' → Φ H' = Φ H)
    (z : ℂ) (q : C(ℝ, ℂ)) (θ : ℝ) :
    phaseObs Φ H₀ (recenterAt z q) (toIcoMod (zero_lt_one' ℝ) 0 (θ - firstHit q z)) = phaseObs Φ H₀ q θ := by
  set n : ℤ := toIcoDiv (zero_lt_one' ℝ) 0 (θ - firstHit q z) with hn
  have hmod : toIcoMod (zero_lt_one' ℝ) 0 (θ - firstHit q z) = θ - firstHit q z - n := by
    rw [← self_sub_toIcoDiv_zsmul (zero_lt_one' ℝ) 0 (θ - firstHit q z), ← hn]
    simp
  have e : curveTimeTranslate (θ - firstHit q z - n) (recenterAt z q) =
      curveSimilarityPullback 1 z (curveTimeTranslate (((-n : ℤ)) : ℝ) (curveTimeTranslate θ q)) := by
    ext s
    simp only [recenterAt, curveSimilarityPullback_apply, curveTimeTranslate_apply, Int.cast_neg]
    congr 3
    ring
  rw [phaseObs_eq, phaseObs_eq, hmod, e]
  exact observable_pullback hcov hΦ (curveTimeTranslate θ q) (-n) one_pos z

/-- **The phase observable is jointly measurable** in the curve and the phase. -/
theorem measurable_phaseObs {H₀ : GMSSpace} (hK : Measurable (polygonalConfig H₀)) {Φ : GMSSpace → ℝ}
    (hΦ : Measurable Φ) : Measurable fun p : C(ℝ, ℂ) × ℝ => phaseObs Φ H₀ p.1 p.2 := by
  have hdat : Measurable fun p : C(ℝ, ℂ) × ℝ =>
      ((curveTimeTranslate p.2 p.1 : C(ℝ, ℂ)), fun j k => cellSideMult 1 ⇑(curveTimeTranslate p.2 p.1) j k) :=
    measurable_curveTimeTranslate.prodMk
      (measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun k =>
        (measurable_cellSideMult 1 j k).comp measurable_curveTimeTranslate)
  exact hΦ.comp (hK.comp hdat)

end MatedCRT.ZeroConePolygonal
