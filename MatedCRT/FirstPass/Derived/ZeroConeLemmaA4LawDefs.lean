import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4Proof
import MatedCRT.FirstPass.Derived.ZeroConeAreaCoordinateChangeProof
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA1Root
import MatedCRT.FirstPass.Derived.ConeSpatialCircleFubini
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawDyadic

/-!
# Rerootings of fields for the law clause of Lemma A.4

Definitions for the proof of the law clause of Gwynne–Miller–Sheffield (arXiv:1705.11161, Lemma A.4).

* `ZeroConeLaw.circPath h z`: the circle-average path `t ↦ h_{e^{-t}}(z)` at `z`, as a continuous path for scale
  regular fields (`0` otherwise).
* `ZeroConeLaw.embScale γ h z`: the circle-average embedding scale at `z`, the largest radius `ρ` with
  `h_ρ(z) + Q log ρ = 0` (`ConeScaling.lastLevel`), and `ZeroConeLaw.reroot γ h z = h(e · + z) + Q log e` for that
  scale `e`.
* `ZeroConeLaw.massScale γ h z`: the mass radius `inf {ρ > 0 : μ_h(B_ρ(z)) > 1}` of the area measure, and
  `ZeroConeLaw.massRoot γ h z`: the field rerooted at `z` and rescaled by the mass radius (the field itself when the
  mass radius is not positive).
* `ZeroConeLaw.wpLaw`, `ZeroConeLaw.approxLaw`, `ZeroConeLaw.approxField`, `ZeroConeLaw.boxPoint`: the law of the
  whole-plane GFF normalized by its circle average on the unit circle, and the approximating field `X + A (1 + v)` with
  `v` uniform on `[0, 1)` at a base point uniform on `[−1/4, 1/4)²`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace MatedCRT.ZeroConeLaw

open MatedCRTHarmonic MatedCRTHarmonic.MatedCRT
open ZeroConeRoot (DyCoord uniformDyadicLaw unifSquareLaw)
open LatticeProb.DyadicOffset (unifIco)

theorem continuous_circleAvg_exp_neg {h : Field} (hh : ConeAreaCovariance.ScaleRegular h) (z : ℂ) :
    Continuous fun t : ℝ => LQGMetric.circleAvg h (Real.exp (-t)) z :=
  (ConeAreaCovariance.continuousOn_circleAvg_of_scaleRegular hh).comp_continuous
    (f := fun t : ℝ => ((Real.exp (-t), z) : ℝ × ℂ)) (by fun_prop) fun t => ⟨Real.exp_pos _, Set.mem_univ _⟩

open Classical in
/-- **The circle-average path at `z`**, `t ↦ h_{e^{-t}}(z)`, for scale regular fields (`0` otherwise). -/
def circPath (h : Field) (z : ℂ) : C(ℝ, ℝ) :=
  if hh : ConeAreaCovariance.ScaleRegular h then
    ⟨fun t => LQGMetric.circleAvg h (Real.exp (-t)) z, continuous_circleAvg_exp_neg hh z⟩
  else 0

theorem circPath_apply {h : Field} (hh : ConeAreaCovariance.ScaleRegular h) (z : ℂ) (t : ℝ) :
    circPath h z t = LQGMetric.circleAvg h (Real.exp (-t)) z := by
  simp only [circPath, hh, ↓reduceDIte, ContinuousMap.coe_mk]

theorem measurable_circPath : Measurable fun p : Field × ℂ => circPath p.1 p.2 := by
  classical
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have e : (fun p : Field × ℂ => circPath p.1 p.2 t) = fun p =>
      if ConeAreaCovariance.ScaleRegular p.1 then LQGMetric.circleAvg p.1 (Real.exp (-t)) p.2 else 0 := by
    funext p
    by_cases hp : ConeAreaCovariance.ScaleRegular p.1
    · simp only [circPath, hp, ↓reduceDIte, ↓reduceIte, ContinuousMap.coe_mk]
    · simp only [circPath, hp, ↓reduceDIte, ↓reduceIte, ContinuousMap.zero_apply]
  rw [e]
  have hs : MeasurableSet {p : Field × ℂ | ConeAreaCovariance.ScaleRegular p.1} :=
    measurable_fst ConeAreaCovariance.measurableSet_scaleRegular
  exact Measurable.ite hs (measurable_circleAvg_fixed_radius (Real.exp (-t))) measurable_const

/-- **The circle-average embedding scale at `z`**: `exp (sup {s : h_{e^s}(z) + Q s = 0})`, the largest radius `ρ`
with `h_ρ(z) + Q log ρ = 0`. -/
def embScale (γ : ℝ) (h : Field) (z : ℂ) : ℝ :=
  Real.exp (MatedCRTHarmonic.ConeScaling.lastLevel (MatedCRTHarmonic.MatedCRT.lqgQ γ) 0 (circPath h z))

theorem embScale_pos (γ : ℝ) (h : Field) (z : ℂ) : 0 < embScale γ h z := Real.exp_pos _

theorem measurable_embScale (γ : ℝ) : Measurable fun p : Field × ℂ => embScale γ p.1 p.2 :=
  Real.measurable_exp.comp ((MatedCRTHarmonic.ConeScaling.measurable_lastLevel _ _).comp
    (f := fun p : Field × ℂ => circPath p.1 p.2) measurable_circPath)

/-- **The field rerooted at `z` in the circle-average embedding**: `h(e · + z) + Q log e`, `e = embScale γ h z`. -/
def reroot (γ : ℝ) (h : Field) (z : ℂ) : Field := lqgSimilarityField γ (embScale γ h z) z h

theorem reroot_eq_action (γ : ℝ) (h : Field) (z : ℂ) :
    reroot γ h z = lqgSimilarityAction γ (embScale γ h z, z) h :=
  (lqgSimilarityAction_of_pos γ (t := (embScale γ h z, z)) (embScale_pos γ h z) h).symm

theorem measurable_reroot (γ : ℝ) : Measurable fun p : Field × ℂ => reroot γ p.1 p.2 := by
  simp_rw [reroot_eq_action]
  exact (measurable_lqgSimilarityAction γ).comp (f := fun p : Field × ℂ => ((embScale γ p.1 p.2, p.2), p.1))
    (((measurable_embScale γ).prodMk measurable_snd).prodMk measurable_fst)

/-- **The mass radius at `z`**: `inf {ρ > 0 : μ_h(B_ρ(z)) > 1}` for the area map `μ_h`. -/
def massScale (γ : ℝ) (h : Field) (z : ℂ) : ℝ := ZeroConeRoot.massRadius (ConeAreaCovariance.areaMap γ h) 1 z

theorem measurable_massScale (γ : ℝ) : Measurable fun p : Field × ℂ => massScale γ p.1 p.2 := by
  unfold massScale
  exact measurable_massRadius_areaMap γ 1

/-- **The field rerooted at `z` and rescaled by the mass radius**: `h(c · + z) + Q log c`, `c = massScale γ h z`,
when `c > 0` (and `h` otherwise). -/
def massRoot (γ : ℝ) (h : Field) (z : ℂ) : Field := lqgSimilarityAction γ (massScale γ h z, z) h

theorem massRoot_of_pos {γ : ℝ} {h : Field} {z : ℂ} (hc : 0 < massScale γ h z) :
    massRoot γ h z = lqgSimilarityField γ (massScale γ h z) z h :=
  lqgSimilarityAction_of_pos γ (t := (massScale γ h z, z)) hc h

theorem measurable_massRoot (γ : ℝ) : Measurable fun p : Field × ℂ => massRoot γ p.1 p.2 :=
  (measurable_lqgSimilarityAction γ).comp (f := fun p : Field × ℂ => ((massScale γ p.1 p.2, p.2), p.1))
    (((measurable_massScale γ).prodMk measurable_snd).prodMk measurable_fst)

/-- The law of the whole-plane GFF normalized by its circle average on the unit circle. -/
def wpLaw {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') (X₀' : Ω' → Field) : Measure Field :=
  P'.map fun ω => LQGMetric.addConst (X₀' ω) (-LQGMetric.circleAvg (X₀' ω) 1 0)

/-- The point `((u₁ − 1/2) + i (u₂ − 1/2)) / 2` of the box `[−1/4, 1/4)²`. -/
def boxPoint (u : ℝ × ℝ) : ℂ := (((u.1 - 1 / 2) / 2 : ℝ) : ℂ) + (((u.2 - 1 / 2) / 2 : ℝ) : ℂ) * Complex.I

theorem measurable_boxPoint : Measurable boxPoint := by
  unfold boxPoint
  fun_prop

/-- The law of `(X, u, v)`: the normalized whole-plane GFF, a uniform point of `[0, 1)²` and a uniform variable on
`[0, 1)`, independent. -/
def approxLaw {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') (X₀' : Ω' → Field) :
    Measure (Field × (ℝ × ℝ) × ℝ) :=
  (wpLaw P' X₀').prod (unifSquareLaw.prod (unifIco 1))

/-- The approximating field `X + A (1 + v)`. -/
def approxField (A : ℝ) (x : Field × (ℝ × ℝ) × ℝ) : Field := LQGMetric.addConst x.1 (A * (1 + x.2.2))

/-- The open ball of radius `r` about the origin. -/
def ballOpen (r : ℝ) : TopologicalSpace.Opens ℂ := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩

end MatedCRT.ZeroConeLaw
