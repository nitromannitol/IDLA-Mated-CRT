import MatedCRT.FirstPass.Derived.HN9OfWindowCharts
import MatedCRT.FirstPass.Derived.HN9OfChartLaws
import MatedCRT.FirstPass.Derived.MedianOfCdf

/-!
# The speed decoder from the exit-time law of a subdisk

For an inverse chart `ψ` of an open set `V` at `z`, the chart image of a path started in `V` and stopped at its exit
from `V` leaves the unit disc exactly at the exit time of the path from `V`.  Hence the linear time change `c` of a
path law is the ratio of the median of the exit time from the unit disc under the chart law of the Liouville Brownian
motion and the median of the law of the exit time from `V`.

## Main statements

* `lawCdf`, `subdiskSpeedDecoder`, `measurable_subdiskSpeedDecoder`.
* `exitTime_ball_chartStopPath`.
* `coe_eq_subdiskSpeedDecoder`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set MarkovProcess
open scoped NNReal ENNReal

namespace MatedCRT

/-- The distribution function of a law of exit times. -/
noncomputable def lawCdf (Q : Measure ℝ≥0∞) (x : ℝ) : ℝ≥0∞ := Q {t | t ≤ ENNReal.ofReal x}

theorem lawCdf_mono (Q : Measure ℝ≥0∞) : Monotone (lawCdf Q) :=
  fun _ _ hxy => measure_mono fun _ ht => ht.trans (ENNReal.ofReal_le_ofReal hxy)

theorem measurable_lawCdf (x : ℝ) : Measurable fun Q : Measure ℝ≥0∞ => lawCdf Q x :=
  Measure.measurable_coe (measurableSet_Iic (a := ENNReal.ofReal x))

/-- The speed decoder: ratio of the exit-time medians from the unit disc under `K g` and under `Q`. -/
noncomputable def subdiskSpeedDecoder {F : Type*} (K : F → Measure (ContinuousPath ℂ))
    (p : F × Measure ℝ≥0∞) : ℝ :=
  medianOf (exitCdf (Metric.ball (0 : ℂ) 1) (K p.1)) / medianOf (lawCdf p.2)

theorem measurable_subdiskSpeedDecoder {F : Type*} [MeasurableSpace F] {K : F → Measure (ContinuousPath ℂ)}
    (hK : Measurable K) : Measurable (subdiskSpeedDecoder K) :=
  (measurable_medianOf_exitCdf (Metric.ball (0 : ℂ) 1) Metric.isOpen_ball (hK.comp measurable_fst)).div
    (measurable_medianOf (F := fun p : F × Measure ℝ≥0∞ => lawCdf p.2)
      (fun p => lawCdf_mono p.2) fun q => (measurable_lawCdf q).comp measurable_snd)

theorem exitTime_ball_chartStopPath {V : Set ℂ} (hV : IsOpen V) {z : ℂ} {ψ : C(ℂ, ℂ)}
    (hψ : IsInverseChart V z ψ) {f : ContinuousPath ℂ} (hf : f 0 ∈ V) :
    ContinuousPath.exitTime (Metric.ball (0 : ℂ) 1) (chartStopPath V ψ f) =
      ContinuousPath.exitTime V f := by
  have hψV : ∀ w ∈ V, ψ w ∈ Metric.ball (0 : ℂ) 1 := fun w hw =>
    hψ.image_eq ▸ mem_image_of_mem ψ hw
  by_cases hτ : ContinuousPath.exitTime V f = ⊤
  · rw [hτ, ContinuousPath.exitTime_eq_top_iff]
    intro t
    have hall := (ContinuousPath.exitTime_eq_top_iff V f).1 hτ
    have happ : stopAtExitTime V f t = f t := by
      simp only [stopAtExitTime, ContinuousMap.comp_apply, exitClamp_apply, hτ, ↓reduceIte]
    show ψ (stopAtExitTime V f t) ∈ _
    rw [happ]
    exact hψV _ (hall t)
  · have happ : ∀ t : ℝ≥0, stopAtExitTime V f t = f (min t (ContinuousPath.exitTime V f).toNNReal) := by
      intro t
      simp only [stopAtExitTime, ContinuousMap.comp_apply, exitClamp_apply, hτ, ↓reduceIte]
    have hτeq : ContinuousPath.exitTime V f = ((ContinuousPath.exitTime V f).toNNReal : ℝ≥0∞) :=
      (ENNReal.coe_toNNReal hτ).symm
    have hfront := ContinuousPath.coordinate_exitTime_mem_frontier V hV f hf hτ
    have hout : chartStopPath V ψ f (ContinuousPath.exitTime V f).toNNReal ∉ Metric.ball (0 : ℂ) 1 := by
      show ψ (stopAtExitTime V f _) ∉ _
      rw [happ, min_self]
      exact hψ.mapsTo_frontier hfront
    refine le_antisymm (ContinuousPath.exitTime_le_of_notMem _ _ _ hout |>.trans hτeq.ge) ?_
    refine le_sInf ?_
    rintro _ ⟨s, rfl, hs⟩
    refine not_lt.1 fun hlt => hs ?_
    have hlt' : s < (ContinuousPath.exitTime V f).toNNReal := by
      rw [hτeq] at hlt
      exact_mod_cast hlt
    show ψ (stopAtExitTime V f s) ∈ _
    rw [happ, min_eq_left hlt'.le]
    refine hψV _ (ContinuousPath.mem_of_lt_exitTime V f _ ?_)
    rw [hτeq]
    exact_mod_cast hlt'

theorem coe_eq_subdiskSpeedDecoder {F : Type*} {K : F → Measure (ContinuousPath ℂ)} {g : F}
    {L₀ L : Measure (ContinuousPath ℂ)} {V : Set ℂ} (hV : IsOpen V) {z : ℂ} {ψ : C(ℂ, ℂ)}
    (hψ : IsInverseChart V z ψ) [IsProbabilityMeasure L₀]
    (hb : L₀.map (chartStopPath V ψ) = K g)
    (hstart : ∀ᵐ f ∂L₀, f 0 = z) (hfin : ∀ᵐ f ∂L₀, ContinuousPath.exitTime V f ≠ ⊤)
    {c : ℝ≥0} (hc : c ≠ 0) (hL : L = L₀.map (LatticeProb.timeScalePath c)) :
    (c : ℝ) = subdiskSpeedDecoder K (g, L.map (ContinuousPath.exitTime V)) := by
  have hτ : Measurable (ContinuousPath.exitTime V : ContinuousPath ℂ → ℝ≥0∞) :=
    ContinuousPath.measurable_exitTime V hV
  have hL' : L = L₀.map (timeScalePath c) := hL
  have hcdf : exitCdf (Metric.ball (0 : ℂ) 1) (K g) = exitCdf V L₀ := by
    funext x
    unfold exitCdf
    rw [← hb, Measure.map_apply (measurable_chartStopPath V hV ψ)
      (measurableSet_le (ContinuousPath.measurable_exitTime _ Metric.isOpen_ball) measurable_const)]
    refine measure_congr ?_
    filter_upwards [hstart] with f hf
    show (ContinuousPath.exitTime (Metric.ball (0 : ℂ) 1) (chartStopPath V ψ f) ≤ ENNReal.ofReal x) =
      (ContinuousPath.exitTime V f ≤ ENNReal.ofReal x)
    rw [exitTime_ball_chartStopPath hV hψ (by rw [hf]; exact hψ.mem)]
  have hlaw : lawCdf (L.map (ContinuousPath.exitTime V)) = exitCdf V L := by
    funext x
    unfold lawCdf exitCdf
    have hm : MeasurableSet {t : ℝ≥0∞ | t ≤ ENNReal.ofReal x} := measurableSet_le measurable_id measurable_const
    rw [Measure.map_apply hτ hm]
    rfl
  have h0 : L₀ {f | ContinuousPath.exitTime V f = 0} = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 (hstart.mono fun f hf => (ContinuousPath.exitTime_pos_iff V hV f).2
      (by rw [hf]; exact hψ.mem)))
    intro f hf hpos
    exact (lt_irrefl _) (hf ▸ hpos)
  have hT : L₀ {f | ContinuousPath.exitTime V f = ⊤} = 0 :=
    measure_mono_null (fun f hf => not_not.2 hf) (ae_iff.1 hfin)
  have hmed := coe_eq_medianOf_div_of_map_timeScalePath V hV hc L₀ L hL'
    (medianOf_exitCdf_pos V hV L₀ h0 hT).ne'
  unfold subdiskSpeedDecoder
  simp only
  rw [hcdf, hlaw]
  exact hmed

end MatedCRT
