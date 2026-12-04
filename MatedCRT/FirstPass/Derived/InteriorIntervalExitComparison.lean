import MatedCRT.FirstPass.Derived.InteriorIntervalExitLaw
import MatedCRT.FirstPass.Derived.InteriorIntervalJointLimit

/-!
# Comparison with the original discrete exit law

A compact buffer makes the inside cells and their neighbors visible in the mesh
record. The visit coordinates and the retained multiplicity rows then identify
the discrete lifetime law with the law computed on the original graph.
-/

set_option autoImplicit false

open MeasureTheory Set Metric
open scoped ENNReal

namespace MatedCRT

/-- An interior chart disk has a compact physical buffer inside the actual window. -/
theorem exists_interiorWindow_exitBuffer {a u b r : ℝ} {η : C(ℝ, ℂ)}
    (hgood : HasOpenWindowDiscMap a u b η) (hr : r < 1) {rot : ℂ} (hrot : ‖rot‖ = 1) :
    ∃ K : Set ℂ, IsCompact K ∧
      windowDomain η a u b ∩ (fun z => rot * openWindowDiscInv a u b η z) ⁻¹' ball 0 r ⊆ K ∧
      ∃ δ > 0, thickening (2 * δ) K ⊆ windowDomain η a u b := by
  let φ := openWindowDiscMap a u b η
  let K := φ '' closedBall (0 : ℂ) r
  have hφ := (isNormalizedOpenDiscMap_openWindowDiscMap hgood).isOpenDiscMap
  have hKr : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) r).image_of_continuousOn (hφ.continuousOn.mono hKr)
  have hKU : K ⊆ windowDomain η a u b := fun _ ⟨w, hw, heq⟩ =>
    heq ▸ hφ.apply_mem (hKr hw)
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hφ.isOpen hKU
  refine ⟨K, hK, ?_, δ / 2, by positivity, ?_⟩
  · intro z hz
    let w := openWindowDiscInv a u b η z
    have hw : rot * w ∈ ball (0 : ℂ) r := hz.2
    rw [mem_ball_zero_iff, norm_mul, hrot, one_mul] at hw
    exact ⟨w, mem_closedBall_zero_iff.2 hw.le, openWindowDiscMap_openWindowDiscInv hgood hz.1⟩
  · have e : 2 * (δ / 2) = δ := by ring
    rw [e]
    exact hthick

/-- On a mesh with a compact buffer around the test domain, the record and the original graph
give the same lifetime law from every specified label. -/
theorem interiorIntervalObs_exitLaw_eq_of_buffer {a u b ε δ r speed : ℝ}
    {η : C(ℝ, ℂ)} {m : ℤ → ℤ → ℕ} (hgood : interiorWindowGood a u b η)
    (hpre : ∀ t, η t ∈ windowDomain η a u b → t ∈ Ioo a b)
    (hm : m = cellSideMult ε η) {f : ℂ → ℂ}
    (heval : ∀ t ∈ interiorWindowTimes a u b η, (interiorIntervalObs a u b ε η m).eval t = f (η t))
    {K : Set ℂ} (hδ : 0 < δ)
    (hK : windowDomain η a u b ∩ f ⁻¹' ball 0 r ⊆ K)
    (hbuffer : thickening (2 * δ) K ⊆ windowDomain η a u b)
    (hsmall : ∀ j : ℤ, (cell ε η j ∩ thickening δ K).Nonempty → diam (cell ε η j) < δ)
    (hε : 0 < ε) (j : ℤ) :
    ((interiorIntervalObs a u b ε η m).exitLaw ε r speed j : Measure ℝ≥0∞) =
      (srwLaw m j).map (fun x => if 0 < speed then
        (vExitTime {k | η (ε * k) ∈ windowDomain η a u b ∩ f ⁻¹' ball 0 r} x : ℝ≥0∞) /
          ENNReal.ofReal speed else ⊤) := by
  classical
  let C := interiorIntervalObs a u b ε η m
  let V := windowDomain η a u b ∩ f ⁻¹' ball 0 r
  have hvertex (k : ℤ) : η (ε * k) ∈ cell ε η k :=
    ⟨ε * k, ⟨mul_le_mul_of_nonneg_left (by linarith) hε.le, le_rfl⟩, rfl⟩
  have hins (k : ℤ) : C.inside ε r k ↔ η (ε * k) ∈ V := by
    have hle : ε * ((k : ℝ) - 1) ≤ ε * k := mul_le_mul_of_nonneg_left (by linarith) hε.le
    rw [InteriorMeshCode.inside, interiorIntervalObs_covers_iff hgood hle]
    constructor
    · rintro ⟨hkeep, hball⟩
      have ht := hkeep ⟨hle, le_rfl⟩
      refine ⟨ht.2, ?_⟩
      change f (η (ε * k)) ∈ ball 0 r
      rw [← heval _ ht]
      exact hball
    · rintro ⟨hwin, hball⟩
      have hmeet : (cell ε η k ∩ K).Nonempty :=
        ⟨η (ε * k), hvertex k, hK ⟨hwin, hball⟩⟩
      have hc := (cellSideMult_cells_subset_of_buffer η.continuous hδ hbuffer hsmall hmeet).1
      have hkeep : Icc (ε * ((k : ℝ) - 1)) (ε * k) ⊆ interiorWindowTimes a u b η := by
        intro t ht
        have hmem := hc ⟨t, ht, rfl⟩
        exact ⟨hpre _ hmem, hmem⟩
      exact ⟨hkeep, (heval _ (hkeep ⟨hle, le_rfl⟩)).symm ▸ hball⟩
  have hrows (k : ℤ) (hk : C.inside ε r k) : C.2.2 k = m k :=
    funext fun l => interiorIntervalObs_row_of_buffer hgood hpre hm hδ hbuffer hsmall
      ⟨η (ε * k), hvertex k, hK ((hins k).mp hk)⟩ l
  have hlaw := C.exitLaw_eq_of_rows ε r speed m hrows j
  apply hlaw.trans
  congr 1
  funext x
  have hA : {k : ℤ | C.inside ε r k} = {k : ℤ | η (ε * k) ∈ V} := Set.ext hins
  simp only [InteriorMeshCode.exitTime, hA, V]


/-- When the area clock is the time pushforward, the visit measure equals the charted
restriction of that same area measure. -/
theorem interiorIntervalObs_visitMeasure_eq_area {a u b ε : ℝ}
    {η : C(ℝ, ℂ)} {m : ℤ → ℤ → ℕ} (hgood : interiorWindowGood a u b η)
    (hpre : ∀ t, η t ∈ windowDomain η a u b → t ∈ Ioo a b)
    {μ : Measure ℂ} (hμ : Measure.map η volume = μ)
    {f : ℂ → ℂ} (hf : Measurable f)
    (heval : ∀ t ∈ interiorWindowTimes a u b η, (interiorIntervalObs a u b ε η m).eval t = f (η t)) :
    (interiorIntervalObs a u b ε η m).visitMeasure =
      Measure.map f (μ.restrict (windowDomain η a u b)) := by
  let C := interiorIntervalObs a u b ε η m
  let U := windowDomain η a u b
  let ν : Measure ℝ := volume
  have hU : MeasurableSet U := (isOpen_windowDomain η a u b).measurableSet
  have hη := η.continuous.measurable
  have htimes : interiorWindowTimes a u b η = η ⁻¹' U := inter_eq_right.mpr hpre
  have h : {t | C.covers t t} = η ⁻¹' U :=
    (Set.ext fun _ => interiorIntervalObs_covers_self_iff hgood).trans htimes
  have hAE : C.eval =ᵐ[ν.restrict (η ⁻¹' U)] f ∘ η := by
    filter_upwards [ae_restrict_mem (μ := ν) (hη hU)] with t ht
    exact heval t (htimes.symm ▸ ht)
  calc
    C.visitMeasure = Measure.map C.eval (ν.restrict (η ⁻¹' U)) :=
      congrArg (fun T => Measure.map C.eval (ν.restrict T)) h
    _ = Measure.map (f ∘ η) (ν.restrict (η ⁻¹' U)) := Measure.map_congr hAE
    _ = Measure.map f ((ν.map η).restrict U) := by
      rw [Measure.restrict_map hη hU, Measure.map_map hf hη]
    _ = Measure.map f (μ.restrict U) := congrArg (fun μ' => Measure.map f (μ'.restrict U)) hμ

end MatedCRT
