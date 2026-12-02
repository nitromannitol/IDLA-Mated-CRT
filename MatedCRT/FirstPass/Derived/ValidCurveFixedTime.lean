import MatedCRT.FirstPass.Derived.MatingRelation
import MatedCRT.FirstPass.Derived.BlockRunningMinTail
import MatedCRT.FirstPass.Derived.ProperAreaCurveVersion
import LatticeProb.Prob.CorrelatedBrownianPairs.CorrelatedBMContourFiber

/-! # Fixed-time fibres of a valid space-filling curve -/

open MeasureTheory Set Topology

namespace MatedCRT

/-- At each fixed deterministic time, the curve of a valid environment has
almost surely a singleton fibre. -/
theorem MatedCRTEnv.IsValid.ae_fixedTime_singleton_fibre
    {Ω : Type} [MeasurableSpace Ω] {𝒮 : SpaceFillingSLEModel} {γ : ℝ}
    {S : MatedCRTEnv Ω} (hS : S.IsValid 𝒮 γ) (a : ℝ) :
    ∀ᵐ ω ∂S.P, ∀ t, S.η ω t = S.η ω a → t = a := by
  apply LatticeProb.CorrelatedBM.ae_singleton_fiber_of_contour_relation
    hS.isCorrelatedBM2_map_bm.2.aemeasurable hS.isCorrelatedBM2_map_bm.1 a
  filter_upwards [hS.ae_matingRel_eq_fibre] with ω hω t ht
  exact (congrFun (congrFun hω a) t).mpr ht.symm

/-- At each fixed deterministic time, the curve point lies almost surely in
the interior of every segment image whose time interval contains that time. -/
theorem MatedCRTEnv.IsValid.ae_fixedTime_mem_interior_image
    {Ω : Type} [MeasurableSpace Ω] {𝒮 : SpaceFillingSLEModel} {γ : ℝ}
    {S : MatedCRTEnv Ω} (hS : S.IsValid 𝒮 γ) (a : ℝ) :
    ∀ᵐ ω ∂S.P, ∀ l r, l < a → a < r → S.η ω a ∈ interior (S.η ω '' Icc l r) := by
  obtain ⟨η, _, hae⟩ := hS.exists_curveVersion
  filter_upwards [hS.ae_fixedTime_singleton_fibre a, hae,
    FirstPass.Derived.MatedCRTEnv.IsValid.ae_proper_area_curveVersion hS hae] with ω hf he hp
  intro l r hl hr
  have hf' : ∀ t, η ω t = η ω a → t = a := by
    intro t ht
    apply hf t
    simpa only [he] using ht
  have hi := LatticeProb.mem_interior_image_Icc_of_singleton_fiber (η ω) hp.1 hp.2.1 hl hr hf'
  simpa only [he] using hi

/-- The interior of a finite time-window image is the intersection of the interiors of the
corresponding half-infinite time images when points visited only once are dense. -/
theorem interior_image_Icc_eq_inter_halfline_images {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {η : ℝ → Y} (hη : Continuous η)
    (hDense : Dense {z : Y | ∀ s t, η s = z → η t = z → s = t})
    (a b : ℝ) :
    interior (η '' Icc a b) = interior (η '' Iic b) ∩ interior (η '' Ici a) := by
  apply subset_antisymm
  · exact subset_inter (interior_mono (image_mono fun _ h => h.2))
      (interior_mono (image_mono fun _ h => h.1))
  let U := interior (η '' Iic b) ∩ interior (η '' Ici a)
  have hU : IsOpen U := isOpen_interior.inter isOpen_interior
  have hsub : U ∩ {z : Y | ∀ s t, η s = z → η t = z → s = t} ⊆ η '' Icc a b := by
    rintro z ⟨⟨hz₁, hz₂⟩, hz⟩
    obtain ⟨s, hs, hsz⟩ := interior_subset hz₁
    obtain ⟨t, ht, htz⟩ := interior_subset hz₂
    have hst : s = t := hz s t hsz htz
    have has : a ≤ s := hst.symm ▸ ht
    exact ⟨s, ⟨has, hs⟩, hsz⟩
  have hclosed : IsClosed (η '' Icc a b) := (isCompact_Icc.image hη).isClosed
  refine interior_maximal ?_ hU
  exact (hDense.open_subset_closure_inter hU).trans (hclosed.closure_subset_iff.mpr hsub)


/-- One full-probability event works for all finite time windows. -/
theorem MatedCRTEnv.IsValid.ae_interior_window_eq_inter_halfline_images
    {Ω : Type} [MeasurableSpace Ω] {𝒮 : SpaceFillingSLEModel} {γ : ℝ}
    {S : MatedCRTEnv Ω} (hS : S.IsValid 𝒮 γ) :
    ∀ᵐ ω ∂S.P, ∀ a b : ℝ,
      interior (S.η ω '' Icc a b) =
        interior (S.η ω '' Iic b) ∩ interior (S.η ω '' Ici a) := by
  obtain ⟨η, _, hae⟩ := hS.exists_curveVersion
  have hRational :
      ∀ᵐ ω ∂S.P, ∀ r : ℚ, ∀ t, S.η ω t = S.η ω (r : ℝ) → t = (r : ℝ) :=
    ae_all_iff.2 fun r => hS.ae_fixedTime_singleton_fibre (r : ℝ)
  filter_upwards [hae, hRational,
    FirstPass.Derived.MatedCRTEnv.IsValid.ae_proper_area_curveVersion hS hae] with ω he hr hp
  have hRange : DenseRange ((η ω) ∘ ((↑) : ℚ → ℝ)) :=
    hp.2.1.denseRange.comp Rat.denseRange_cast (η ω).continuous
  have hDense : Dense {z : ℂ | ∀ s t, η ω s = z → η ω t = z → s = t} := by
    refine Dense.mono ?_ hRange
    rintro _ ⟨r, rfl⟩ s t hs ht
    exact (hr r s (by simpa only [Function.comp_apply, he] using hs)).trans
      (hr r t (by simpa only [Function.comp_apply, he] using ht)).symm
  intro a b
  simpa only [he] using interior_image_Icc_eq_inter_halfline_images (η ω).continuous hDense a b

/-- The component of an intersection is already a component of the intersection of
the two components containing the base point. -/
theorem connectedComponentIn_inter_eq_component_inter {Y : Type*} [TopologicalSpace Y]
    {U V : Set Y} {z : Y} (hz : z ∈ U ∩ V) :
    connectedComponentIn (U ∩ V) z =
      connectedComponentIn (connectedComponentIn U z ∩ connectedComponentIn V z) z := by
  apply subset_antisymm
  · refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hz) ?_
    exact subset_inter (connectedComponentIn_mono z inter_subset_left)
      (connectedComponentIn_mono z inter_subset_right)
  · exact connectedComponentIn_mono z fun _ hx =>
      ⟨connectedComponentIn_subset U z hx.1, connectedComponentIn_subset V z hx.2⟩


/-- For a point in a finite window, its interior component can be read from
the two interior components of the half-infinite traces. -/
theorem MatedCRTEnv.IsValid.ae_window_component_eq_inter_halfline_components
    {Ω : Type} [MeasurableSpace Ω] {𝒮 : SpaceFillingSLEModel} {γ : ℝ}
    {S : MatedCRTEnv Ω} (hS : S.IsValid 𝒮 γ) :
    ∀ᵐ ω ∂S.P, ∀ a b u : ℝ, S.η ω u ∈ interior (S.η ω '' Icc a b) →
      connectedComponentIn (interior (S.η ω '' Icc a b)) (S.η ω u) =
        connectedComponentIn
          (connectedComponentIn (interior (S.η ω '' Iic b)) (S.η ω u) ∩
            connectedComponentIn (interior (S.η ω '' Ici a)) (S.η ω u)) (S.η ω u) := by
  filter_upwards [hS.ae_interior_window_eq_inter_halfline_images] with ω hω
  intro a b u hu
  rw [hω a b] at hu ⊢
  exact connectedComponentIn_inter_eq_component_inter hu

end MatedCRT
