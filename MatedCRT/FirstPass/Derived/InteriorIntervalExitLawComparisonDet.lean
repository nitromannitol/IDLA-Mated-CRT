import MatedCRT.FirstPass.Derived.InteriorIntervalExitComparison
import MatedCRT.FirstPass.Derived.InteriorIntervalMixedStart
import MatedCRT.FirstPass.Derived.InteriorIntervalSubdiskKernel
import MatedCRT.FirstPass.Derived.BG20FrozenWindowLawComparisonEvents
import MatedCRT.FirstPass.Derived.InteriorIntervalPathExit

/-!
# The recorded exit law at the marked point is the exit law of the walk from the cell of `u`

At a fixed mesh `ε`, on a compact buffer around the closed test disc, the recorded mixed exit law at the chart point
`0` (the chart image of `η u`) is the lifetime law of the walk started at the cell `⌈u / ε⌉`, measured up to the exit of
the grid vertices from the physical subdisc `interiorMarkedDiscMap '' ball 0 r`. This uses that the time fibre of `u`
is a singleton, so that the least retained label whose chart cell contains the chart point `0` is `⌈u / ε⌉`.
-/

set_option autoImplicit false

open MeasureTheory Set Metric MarkovProcess
open scoped ENNReal NNReal

namespace MatedCRT

open Classical in
/-- The first element satisfying `P` of a list sorted by `≤` is the least such element. -/
theorem list_find?_eq_some_of_pairwise_le {P : ℤ → Prop} {j₀ : ℤ} :
    ∀ L : List ℤ, L.Pairwise (· ≤ ·) → j₀ ∈ L → P j₀ → (∀ j ∈ L, j < j₀ → ¬ P j) →
      L.find? (fun j => decide (P j)) = some j₀
  | [], _, h, _, _ => absurd h List.not_mem_nil
  | j :: L, hs, h0, hP, hmin => by
    have hjle : j ≤ j₀ := by
      rcases List.mem_cons.1 h0 with h | h
      · exact h.symm.le
      · exact (List.pairwise_cons.1 hs).1 j₀ h
    by_cases hj : P j
    · have : j = j₀ := by
        by_contra hne
        exact hmin j (List.mem_cons_self) (lt_of_le_of_ne hjle hne) hj
      subst this
      simp [hj]
    · have hne : j₀ ≠ j := fun h => hj (h ▸ hP)
      have h0' : j₀ ∈ L := (List.mem_cons.1 h0).resolve_left hne
      rw [List.find?_cons_of_neg (by simpa using hj)]
      exact list_find?_eq_some_of_pairwise_le L (List.pairwise_cons.1 hs).2 h0' hP
        (fun j hjL hjlt => hmin j (List.mem_cons_of_mem _ hjL) hjlt)

theorem InteriorMeshCode.startLabel_eq_some {C : InteriorMeshCode} {ε : ℝ} {labels : Finset ℤ} {z : ℂ}
    {j₀ : ℤ} (hj : j₀ ∈ labels) (hP : C.canStart ε j₀ z)
    (hmin : ∀ j ∈ labels, j < j₀ → ¬ C.canStart ε j z) :
    C.startLabel ε labels z = some j₀ := by
  classical
  unfold InteriorMeshCode.startLabel
  exact list_find?_eq_some_of_pairwise_le (P := fun j => C.canStart ε j z) _
    (Finset.pairwise_sort labels (· ≤ ·)) ((Finset.mem_sort _).2 hj) hP
    (fun j hjL hlt => hmin j ((Finset.mem_sort _).1 hjL) hlt)

/-- **The recorded mixed exit law at the marked point is the lifetime law of the walk from the cell of `u`.** -/
theorem interiorIntervalObs_exitLawAtPoint_eq_of_buffer {a u b ε δ r speed : ℝ} {η : C(ℝ, ℂ)}
    {m : ℤ → ℤ → ℕ} (hgood : interiorWindowGood a u b η)
    (hpre : ∀ t, η t ∈ windowDomain η a u b → t ∈ Ioo a b) (hm : m = cellSideMult ε η)
    (hfib : ∀ t, η t = η u → t = u) {K : Set ℂ} (hδ : 0 < δ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hK : interiorMarkedDiscMap a u b η '' ball 0 r ⊆ K)
    (hbuffer : thickening (2 * δ) K ⊆ windowDomain η a u b)
    (hsmall : ∀ j : ℤ, (cell ε η j ∩ thickening δ K).Nonempty → diam (cell ε η j) < δ)
    (hε : 0 < ε) {labels : Finset ℤ} (hl : ⌈u / ε⌉ ∈ labels) :
    ((interiorIntervalObs a u b ε η m).exitLawAtPoint ε r speed labels 0 : Measure ℝ≥0∞) =
      (srwLaw m ⌈u / ε⌉).map (fun x => if 0 < speed then
        (vExitTime {k | η (ε * k) ∈ interiorMarkedDiscMap a u b η '' ball 0 r} x : ℝ≥0∞) /
          ENNReal.ofReal speed else ⊤) := by
  classical
  set C := interiorIntervalObs a u b ε η m with hC
  set j₀ : ℤ := ⌈u / ε⌉ with hj₀
  have hV : windowDomain η a u b ∩
      (fun z => interiorWindowRotation a u b η * openWindowDiscInv a u b η z) ⁻¹' ball 0 r =
        interiorMarkedDiscMap a u b η '' ball 0 r := (interiorMarkedDiscImage_eq hgood hr1).symm
  have hrot : unitRotation (openWindowDiscInv a u b η (η ↑(ratEnum (Nat.find hgood.2)))) =
      interiorWindowRotation a u b η := (interiorWindowRotation_eq hgood).symm
  have hrot0 : interiorWindowRotation a u b η ≠ 0 := unitRotation_ne_zero _
  have heval : ∀ t ∈ interiorWindowTimes a u b η, C.eval t =
      (fun z => interiorWindowRotation a u b η * openWindowDiscInv a u b η z) (η t) := fun t ht => by
    rw [hC, interiorIntervalObs_eval_of_mem_times hgood ht, hrot]
  have hφ := isNormalizedOpenDiscMap_openWindowDiscMap hgood.1
  have hu_dom : η u ∈ windowDomain η a u b :=
    hφ.apply_zero ▸ hφ.isOpenDiscMap.apply_mem (mem_ball_self one_pos)
  have hψ0 : openWindowDiscInv a u b η (η u) = 0 := by
    have h := openWindowDiscInv_openWindowDiscMap hgood.1 (w := 0) (mem_ball_self one_pos)
    rwa [show openWindowDiscMap a u b η 0 = η u from hφ.apply_zero] at h
  have hInv0 : ∀ x ∈ windowDomain η a u b,
      interiorWindowRotation a u b η * openWindowDiscInv a u b η x = 0 → x = η u := by
    intro x hx h0
    have hz : openWindowDiscInv a u b η x = 0 := (mul_eq_zero.1 h0).resolve_left hrot0
    have := openWindowDiscMap_openWindowDiscInv hgood.1 hx
    rw [hz, show openWindowDiscMap a u b η 0 = η u from hφ.apply_zero] at this
    exact this.symm
  have hηuV : η u ∈ interiorMarkedDiscMap a u b η '' ball 0 r := by
    rw [← hV]
    exact ⟨hu_dom, by simp [hψ0, hr]⟩
  have hcellu : η u ∈ cell ε η j₀ := FrozenPath.mem_cell_ceil hε η u
  have hcells := cellSideMult_cells_subset_of_buffer η.continuous hδ hbuffer hsmall
    (j := j₀) ⟨η u, hcellu, hK hηuV⟩
  have hret : Icc (ε * ((j₀ : ℝ) - 1)) (ε * j₀) ⊆ interiorWindowTimes a u b η := fun t ht =>
    ⟨hpre t (hcells.1 ⟨t, ht, rfl⟩), hcells.1 ⟨t, ht, rfl⟩⟩
  have huI : u ∈ Icc (ε * ((j₀ : ℝ) - 1)) (ε * j₀) := by
    obtain ⟨s, hs, hsu⟩ := hcellu
    exact hfib s hsu ▸ hs
  have hstart : C.startLabel ε labels 0 = some j₀ := by
    refine InteriorMeshCode.startLabel_eq_some hl ?_ ?_
    · refine (interiorIntervalObs_canStart_iff hgood hε j₀ 0).2 ⟨hret, u, huI, ?_⟩
      rw [heval u (hret huI)]
      simp [hψ0]
    · intro j _ hjlt hcan
      obtain ⟨hjret, t, ht, hte⟩ := (interiorIntervalObs_canStart_iff hgood hε j 0).1 hcan
      have htimes := hjret ht
      rw [heval t htimes] at hte
      have htu : t = u := hfib t (hInv0 _ htimes.2 hte)
      subst htu
      have h1 : t / ε ≤ j := by
        rw [div_le_iff₀ hε]
        linarith [ht.2]
      exact absurd (Int.ceil_le.2 h1) (not_le.2 hjlt)
  have hexit := interiorIntervalObs_exitLaw_eq_of_buffer (speed := speed) (r := r) hgood hpre hm heval
    hδ (K := K) (by rw [hV]; exact hK) hbuffer hsmall hε j₀
  rw [hV] at hexit
  simp only [InteriorMeshCode.exitLawAtPoint, hstart]
  exact hexit

/-- **The recorded exit law at the marked point is the grid exit law of the walk from the cell of `u`.** In an
environment where the multiplicities are the frontier-side multiplicities, the mesh speed is positive, the time fibre of
`u` is a singleton and a compact buffer of the closed test disc has small cells, the recorded mixed exit law at the chart
point `0` is the image of the quenched walk path law from the cell `⌈u / ε⌉` under the grid exit of the subdisc. -/
theorem exitLawAtPoint_eq_map_walkPathLaw {Ω : Type} [MeasurableSpace Ω] {S : MatedCRTEnv Ω}
    {η' : Ω → C(ℝ, ℂ)} {ω : Ω} {a u b ε δ r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hgood : interiorWindowGood a u b (η' ω))
    (hpre : ∀ t, η' ω t ∈ windowDomain (η' ω) a u b → t ∈ Ioo a b)
    (hm : S.mult ε ω = cellSideMult ε (η' ω)) (hfib : ∀ t, η' ω t = η' ω u → t = u)
    {K : Set ℂ} (hδ : 0 < δ) (hK : interiorMarkedDiscMap a u b (η' ω) '' ball 0 r ⊆ K)
    (hbuffer : thickening (2 * δ) K ⊆ windowDomain (η' ω) a u b)
    (hsmall : ∀ j : ℤ, (cell ε (η' ω) j ∩ thickening δ K).Nonempty → diam (cell ε (η' ω) j) < δ)
    (hε : 0 < ε) (hmε : 0 < S.mε ε) {labels : Finset ℤ} (hl : ⌈u / ε⌉ ∈ labels) :
    ((interiorIntervalObs a u b ε (η' ω) (S.mult ε ω)).exitLawAtPoint ε r (S.mε ε) labels 0 :
        Measure ℝ≥0∞) =
      (walkPathLaw S (fun ω => vertexPoint ε (⇑(η' ω))) (S.mε_nonneg ε) ε ⌈u / ε⌉ ω :
          Measure (ContinuousPath ℂ)).map
        (interiorPathGridExit (Real.toNNReal (S.mε ε))⁻¹
          (gapDomain (interiorSubdiskGap a u b r hr hr1 (η' ω)))) := by
  rw [interiorIntervalObs_exitLawAtPoint_eq_of_buffer hgood hpre hm hfib hδ hr hr1.le hK hbuffer hsmall hε hl,
    gapDomain_interiorSubdiskGap hgood hr hr1]
  have hG : Measurable (interiorPathGridExit (Real.toNNReal (S.mε ε))⁻¹
      (interiorMarkedDiscMap a u b (η' ω) '' ball 0 r)) := by
    have := (measurable_interiorPathGridExit (Real.toNNReal (S.mε ε))⁻¹).comp
      (measurable_const (a := interiorSubdiskGap a u b r hr hr1 (η' ω)).prodMk measurable_id)
    rw [← gapDomain_interiorSubdiskGap hgood hr hr1]
    exact this
  show _ = (Measure.map (interpPathCM (vertexPoint ε (⇑(η' ω))) (S.mε_nonneg ε))
    (srwLaw (S.mult ε ω) ⌈u / ε⌉)).map _
  rw [Measure.map_map hG (measurable_interpPathCM _ _)]
  congr 1
  funext x
  rw [Function.comp_apply, interiorPathGridExit_interpPathCM hmε]
  simp only [hmε, ↓reduceIte]
  rfl

end MatedCRT
