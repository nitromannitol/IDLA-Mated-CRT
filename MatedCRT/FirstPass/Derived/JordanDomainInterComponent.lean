import LatticeProb.LQG.MatedCRT.Planar.Topology.Jordan.Complex
import LatticeProb.LQG.MatedCRT.Planar.Topology.Schoenflies.Disc
import LatticeProb.Topology.ArcsInPathImages.CompactIntervalPath
import LatticeProb.Topology.PolygonalChainsAndDisks.SimpleLoopJordanCurve

/-!
# A component of the intersection of two Jordan domains is a Jordan domain

Let `Γ₁, Γ₂ ⊆ ℂ` be Jordan curves with bounded sides `U₁, U₂` and let `W` be the component of `U₁ ∩ U₂` containing a
point `w`. Then the frontier of `W` is a Jordan curve and `W` is the bounded component of its complement.

If the curves have at most one common point, one of the two sides contains the other and `W` is the smaller side.
Otherwise `K = Γ₁ ∪ Γ₂` is a compact connected locally connected set without cut points, `W` is a component of
`ℂ \ K`, and Torhorst's theorem gives the Jordan curve. The set `K` is the image of a path that traverses `Γ₁` and then
`Γ₂`, starting at a common point.

## Main statements

* `MatedCRT.isJordanCurve_frontier_connectedComponentIn_inter`: the Jordan frontier of a component of the
  intersection of two bounded Jordan sides.
* `MatedCRT.connectedComponentIn_compl_frontier_eq`: an open connected set is the component of the complement of its
  frontier containing any of its points.
-/

set_option autoImplicit false

namespace MatedCRT

open Set Metric Bornology LQGMetric.JordanMap LatticeProb.Topology

/-- The sides of a Jordan curve: if `U` is a bounded component of the complement, there is an unbounded open connected
set `E` such that `U` and `E` partition the complement and both have the curve as frontier. -/
theorem exists_complementary_sides {Γ U : Set ℂ} {x : ℂ} (hΓ : IsJordanCurve Γ)
    (hU : U = connectedComponentIn Γᶜ x) (hb : IsBounded U) (hne : U.Nonempty) :
    IsOpen U ∧ IsPreconnected U ∧ frontier U = Γ ∧ ∃ E : Set ℂ, IsOpen E ∧ IsPreconnected E ∧
      ¬ IsBounded E ∧ Disjoint U E ∧ Γᶜ = U ∪ E ∧ frontier E = Γ := by
  obtain ⟨x₁, -, x₀, -, -, hu₀, hd, hun, hf₁, hf₀⟩ :=
    MatedCRTHarmonic.Planar.Jordan.jordan_curve_components_complex hΓ
  have hopen : IsOpen Γᶜ :=
    (MatedCRTHarmonic.Planar.Schoenflies.isCompact_of_isJordanCurve hΓ).isClosed.isOpen_compl
  have hxU : x ∈ Γᶜ := by
    by_contra hx
    obtain ⟨y, hy⟩ := hne
    rw [hU, connectedComponentIn_eq_empty hx] at hy
    simp at hy
  have hx' : x ∈ connectedComponentIn Γᶜ x₁ ∪ connectedComponentIn Γᶜ x₀ := by
    rw [← hun]
    exact hxU
  have hUeq : U = connectedComponentIn Γᶜ x₁ := by
    rcases hx' with h | h
    · rw [hU]
      exact (connectedComponentIn_eq h).symm
    · exfalso
      rw [connectedComponentIn_eq h, ← hU] at hu₀
      exact hu₀ hb
  subst hUeq
  exact ⟨hopen.connectedComponentIn, isPreconnected_connectedComponentIn, hf₁,
    connectedComponentIn Γᶜ x₀, hopen.connectedComponentIn, isPreconnected_connectedComponentIn, hu₀, hd,
    hun, hf₀⟩

/-- A Jordan curve is preconnected. -/
theorem isPreconnected_of_isJordanCurve {Γ : Set ℂ} (hΓ : IsJordanCurve Γ) : IsPreconnected Γ := by
  obtain ⟨γ, hγc, -, rfl⟩ := hΓ
  exact jm_isPreconnected_sphere.image _ hγc

/-- An open connected set is the component of the complement of its frontier that contains any of its points. -/
theorem connectedComponentIn_compl_frontier_eq {W : Set ℂ} {w : ℂ} (hWo : IsOpen W)
    (hWc : IsPreconnected W) (hw : w ∈ W) : connectedComponentIn (frontier W)ᶜ w = W := by
  have hWJ : W ⊆ (frontier W)ᶜ := fun z hz hzf => hzf.2 (by rwa [hWo.interior_eq])
  refine Subset.antisymm ?_ (hWc.subset_connectedComponentIn hw hWJ)
  have hwJ : w ∈ (frontier W)ᶜ := hWJ hw
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hWo
    ⟨w, mem_connectedComponentIn hwJ, hw⟩ ?_
  rintro z ⟨hzc, hzV⟩
  by_contra hzW
  exact connectedComponentIn_subset _ _ hzV ⟨hzc, by rwa [hWo.interior_eq]⟩

/-- A Jordan curve traversed once from a point of the curve: a path on `[0, 1]` that starts and ends at the point and
has the curve as image. -/
theorem exists_loop_image_eq {Γ : Set ℂ} (hΓ : IsJordanCurve Γ) {p : ℂ} (hp : p ∈ Γ) :
    ∃ f : ℝ → ℂ, ContinuousOn f (Icc 0 1) ∧ f '' Icc 0 1 = Γ ∧ f 0 = p ∧ f 1 = p := by
  obtain ⟨γ, hγc, -, rfl⟩ := hΓ
  obtain ⟨z₀, hz₀, rfl⟩ := hp
  have hcc : Continuous fun t : ℝ => Complex.exp (((2 * Real.pi * t - Real.pi : ℝ) : ℂ) * Complex.I) := by
    fun_prop
  have hn : ‖-z₀‖ = 1 := by rwa [norm_neg, ← mem_sphere_zero_iff_norm]
  have hus : ∀ t : ℝ, (-z₀) * Complex.exp (((2 * Real.pi * t - Real.pi : ℝ) : ℂ) * Complex.I) ∈
      sphere (0 : ℂ) 1 := fun t => by
    rw [mem_sphere_zero_iff_norm, norm_mul, hn, Complex.norm_exp_ofReal_mul_I, one_mul]
  have himg : (fun t : ℝ => (-z₀) * Complex.exp (((2 * Real.pi * t - Real.pi : ℝ) : ℂ) * Complex.I)) ''
      Icc 0 1 = sphere (0 : ℂ) 1 := by
    rw [show (fun t : ℝ => (-z₀) * Complex.exp (((2 * Real.pi * t - Real.pi : ℝ) : ℂ) * Complex.I)) =
      (fun z : ℂ => (-z₀) * z) ∘ fun t : ℝ => Complex.exp (((2 * Real.pi * t - Real.pi : ℝ) : ℂ) * Complex.I)
      from rfl, image_comp, jm_sphere_eq_image_Icc]
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      show (-z₀) * y ∈ sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, norm_mul, hn, mem_sphere_zero_iff_norm.1 hy, one_mul]
    · intro hz
      have hne : -z₀ ≠ 0 := by
        intro h
        rw [h, norm_zero] at hn
        exact zero_ne_one hn
      refine ⟨(-z₀)⁻¹ * z, ?_, mul_inv_cancel_left₀ hne z⟩
      rw [mem_sphere_zero_iff_norm, norm_mul, norm_inv, hn, mem_sphere_zero_iff_norm.1 hz]
      norm_num
  have e0 : Complex.exp (((2 * Real.pi * (0 : ℝ) - Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
    have : (((2 * Real.pi * (0 : ℝ) - Real.pi : ℝ) : ℂ) * Complex.I) = -(Real.pi * Complex.I) := by
      push_cast
      ring
    rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have e1 : Complex.exp (((2 * Real.pi * (1 : ℝ) - Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
    have : (((2 * Real.pi * (1 : ℝ) - Real.pi : ℝ) : ℂ) * Complex.I) = Real.pi * Complex.I := by
      push_cast
      ring
    rw [this, Complex.exp_pi_mul_I]
  refine ⟨fun t => γ ((-z₀) * Complex.exp (((2 * Real.pi * t - Real.pi : ℝ) : ℂ) * Complex.I)), ?_, ?_, ?_, ?_⟩
  · exact hγc.comp (continuous_const.mul hcc).continuousOn fun t _ => hus t
  · rw [← himg, image_image]
  · simp only [e0]
    congr 1
    ring
  · simp only [e1]
    congr 1
    ring

/-- The union of two Jordan curves with a common point is locally connected. -/
theorem isLocallyConnectedSet_union_of_isJordanCurve {Γ₁ Γ₂ : Set ℂ} (h₁ : IsJordanCurve Γ₁)
    (h₂ : IsJordanCurve Γ₂) {p : ℂ} (hp₁ : p ∈ Γ₁) (hp₂ : p ∈ Γ₂) : IsLocallyConnectedSet (Γ₁ ∪ Γ₂) := by
  obtain ⟨f₁, hf₁c, hf₁i, -, hf₁1⟩ := exists_loop_image_eq h₁ hp₁
  obtain ⟨f₂, hf₂c, hf₂i, hf₂0, -⟩ := exists_loop_image_eq h₂ hp₂
  classical
  let g : ℝ → ℂ := fun t => if t ≤ 1 then f₁ t else f₂ (t - 1)
  have hg1 : ∀ t ∈ Icc (0 : ℝ) 1, g t = f₁ t := fun t ht => by simp [g, ht.2]
  have hg2 : ∀ t ∈ Icc (1 : ℝ) 2, g t = f₂ (t - 1) := fun t ht => by
    by_cases h : t ≤ 1
    · have ht1 : t = 1 := le_antisymm h ht.1
      subst ht1
      simp [g, hf₁1, hf₂0]
    · simp [g, h]
  have hIcc : Icc (0 : ℝ) 2 = Icc 0 1 ∪ Icc 1 2 := (Icc_union_Icc_eq_Icc zero_le_one one_le_two).symm
  have hcont : ContinuousOn g (Icc 0 2) := by
    rw [hIcc]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact hf₁c.congr hg1
    · have hsh : ContinuousOn (fun t : ℝ => f₂ (t - 1)) (Icc 1 2) :=
        hf₂c.comp (continuous_id.sub continuous_const).continuousOn fun t ht =>
          ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact hsh.congr hg2
  have hshift : (fun t : ℝ => t - 1) '' Icc 1 2 = Icc 0 1 := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · intro hy
      exact ⟨y + 1, ⟨by linarith [hy.1], by linarith [hy.2]⟩, by ring⟩
  have himg : g '' Icc 0 2 = Γ₁ ∪ Γ₂ := by
    rw [hIcc, image_union, image_congr hg1, hf₁i,
      (image_congr hg2 : g '' Icc 1 2 = (fun t : ℝ => f₂ (t - 1)) '' Icc 1 2),
      show (fun t : ℝ => f₂ (t - 1)) = f₂ ∘ fun t : ℝ => t - 1 from rfl, image_comp, hshift, hf₂i]
  rw [← himg]
  exact isLocallyConnectedSet_image_Icc (by norm_num) hcont

/-- Two Jordan curves with at most one common point: the bounded side of one contains the bounded side of the other.
Here `U₁, E₁` and `U₂, E₂` are the two sides of the curves. -/
theorem subset_or_subset_of_subsingleton_inter {Γ₁ Γ₂ U₁ U₂ E₁ E₂ : Set ℂ} {w : ℂ}
    (hΓ₁ : IsJordanCurve Γ₁) (hsub : (Γ₁ ∩ Γ₂).Subsingleton)
    (hU₁o : IsOpen U₁) (hE₁o : IsOpen E₁) (hE₁u : ¬ IsBounded E₁) (hd₁ : Disjoint U₁ E₁)
    (hu₁ : Γ₁ᶜ = U₁ ∪ E₁) (hfE₁ : frontier E₁ = Γ₁) (hb₁ : IsBounded U₁)
    (hU₂o : IsOpen U₂) (hU₂c : IsPreconnected U₂) (hE₂o : IsOpen E₂) (hE₂c : IsPreconnected E₂)
    (hE₂u : ¬ IsBounded E₂) (hd₂ : Disjoint U₂ E₂) (hu₂ : Γ₂ᶜ = U₂ ∪ E₂) (hfE₂ : frontier E₂ = Γ₂)
    (hw₁ : w ∈ U₁) (hw₂ : w ∈ U₂) : U₂ ⊆ U₁ ∨ U₁ ⊆ U₂ := by
  have hE₁ne : E₁.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hE₁u (h ▸ isBounded_empty)
  obtain ⟨e, he⟩ := hE₁ne
  have heΓ : e ∉ Γ₁ := fun h => by
    have : e ∈ Γ₁ᶜ := by rw [hu₁]; exact Or.inr he
    exact this h
  have hP : ∃ q, Γ₁ \ Γ₂ = Γ₁ \ {q} := by
    by_cases h : (Γ₁ ∩ Γ₂).Nonempty
    · obtain ⟨q, hq⟩ := h
      refine ⟨q, ?_⟩
      ext z
      constructor
      · rintro ⟨hz1, hz2⟩
        exact ⟨hz1, fun hzq => hz2 (by rw [mem_singleton_iff.1 hzq]; exact hq.2)⟩
      · rintro ⟨hz1, hzq⟩
        exact ⟨hz1, fun hz2 => hzq (mem_singleton_iff.2 (hsub ⟨hz1, hz2⟩ hq))⟩
    · refine ⟨e, ?_⟩
      ext z
      constructor
      · rintro ⟨hz1, hz2⟩
        exact ⟨hz1, fun hze => heΓ (by rw [← mem_singleton_iff.1 hze]; exact hz1)⟩
      · rintro ⟨hz1, hze⟩
        exact ⟨hz1, fun hz2 => h ⟨z, hz1, hz2⟩⟩
  obtain ⟨q, hq⟩ := hP
  have hPc : IsPreconnected (Γ₁ \ Γ₂) := by
    rw [hq]
    exact jm_isPreconnected_diff_of_isJordanCurve hΓ₁ q
  have hPsub : Γ₁ \ Γ₂ ⊆ U₂ ∪ E₂ := fun z hz => by
    rw [← hu₂]
    exact hz.2
  have hU₁Γ : U₁ ⊆ Γ₁ᶜ := fun z hz => by rw [hu₁]; exact Or.inl hz
  have hU₂Γ : U₂ ⊆ Γ₂ᶜ := fun z hz => by rw [hu₂]; exact Or.inl hz
  have hE₂Γ : E₂ ⊆ Γ₂ᶜ := fun z hz => by rw [hu₂]; exact Or.inr hz
  rcases hPc.subset_or_subset hU₂o hE₂o hd₂ hPsub with hPU | hPE
  · right
    have hE₂Γ₁ : E₂ ⊆ Γ₁ᶜ := fun z hz hzΓ =>
      Set.disjoint_left.1 hd₂ (hPU ⟨hzΓ, hE₂Γ hz⟩) hz
    rcases hE₂c.subset_or_subset hU₁o hE₁o hd₁ (by rw [← hu₁]; exact hE₂Γ₁) with h | h
    · exact absurd (hb₁.subset h) hE₂u
    · intro z hz
      by_contra hz2
      by_cases hzΓ : z ∈ Γ₂
      · have hzc : z ∈ closure E₁ := by
          have : z ∈ closure E₂ := by
            rw [← hfE₂] at hzΓ
            exact frontier_subset_closure hzΓ
          exact closure_mono h this
        have hzf : z ∈ frontier E₁ :=
          ⟨hzc, by rw [hE₁o.interior_eq]; exact fun hzE => Set.disjoint_left.1 hd₁ hz hzE⟩
        rw [hfE₁] at hzf
        exact hU₁Γ hz hzf
      · have hz' : z ∈ Γ₂ᶜ := hzΓ
        rw [hu₂] at hz'
        rcases hz' with h2 | h2
        · exact hz2 h2
        · exact Set.disjoint_left.1 hd₁ hz (h h2)
  · left
    have hU₂Γ₁ : U₂ ⊆ Γ₁ᶜ := fun z hz hzΓ =>
      Set.disjoint_left.1 hd₂ hz (hPE ⟨hzΓ, hU₂Γ hz⟩)
    rcases hU₂c.subset_or_subset hU₁o hE₁o hd₁ (by rw [← hu₁]; exact hU₂Γ₁) with h | h
    · exact h
    · exact absurd (h hw₂) (Set.disjoint_left.1 hd₁ hw₁)

/-- **A component of the intersection of two Jordan domains is a Jordan domain.** Let `Γ₁, Γ₂` be Jordan curves with
bounded sides `U₁, U₂` and `w ∈ U₁ ∩ U₂`. The frontier of the component `W` of `U₁ ∩ U₂` containing `w` is a Jordan
curve, `W` is bounded, and `W` is the component of the complement of its frontier containing `w`. -/
theorem isJordanCurve_frontier_connectedComponentIn_inter {Γ₁ Γ₂ U₁ U₂ : Set ℂ} {x₁ x₂ w : ℂ}
    (hΓ₁ : IsJordanCurve Γ₁) (hΓ₂ : IsJordanCurve Γ₂)
    (hU₁ : U₁ = connectedComponentIn Γ₁ᶜ x₁) (hU₂ : U₂ = connectedComponentIn Γ₂ᶜ x₂)
    (hb₁ : IsBounded U₁) (hb₂ : IsBounded U₂) (hw : w ∈ U₁ ∩ U₂) :
    IsJordanCurve (frontier (connectedComponentIn (U₁ ∩ U₂) w)) ∧
      IsBounded (connectedComponentIn (U₁ ∩ U₂) w) ∧
      connectedComponentIn (frontier (connectedComponentIn (U₁ ∩ U₂) w))ᶜ w =
        connectedComponentIn (U₁ ∩ U₂) w := by
  obtain ⟨hU₁o, hU₁c, hf₁, E₁, hE₁o, -, hE₁u, hd₁, hu₁, hfE₁⟩ :=
    exists_complementary_sides hΓ₁ hU₁ hb₁ ⟨w, hw.1⟩
  obtain ⟨hU₂o, hU₂c, hf₂, E₂, hE₂o, hE₂c, hE₂u, hd₂, hu₂, hfE₂⟩ :=
    exists_complementary_sides hΓ₂ hU₂ hb₂ ⟨w, hw.2⟩
  have hU₁Γ : U₁ ⊆ Γ₁ᶜ := fun z hz => by rw [hu₁]; exact Or.inl hz
  have hU₂Γ : U₂ ⊆ Γ₂ᶜ := fun z hz => by rw [hu₂]; exact Or.inl hz
  have hWo : IsOpen (connectedComponentIn (U₁ ∩ U₂) w) := (hU₁o.inter hU₂o).connectedComponentIn
  have hWc : IsPreconnected (connectedComponentIn (U₁ ∩ U₂) w) := isPreconnected_connectedComponentIn
  have hwW : w ∈ connectedComponentIn (U₁ ∩ U₂) w := mem_connectedComponentIn hw
  have hWb : IsBounded (connectedComponentIn (U₁ ∩ U₂) w) :=
    hb₁.subset ((connectedComponentIn_subset _ _).trans inter_subset_left)
  suffices hJ : IsJordanCurve (frontier (connectedComponentIn (U₁ ∩ U₂) w)) by
    exact ⟨hJ, hWb, connectedComponentIn_compl_frontier_eq hWo hWc hwW⟩
  by_cases hsub : (Γ₁ ∩ Γ₂).Subsingleton
  · rcases subset_or_subset_of_subsingleton_inter hΓ₁ hsub hU₁o hE₁o hE₁u hd₁ hu₁ hfE₁ hb₁ hU₂o hU₂c hE₂o
      hE₂c hE₂u hd₂ hu₂ hfE₂ hw.1 hw.2 with h | h
    · rw [Set.inter_eq_right.2 h, hU₂c.connectedComponentIn hw.2, hf₂]
      exact hΓ₂
    · rw [Set.inter_eq_left.2 h, hU₁c.connectedComponentIn hw.1, hf₁]
      exact hΓ₁
  · obtain ⟨p, hp, q, hq, hpq⟩ := Set.not_subsingleton_iff.1 hsub
    have hc₁ := MatedCRTHarmonic.Planar.Schoenflies.isCompact_of_isJordanCurve hΓ₁
    have hc₂ := MatedCRTHarmonic.Planar.Schoenflies.isCompact_of_isJordanCurve hΓ₂
    have hKc : IsCompact (Γ₁ ∪ Γ₂) := hc₁.union hc₂
    have hK : IsConnected (Γ₁ ∪ Γ₂) :=
      ⟨⟨p, Or.inl hp.1⟩, (isPreconnected_of_isJordanCurve hΓ₁).union p hp.1 hp.2
        (isPreconnected_of_isJordanCurve hΓ₂)⟩
    have hKn : (Γ₁ ∪ Γ₂).Nontrivial := ⟨p, Or.inl hp.1, q, Or.inl hq.1, hpq⟩
    have hKlc : IsLocallyConnectedSet (Γ₁ ∪ Γ₂) :=
      isLocallyConnectedSet_union_of_isJordanCurve hΓ₁ hΓ₂ hp.1 hp.2
    have hcut : ∀ a : ℂ, ¬ IsCutPoint (Γ₁ ∪ Γ₂) a := by
      intro a ha
      refine ha.2 ?_
      obtain ⟨c, hc, hca⟩ : ∃ c ∈ Γ₁ ∩ Γ₂, c ≠ a := by
        by_cases h : p = a
        · exact ⟨q, hq, fun hqa => hpq (h.trans hqa.symm)⟩
        · exact ⟨p, hp, h⟩
      have hd : (Γ₁ ∪ Γ₂) \ {a} = (Γ₁ \ {a}) ∪ (Γ₂ \ {a}) := by
        ext z
        simp only [mem_sdiff, mem_union, mem_singleton_iff]
        tauto
      rw [hd]
      exact IsPreconnected.union c ⟨hc.1, hca⟩ ⟨hc.2, hca⟩
        (jm_isPreconnected_diff_of_isJordanCurve hΓ₁ a) (jm_isPreconnected_diff_of_isJordanCurve hΓ₂ a)
    have hwK : w ∈ (Γ₁ ∪ Γ₂)ᶜ := fun h => h.elim (hU₁Γ hw.1) (hU₂Γ hw.2)
    have hC : connectedComponentIn (Γ₁ ∪ Γ₂)ᶜ w ∈ connectedComponentsIn (Γ₁ ∪ Γ₂)ᶜ := ⟨w, hwK, rfl⟩
    have hJ := isJordanCurve_frontier_of_torhorst hKc hK hKn hKlc hcut hC
    have e₁ : connectedComponentIn Γ₁ᶜ w = U₁ :=
      ((connectedComponentIn_eq (hU₁ ▸ hw.1 : w ∈ connectedComponentIn Γ₁ᶜ x₁)).symm).trans hU₁.symm
    have e₂ : connectedComponentIn Γ₂ᶜ w = U₂ :=
      ((connectedComponentIn_eq (hU₂ ▸ hw.2 : w ∈ connectedComponentIn Γ₂ᶜ x₂)).symm).trans hU₂.symm
    have hWeq : connectedComponentIn (U₁ ∩ U₂) w = connectedComponentIn (Γ₁ ∪ Γ₂)ᶜ w := by
      refine Subset.antisymm ?_ ?_
      · refine isPreconnected_connectedComponentIn.subset_connectedComponentIn hwW ?_
        exact (connectedComponentIn_subset _ _).trans fun z hz hzK =>
          hzK.elim (hU₁Γ hz.1) (hU₂Γ hz.2)
      · have hV := (isPreconnected_connectedComponentIn : IsPreconnected (connectedComponentIn (Γ₁ ∪ Γ₂)ᶜ w))
        have hwV : w ∈ connectedComponentIn (Γ₁ ∪ Γ₂)ᶜ w := mem_connectedComponentIn hwK
        have hVK := connectedComponentIn_subset (Γ₁ ∪ Γ₂)ᶜ w
        have hV₁ : connectedComponentIn (Γ₁ ∪ Γ₂)ᶜ w ⊆ U₁ := by
          rw [← e₁]
          exact hV.subset_connectedComponentIn hwV fun z hz hzΓ => hVK hz (Or.inl hzΓ)
        have hV₂ : connectedComponentIn (Γ₁ ∪ Γ₂)ᶜ w ⊆ U₂ := by
          rw [← e₂]
          exact hV.subset_connectedComponentIn hwV fun z hz hzΓ => hVK hz (Or.inr hzΓ)
        exact hV.subset_connectedComponentIn hwV (subset_inter hV₁ hV₂)
    rw [hWeq]
    exact hJ

end MatedCRT
