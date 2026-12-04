import MatedCRT.FirstPass.Derived.InteriorIntervalLimitCrossing
import MatedCRT.FirstPass.Derived.InteriorIntervalPathExit
import MatedCRT.FirstPass.Derived.InteriorIntervalGridExit

/-!
# Grid exit laws for varying gap functions

Stage A (deterministic): the first grid exit of the paths `pₙ` from the open sets `{Dₙ > 0}` converges to the exit time
of the limit path `p` from `{D > 0}`, when `pₙ → p` and `Dₙ → D` (compact-open topologies), the mesh `d n → 0`, and the
limit path crosses (leaves `{D ≥ 0}` no later than `{D > 0}`). The exit time may be `⊤`. The law version follows by
Skorokhod representation.
-/

set_option autoImplicit false

open Filter MarkovProcess MeasureTheory Metric Set
open _root_.HarmonicBalls
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace MatedCRT

/-! ### The real functional core -/

/-- Before the exit time of `g` from `Ioi 0`, the approximating functions are positive on `[0, t]` eventually. -/
private theorem eventually_pos_of_lt_pathExitTime {g : C(ℝ≥0, ℝ)} {gₙ : ℕ → C(ℝ≥0, ℝ)}
    (hg : Tendsto gₙ atTop (𝓝 g)) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < pathExitTime (Ioi (0 : ℝ)) ⇑g) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc (0 : ℝ≥0) t, 0 < gₙ n s := by
  have hpos : ∀ s ∈ Icc (0 : ℝ≥0) t, 0 < g s := fun s hs =>
    GapExit.mem_of_lt_pathExitTime (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs.2) ht)
  exact hg.eventually ((isOpen_setOf_forall_Icc_pos t).mem_nhds hpos)

/-- A crossing function is negative on an interval strictly before any time later than its exit time. -/
private theorem exists_Icc_eventually_neg {g : C(ℝ≥0, ℝ)} {gₙ : ℕ → C(ℝ≥0, ℝ)}
    (hg : Tendsto gₙ atTop (𝓝 g))
    (hcross : pathExitTime (Ici (0 : ℝ)) ⇑g ≤ pathExitTime (Ioi (0 : ℝ)) ⇑g) {t : ℝ≥0}
    (ht : pathExitTime (Ioi (0 : ℝ)) ⇑g < t) :
    ∃ u v : ℝ≥0, u < v ∧ v < t ∧ ∀ᶠ n in atTop, ∀ s ∈ Icc u v, gₙ n s < 0 := by
  obtain ⟨s, hst, hs⟩ := GapExit.exists_lt_of_pathExitTime_lt (hcross.trans_lt ht)
  have hneg : g s < 0 := not_le.1 hs
  have hO : {s' : ℝ≥0 | g s' < 0} ∈ 𝓝[>] s :=
    nhdsWithin_le_nhds ((isOpen_lt g.continuous continuous_const).mem_nhds hneg)
  obtain ⟨w, hw, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hO
  have hst' : s < t := ENNReal.coe_lt_coe.1 hst
  obtain ⟨u, hu1, hu2⟩ := exists_between (lt_min (mem_Ioi.1 hw) hst')
  obtain ⟨v, hv1, hv2⟩ := exists_between hu2
  refine ⟨u, v, hv1, hv2.trans_le (min_le_right _ _), ?_⟩
  have hmaps : MapsTo g (Icc u v) (Iio (0 : ℝ)) := fun s' hs' =>
    hsub ⟨hu1.trans_le hs'.1, hs'.2.trans (hv2.le.trans (min_le_left _ _))⟩
  exact hg.eventually ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc isOpen_Iio).mem_nhds hmaps)
    |>.mono fun n hn s' hs' => hn hs'

/-- **Grid exit times of locally uniformly convergent real functions.** -/
theorem tendsto_gridExit_of_real {g : C(ℝ≥0, ℝ)} {gₙ : ℕ → C(ℝ≥0, ℝ)} (hg : Tendsto gₙ atTop (𝓝 g))
    {d : ℕ → ℝ≥0} (hd : ∀ n, 0 < d n) (hmesh : Tendsto d atTop (𝓝 0))
    (hcross : pathExitTime (Ici (0 : ℝ)) ⇑g ≤ pathExitTime (Ioi (0 : ℝ)) ⇑g) :
    Tendsto (fun n => (vExitTime {j : ℤ | 0 < gₙ n ((j.toNat : ℝ≥0) * d n)}
      (fun k : ℕ => (k : ℤ)) : ℝ≥0∞) * (d n : ℝ≥0∞)) atTop (𝓝 (pathExitTime (Ioi (0 : ℝ)) ⇑g)) := by
  classical
  have hprefix : ∀ t : ℝ≥0, (t : ℝ≥0∞) < pathExitTime (Ioi (0 : ℝ)) ⇑g →
      ∀ᶠ n in atTop, ∀ k : ℕ, (k : ℝ≥0) * d n ≤ t →
        (k : ℤ) ∈ {j : ℤ | 0 < gₙ n ((j.toNat : ℝ≥0) * d n)} := by
    intro t ht
    filter_upwards [eventually_pos_of_lt_pathExitTime hg ht] with n hn k hk
    simpa only [Int.toNat_natCast, mem_ofPred_eq] using hn ((k : ℝ≥0) * d n) ⟨zero_le, hk⟩
  by_cases hτ : pathExitTime (Ioi (0 : ℝ)) ⇑g = ⊤
  · rw [hτ]
    refine ENNReal.tendsto_nhds_top_iff_nnreal.2 fun t => ?_
    filter_upwards [hprefix t (by rw [hτ]; exact ENNReal.coe_lt_top)] with n hn
    rcases eq_or_ne (vExitTime {j : ℤ | 0 < gₙ n ((j.toNat : ℝ≥0) * d n)} (fun k : ℕ => (k : ℤ))) ⊤ with hk | hk
    · rw [hk]
      simp [(hd n).ne']
    · obtain ⟨k, hk'⟩ := ENat.ne_top_iff_exists.mp hk
      have hout := ((FirstPass36.H2.vExitTime_eq_coe_iff_spec _ _ k).mp hk'.symm).1
      have hkt : t < (k : ℝ≥0) * d n := lt_of_not_ge fun h => hout (hn k h)
      rw [← hk', ENat.toENNReal_coe, ← ENNReal.coe_natCast, ← ENNReal.coe_mul]
      exact ENNReal.coe_lt_coe.2 hkt
  · obtain ⟨τ, hτ'⟩ : ∃ τ : ℝ≥0, pathExitTime (Ioi (0 : ℝ)) ⇑g = τ :=
      ⟨_, (ENNReal.coe_toNNReal hτ).symm⟩
    rw [hτ']
    refine tendsto_gridExitTime (A := fun n => {j : ℤ | 0 < gₙ n ((j.toNat : ℝ≥0) * d n)})
      (x := fun _ k => (k : ℤ)) hd hmesh ?_ ?_
    · intro t ht
      exact hprefix t (by rw [hτ']; exact ENNReal.coe_lt_coe.2 ht)
    · intro t ht
      obtain ⟨u, v, huv, hvt, hev⟩ :=
        exists_Icc_eventually_neg hg hcross (t := t) (by rw [hτ']; exact ENNReal.coe_lt_coe.2 ht)
      refine ⟨u, v, huv, hvt, ?_⟩
      filter_upwards [hev] with n hn k hk hmem
      have h1 := hn ((k : ℝ≥0) * d n) hk
      have h2 : 0 < gₙ n ((k : ℝ≥0) * d n) := by
        simpa only [Int.toNat_natCast, mem_ofPred_eq] using hmem
      exact absurd h1 (not_lt.2 h2.le)

/-! ### The path functional -/

/-- **Grid exit times converge to the exit time from `{D > 0}` along crossing paths, also when the exit time is `⊤`.** -/
theorem tendsto_interiorPathGridExit_of_gap {D : C(ℂ, ℝ)} {Dₙ : ℕ → C(ℂ, ℝ)}
    (hD : Tendsto Dₙ atTop (𝓝 D))
    {d : ℕ → ℝ≥0} (hd : ∀ n, 0 < d n) (hmesh : Tendsto d atTop (𝓝 0))
    {p : ContinuousPath ℂ} {pₙ : ℕ → ContinuousPath ℂ} (hp : Tendsto pₙ atTop (𝓝 p))
    (hcross : ContinuousPath.exitTime {w | 0 ≤ D w} p ≤ ContinuousPath.exitTime (gapDomain D) p) :
    Tendsto (fun n => interiorPathGridExit (d n) (gapDomain (Dₙ n)) (pₙ n)) atTop
      (𝓝 (ContinuousPath.exitTime (gapDomain D) p)) := by
  have hc : Tendsto (fun n => (Dₙ n).comp (pₙ n)) atTop (𝓝 (D.comp p)) :=
    (ContinuousMap.continuous_comp'.tendsto (p, D)).comp (hp.prodMk_nhds hD)
  have hcr : pathExitTime (Ici (0 : ℝ)) ⇑(D.comp p) ≤ pathExitTime (Ioi (0 : ℝ)) ⇑(D.comp p) := by
    rw [← exitTime_setOf_nonneg, ← exitTime_gapDomain]
    exact hcross
  exact tendsto_gridExit_of_real hc hd hmesh hcr

/-- The same, when the mesh is positive only eventually. -/
theorem tendsto_interiorPathGridExit_of_gap_of_eventually {D : C(ℂ, ℝ)} {Dₙ : ℕ → C(ℂ, ℝ)}
    (hD : Tendsto Dₙ atTop (𝓝 D))
    {d : ℕ → ℝ≥0} (hd : ∀ᶠ n in atTop, 0 < d n) (hmesh : Tendsto d atTop (𝓝 0))
    {p : ContinuousPath ℂ} {pₙ : ℕ → ContinuousPath ℂ} (hp : Tendsto pₙ atTop (𝓝 p))
    (hcross : ContinuousPath.exitTime {w | 0 ≤ D w} p ≤ ContinuousPath.exitTime (gapDomain D) p) :
    Tendsto (fun n => interiorPathGridExit (d n) (gapDomain (Dₙ n)) (pₙ n)) atTop
      (𝓝 (ContinuousPath.exitTime (gapDomain D) p)) := by
  classical
  let d' : ℕ → ℝ≥0 := fun n => if 0 < d n then d n else 1
  have hd' : ∀ n, 0 < d' n := fun n => by
    by_cases h : 0 < d n <;> simp [d', h]
  have heq : ∀ᶠ n in atTop, d' n = d n := hd.mono fun n h => if_pos h
  have hmesh' : Tendsto d' atTop (𝓝 0) := hmesh.congr' (heq.mono fun n h => h.symm)
  exact (tendsto_interiorPathGridExit_of_gap hD hd' hmesh' hp hcross).congr'
    (heq.mono fun n h => by rw [h])

/-! ### The law version -/

/-- The grid exit from `{D > 0}` is Borel in the path. -/
theorem measurable_gridExit_of_gap (d : ℝ≥0) (D : C(ℂ, ℝ)) :
    Measurable (interiorPathGridExit d (gapDomain D)) :=
  (measurable_interiorPathGridExit d).comp (measurable_const.prodMk measurable_id)

/-- The exit time from `{D > 0}` is Borel in the path. -/
theorem measurable_exitTime_of_gap (D : C(ℂ, ℝ)) :
    Measurable (ContinuousPath.exitTime (gapDomain D)) :=
  measurable_exitTime_gapDomain.comp (measurable_const.prodMk measurable_id)

/-- **Integrals of bounded continuous functions of the grid exit converge**, for varying gap functions, along a
weakly convergent sequence of path laws whose limit crosses almost surely. -/
theorem tendsto_integral_gridExit_of_gap {D : C(ℂ, ℝ)} {Dₙ : ℕ → C(ℂ, ℝ)} (hD : Tendsto Dₙ atTop (𝓝 D))
    {d : ℕ → ℝ≥0} (hd : ∀ᶠ n in atTop, 0 < d n) (hmesh : Tendsto d atTop (𝓝 0))
    {P : ProbabilityMeasure (ContinuousPath ℂ)} {Pₙ : ℕ → ProbabilityMeasure (ContinuousPath ℂ)}
    (hP : Tendsto Pₙ atTop (𝓝 P))
    (hcross : ∀ᵐ p ∂(P : Measure (ContinuousPath ℂ)),
      ContinuousPath.exitTime {w | 0 ≤ D w} p ≤ ContinuousPath.exitTime (gapDomain D) p)
    (g : ℝ≥0∞ →ᵇ ℝ) :
    Tendsto (fun n => ∫ p, g (interiorPathGridExit (d n) (gapDomain (Dₙ n)) p)
        ∂(Pₙ n : Measure (ContinuousPath ℂ))) atTop
      (𝓝 (∫ p, g (ContinuousPath.exitTime (gapDomain D) p) ∂(P : Measure (ContinuousPath ℂ)))) := by
  have : PolishSpace (ContinuousPath ℂ) := LatticeProb.polishSpace_continuousMap ℝ≥0 ℂ
  obtain ⟨Ω, _, _, Q, hQ, Y, Y₀, hY, hY₀, hmap, hmap₀, hlim⟩ :=
    LQGMetric.DFGPS.L217.exists_skorokhod_representation_sb hP
  have := hQ
  have hcross' := ae_of_ae_map hY₀.aemeasurable (hmap₀.symm ▸ hcross)
  have hgrid : ∀ n, Measurable (interiorPathGridExit (d n) (gapDomain (Dₙ n))) := fun n =>
    measurable_gridExit_of_gap (d n) (Dₙ n)
  have hexit := measurable_exitTime_of_gap D
  have htests (n : ℕ) :
      (∫ p, g (interiorPathGridExit (d n) (gapDomain (Dₙ n)) p) ∂(Pₙ n : Measure (ContinuousPath ℂ))) =
        ∫ ω, g (interiorPathGridExit (d n) (gapDomain (Dₙ n)) (Y n ω)) ∂Q := by
    rw [← hmap n]
    exact integral_map (hY n).aemeasurable
      (g.continuous.measurable.comp (hgrid n)).aestronglyMeasurable
  have htest :
      (∫ p, g (ContinuousPath.exitTime (gapDomain D) p) ∂(P : Measure (ContinuousPath ℂ))) =
        ∫ ω, g (ContinuousPath.exitTime (gapDomain D) (Y₀ ω)) ∂Q := by
    rw [← hmap₀]
    exact integral_map hY₀.aemeasurable (g.continuous.measurable.comp hexit).aestronglyMeasurable
  simp only [htests, htest]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
    (fun n => (g.continuous.measurable.comp ((hgrid n).comp (hY n))).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun ω => g.norm_coe_le_norm _) ?_
  filter_upwards [hcross'] with ω hω
  exact (g.continuous.tendsto _).comp
    (tendsto_interiorPathGridExit_of_gap_of_eventually hD hd hmesh (hlim ω) hω)

/-- **Weak convergence of the grid exit laws for varying gap functions.** -/
theorem tendsto_gridExitLaw_of_gap {D : C(ℂ, ℝ)} {Dₙ : ℕ → C(ℂ, ℝ)} (hD : Tendsto Dₙ atTop (𝓝 D))
    {d : ℕ → ℝ≥0} (hd : ∀ n, 0 < d n) (hmesh : Tendsto d atTop (𝓝 0))
    {P : ProbabilityMeasure (ContinuousPath ℂ)} {Pₙ : ℕ → ProbabilityMeasure (ContinuousPath ℂ)}
    (hP : Tendsto Pₙ atTop (𝓝 P))
    (hcross : ∀ᵐ p ∂(P : Measure (ContinuousPath ℂ)),
      ContinuousPath.exitTime {w | 0 ≤ D w} p ≤ ContinuousPath.exitTime (gapDomain D) p) :
    Tendsto (fun n => (Pₙ n).map (interiorPathGridExit (d n) (gapDomain (Dₙ n))))
      atTop (𝓝 (P.map (ContinuousPath.exitTime (gapDomain D)))) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  have hl : (∫ t, g t ∂(P.map (ContinuousPath.exitTime (gapDomain D)) : Measure ℝ≥0∞)) =
      ∫ p, g (ContinuousPath.exitTime (gapDomain D) p) ∂(P : Measure (ContinuousPath ℂ)) := by
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map (measurable_exitTime_of_gap D).aemeasurable g.continuous.measurable.aestronglyMeasurable]
  have hn : ∀ n, (∫ t, g t ∂((Pₙ n).map (interiorPathGridExit (d n) (gapDomain (Dₙ n))) :
      Measure ℝ≥0∞)) =
      ∫ p, g (interiorPathGridExit (d n) (gapDomain (Dₙ n)) p) ∂(Pₙ n : Measure (ContinuousPath ℂ)) := by
    intro n
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map (measurable_gridExit_of_gap (d n) (Dₙ n)).aemeasurable
        g.continuous.measurable.aestronglyMeasurable]
  simp only [hl, hn]
  exact tendsto_integral_gridExit_of_gap hD (Eventually.of_forall hd) hmesh hP hcross g

end MatedCRT
