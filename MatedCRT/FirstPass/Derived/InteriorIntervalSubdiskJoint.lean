import MatedCRT.FirstPass.Derived.InteriorIntervalLimitCrossing
import MatedCRT.FirstPass.Derived.InteriorIntervalPathExit
import MatedCRT.FirstPass.Derived.InteriorIntervalGridExit
import MatedCRT.FirstPass.Derived.InteriorIntervalSubdiskKernel
import MatedCRT.FirstPass.Derived.WindowChartBGIndependence
import MatedCRT.FirstPass.Derived.FixedMarginalAdjoin

/-!
# Grid exit laws for varying gap functions

Stage A (deterministic): the first grid exit of the paths `pₙ` from the open sets `{Dₙ > 0}` converges to the exit time
of the limit path `p` from `{D > 0}`, when `pₙ → p` and `Dₙ → D` (compact-open topologies), the mesh `d n → 0`, and the
limit path crosses (leaves `{D ≥ 0}` no later than `{D > 0}`). The exit time may be `⊤`. The law version follows by
Skorokhod representation.
-/

set_option autoImplicit false

open Filter MarkovProcess MeasureTheory ProbabilityTheory Metric Set
open _root_.HarmonicBalls
open scoped ENNReal NNReal Topology BoundedContinuousFunction Distributions
open MatedCRT.FirstPass.Derived (LQGData)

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
  have heq : ∀ᶠ n in atTop, d' n = d n := hd.mono fun n h => ite_eq_left h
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

/-! ### Stage B: the coordinates of one window -/

/-- The grid exit law at mesh `d` of the path law `K (η u)` from the subdisk `{interiorSubdiskGap > 0}`. -/
noncomputable def gridExitLawAt (d : ℝ≥0) (a u b r : ℝ) (hr : 0 < r) (hr1 : r < 1) (η : C(ℝ, ℂ))
    (K : PathLawFamily) : ProbabilityMeasure ℝ≥0∞ :=
  (K (η u)).map (interiorPathGridExit d (gapDomain (interiorSubdiskGap a u b r hr hr1 η)))

/-- The exit time law of the path law `K (η u)` from the subdisk `{interiorSubdiskGap > 0}`. -/
noncomputable def limitExitLawAt (a u b r : ℝ) (hr : 0 < r) (hr1 : r < 1) (η : C(ℝ, ℂ))
    (K : PathLawFamily) : ProbabilityMeasure ℝ≥0∞ :=
  (K (η u)).map (ContinuousPath.exitTime (gapDomain (interiorSubdiskGap a u b r hr hr1 η)))

/-- The coordinates adjoined for one window: the chart field coordinates and the gap function of the subdisk. -/
abbrev SubdiskData (A : Finset 𝓓(unitDiscOpens, ℝ)) : Type := (A → ℝ) × C(ℂ, ℝ)

/-- The adjoined coordinates of the subdisk of the window `(a, u, b)`, read off (field coordinates, `E`, curve). -/
noncomputable def subdiskData (γ a u b r : ℝ) (hr : 0 < r) (hr1 : r < 1) (A : Finset 𝓓(unitDiscOpens, ℝ))
    (x : JointSampleData) : SubdiskData A :=
  (fun i => interiorSubdiskChartField γ a u b r (LQGMetric.pairJInv ⊤ x.1.1, x.2) i,
    interiorSubdiskGap a u b r hr hr1 x.2)

theorem measurable_subdiskData (γ a u b r : ℝ) (hr : 0 < r) (hr1 : r < 1) (A : Finset 𝓓(unitDiscOpens, ℝ)) :
    Measurable (subdiskData γ a u b r hr hr1 A) := by
  have hf : Measurable fun x : JointSampleData =>
      interiorSubdiskChartField γ a u b r (LQGMetric.pairJInv ⊤ x.1.1, x.2) :=
    (measurable_interiorSubdiskChartField γ a u b hr hr1).comp
      (((LQGMetric.measurable_pairJInv ⊤).comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
  exact (Measurable.of_eval fun (i : A) => (measurable_pi_apply (i : 𝓓(unitDiscOpens, ℝ))).comp hf).prodMk
    ((measurable_interiorSubdiskGap a u b r hr hr1).comp measurable_snd)

/-- The finite coordinates of the grid exit law at mesh `d` from the start `q.2 (q.1.2 u)`, read off the sample `q`
and the adjoined coordinates `y`. -/
noncomputable def gridCoordsAdj {A : Finset 𝓓(unitDiscOpens, ℝ)} (B : Finset (ℝ≥0∞ →ᵇ ℝ)) (d : ℝ≥0) (u : ℝ)
    (q : JointSample) (y : SubdiskData A) : (A → ℝ) × (B → ℝ) :=
  (y.1, fun g => ∫ p, g.1 (interiorPathGridExit d (gapDomain y.2) p) ∂(q.2 (q.1.2 u) : Measure (ContinuousPath ℂ)))

/-- The finite coordinates of the exit time law from the start `q.2 (q.1.2 u)`. -/
noncomputable def limitCoordsAdj {A : Finset 𝓓(unitDiscOpens, ℝ)} (B : Finset (ℝ≥0∞ →ᵇ ℝ)) (u : ℝ)
    (q : JointSample) (y : SubdiskData A) : (A → ℝ) × (B → ℝ) :=
  (y.1, fun g => ∫ p, g.1 (ContinuousPath.exitTime (gapDomain y.2) p) ∂(q.2 (q.1.2 u) : Measure (ContinuousPath ℂ)))

/-- The integrals of a bounded continuous function of a Borel functional of `(D, path)` under varying path laws are
Borel. -/
theorem measurable_integral_comp_exit {P : Type*} [MeasurableSpace P]
    {μf : P → ProbabilityMeasure (ContinuousPath ℂ)} {Df : P → C(ℂ, ℝ)}
    (hμ : Measurable μf) (hD : Measurable Df) {Fn : C(ℂ, ℝ) × ContinuousPath ℂ → ℝ≥0∞} (hFn : Measurable Fn)
    (g : ℝ≥0∞ →ᵇ ℝ) :
    Measurable fun p => ∫ x, g (Fn (Df p, x)) ∂(μf p : Measure (ContinuousPath ℂ)) := by
  let κ : Kernel P (ContinuousPath ℂ) :=
    ⟨fun p => (μf p : Measure (ContinuousPath ℂ)), measurable_subtype_coe.comp hμ⟩
  have : IsMarkovKernel κ := ⟨fun p => by
    show IsProbabilityMeasure (μf p : Measure (ContinuousPath ℂ))
    infer_instance⟩
  have hG : Measurable fun q : P × ContinuousPath ℂ => g (Fn (Df q.1, q.2)) :=
    g.continuous.measurable.comp (hFn.comp ((hD.comp measurable_fst).prodMk measurable_snd))
  exact (hG.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

/-- The path law at the marked point is Borel in the sample. -/
theorem measurable_marked_law (u : ℝ) :
    Measurable fun q : JointSample => (q.2 (q.1.2 u) : ProbabilityMeasure (ContinuousPath ℂ)) :=
  (continuous_eval.comp (continuous_snd.prodMk
    ((continuous_eval_const u).comp (continuous_snd.comp continuous_fst)))).measurable

theorem measurable_gridCoordsAdj {A : Finset 𝓓(unitDiscOpens, ℝ)} (B : Finset (ℝ≥0∞ →ᵇ ℝ)) (d : ℝ≥0) (u : ℝ) :
    Measurable fun w : JointSample × SubdiskData A => gridCoordsAdj B d u w.1 w.2 := by
  refine Measurable.prodMk (measurable_fst.comp measurable_snd) (Measurable.of_eval fun g => ?_)
  exact measurable_integral_comp_exit (μf := fun w : JointSample × SubdiskData A => (w.1.2 (w.1.1.2 u) :
      ProbabilityMeasure (ContinuousPath ℂ))) ((measurable_marked_law u).comp measurable_fst)
    (measurable_snd.comp measurable_snd) (measurable_interiorPathGridExit d) g.1

theorem measurable_limitCoordsAdj {A : Finset 𝓓(unitDiscOpens, ℝ)} (B : Finset (ℝ≥0∞ →ᵇ ℝ)) (u : ℝ) :
    Measurable fun w : JointSample × SubdiskData A => limitCoordsAdj B u w.1 w.2 := by
  refine Measurable.prodMk (measurable_fst.comp measurable_snd) (Measurable.of_eval fun g => ?_)
  exact measurable_integral_comp_exit (μf := fun w : JointSample × SubdiskData A => (w.1.2 (w.1.1.2 u) :
      ProbabilityMeasure (ContinuousPath ℂ))) ((measurable_marked_law u).comp measurable_fst)
    (measurable_snd.comp measurable_snd) measurable_exitTime_gapDomain g.1

/-- **Convergence of the coordinates of one window.** -/
theorem tendsto_gridCoordsAdj {A : Finset 𝓓(unitDiscOpens, ℝ)} (B : Finset (ℝ≥0∞ →ᵇ ℝ)) (u : ℝ)
    {d : ℕ → ℝ≥0} (hd : ∀ᶠ n in atTop, 0 < d n) (hmesh : Tendsto d atTop (𝓝 0))
    {w : ℕ → JointSample × SubdiskData A} {w₀ : JointSample × SubdiskData A} (hw : Tendsto w atTop (𝓝 w₀))
    (hcross : ∀ᵐ p ∂(w₀.1.2 (w₀.1.1.2 u) : Measure (ContinuousPath ℂ)),
      ContinuousPath.exitTime {z | 0 ≤ w₀.2.2 z} p ≤ ContinuousPath.exitTime (gapDomain w₀.2.2) p) :
    Tendsto (fun k => gridCoordsAdj B (d k) u (w k).1 (w k).2) atTop (𝓝 (limitCoordsAdj B u w₀.1 w₀.2)) := by
  refine Tendsto.prodMk_nhds (((continuous_fst.comp continuous_snd).tendsto w₀).comp hw) ?_
  refine tendsto_pi_nhds.2 fun g => ?_
  have hD : Tendsto (fun k => (w k).2.2) atTop (𝓝 w₀.2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto w₀).comp hw
  have hP : Tendsto (fun k => (w k).1.2 ((w k).1.1.2 u)) atTop (𝓝 (w₀.1.2 (w₀.1.1.2 u))) :=
    ((continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
      ((continuous_eval_const u).comp (continuous_snd.comp (continuous_fst.comp continuous_fst))))).tendsto w₀).comp hw
  exact tendsto_integral_gridExit_of_gap hD hd hmesh hP hcross g.1

theorem gridCoordsAdj_subdiskData (γ a u b r : ℝ) (hr : 0 < r) (hr1 : r < 1) (A : Finset 𝓓(unitDiscOpens, ℝ))
    (B : Finset (ℝ≥0∞ →ᵇ ℝ)) (d : ℝ≥0) (q : JointSample) :
    gridCoordsAdj B d u q (subdiskData γ a u b r hr hr1 A q.1) =
      finCoords A B (interiorSubdiskChartField γ a u b r (LQGMetric.pairJInv ⊤ q.1.1.1, q.1.2),
        gridExitLawAt d a u b r hr hr1 q.1.2 q.2) :=
  Prod.ext rfl (funext fun g => (integral_map (measurable_gridExit_of_gap d _).aemeasurable
    g.1.continuous.measurable.aestronglyMeasurable).symm)

theorem limitCoordsAdj_subdiskData (γ a u b r : ℝ) (hr : 0 < r) (hr1 : r < 1) (A : Finset 𝓓(unitDiscOpens, ℝ))
    (B : Finset (ℝ≥0∞ →ᵇ ℝ)) (q : JointSample) :
    limitCoordsAdj B u q (subdiskData γ a u b r hr hr1 A q.1) =
      finCoords A B (interiorSubdiskChartField γ a u b r (LQGMetric.pairJInv ⊤ q.1.1.1, q.1.2),
        limitExitLawAt a u b r hr hr1 q.1.2 q.2) :=
  Prod.ext rfl (funext fun g => (integral_map (measurable_exitTime_of_gap _).aemeasurable
    g.1.continuous.measurable.aestronglyMeasurable).symm)

/-- The reciprocal mesh `(toNNReal m)⁻¹` is eventually positive and tends to `0` when `m → ∞`. -/
theorem tendsto_inv_toNNReal {m : ℕ → ℝ} (hm : Tendsto m atTop atTop) :
    (∀ᶠ n in atTop, 0 < (Real.toNNReal (m n))⁻¹) ∧ Tendsto (fun n => (Real.toNNReal (m n))⁻¹) atTop (𝓝 0) := by
  refine ⟨(hm.eventually_gt_atTop 0).mono fun n h => ?_, ?_⟩
  · exact inv_pos.2 (Real.toNNReal_pos.2 h)
  · rw [← NNReal.tendsto_coe]
    simp only [NNReal.coe_inv, Real.coe_toNNReal', NNReal.coe_zero]
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun n => le_max_left _ _) hm)

/-! ### Stage B: the joint convergence -/

/-- **Joint convergence of the subdisk coordinates of two windows.** The finite coordinates of the two pairs
(subdisk chart field, grid exit law of the interpolated walk law at the marked point from the subdisk) converge jointly
in law to those of the two pairs (subdisk chart field, exit time law of the limiting path law at the marked point from
the subdisk), under a joint limit `ν''` that is almost surely a linear time change of the Liouville Brownian law field.
The mesh of the grid is `(m_{ε_n})⁻¹`, which tends to `0` by `hmε`. -/
theorem tendsto_integral_subdisk_joint {𝒮 : SpaceFillingSLEModel} (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (Ω : Type) [MeasurableSpace Ω] (S : MatedCRTEnv Ω) (hS : S.IsValid 𝒮 γ)
    (η' : Ω → C(ℝ, ℂ)) (hη' : Measurable η') (hae : ∀ᵐ ω ∂S.P, ⇑(η' ω) = S.η ω)
    (H : Ω → LQGMetric.DistC) (hH : Measurable H)
    (hrep : ∀ᵐ ω ∂S.P, ∀ φ : LQGMetric.TestC, S.hC ω φ = H ω φ)
    (E : Ω → LQGData) (hE : Measurable E) (ε : ℕ → ℝ) (hε0 : ∀ n, 0 < ε n) (_hε : Tendsto ε atTop (𝓝 0))
    (hmε : Tendsto (fun n => S.mε (ε n)) atTop atTop)
    (ν'' : Measure JointSample) (hν'' : IsProbabilityMeasure ν'')
    (hconv : ∀ f : JointSample →ᵇ ℝ,
      Tendsto (fun n => ∫ ω, f (((LQGMetric.pairJ ⊤ (H ω), E ω), η' ω), interpWalkLaw S η' (ε n) ω) ∂S.P)
        atTop (𝓝 (∫ q, f q ∂ν'')))
    (hspeed : ∀ᵐ q ∂ν'', ∃ c : ℝ≥0, c ≠ 0 ∧
      ∀ z, q.2 z = LatticeProb.timeScalePathKernel c (lbmPathLawField γ q.1.1.1) z)
    (a u b a' u' b' : ℝ) (_ : a < u) (_ : u < b) (_ : b < a') (_ : a' < u') (_ : u' < b')
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (A A' : Finset 𝓓(unitDiscOpens, ℝ)) (B B' : Finset (ℝ≥0∞ →ᵇ ℝ))
    (Φ : ((A → ℝ) × (B → ℝ)) × ((A' → ℝ) × (B' → ℝ)) →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, Φ
        (finCoords A B (interiorSubdiskChartField γ a u b r (H ω, η' ω),
            gridExitLawAt (Real.toNNReal (S.mε (ε n)))⁻¹ a u b r hr hr1 (η' ω) (interpWalkLaw S η' (ε n) ω)),
          finCoords A' B' (interiorSubdiskChartField γ a' u' b' r (H ω, η' ω),
            gridExitLawAt (Real.toNNReal (S.mε (ε n)))⁻¹ a' u' b' r hr hr1 (η' ω)
              (interpWalkLaw S η' (ε n) ω))) ∂S.P)
      atTop (𝓝 (∫ q, Φ
        (finCoords A B (interiorSubdiskChartField γ a u b r (LQGMetric.pairJInv ⊤ q.1.1.1, q.1.2),
            limitExitLawAt a u b r hr hr1 q.1.2 q.2),
          finCoords A' B' (interiorSubdiskChartField γ a' u' b' r (LQGMetric.pairJInv ⊤ q.1.1.1, q.1.2),
            limitExitLawAt a' u' b' r hr hr1 q.1.2 q.2)) ∂ν'')) := by
  classical
  have hPP := hS.isProbabilityMeasure
  have hνν := hν''
  have : PolishSpace C(ℝ, ℂ) := LatticeProb.polishSpace_continuousMap ℝ ℂ
  have : PolishSpace C(ℂ, ℂ) := LatticeProb.polishSpace_continuousMap ℂ ℂ
  have : PolishSpace C(ℂ, ℝ) := LatticeProb.polishSpace_continuousMap ℂ ℝ
  have : PolishSpace PathLawFamily :=
    LatticeProb.polishSpace_continuousMap ℂ (ProbabilityMeasure (ContinuousPath ℂ))
  -- the first marginal and the joint samples at level `ε n`
  let data : Ω → JointSampleData := fun ω => ((LQGMetric.pairJ ⊤ (H ω), E ω), η' ω)
  have hdata : Measurable data := ((measurable_pairJ_top.comp hH).prodMk hE).prodMk hη'
  have : SecondCountableTopology JointSample := inferInstance
  have : SecondCountableTopology (SubdiskData A × SubdiskData A') := inferInstance
  have : OpensMeasurableSpace (JointSample × (SubdiskData A × SubdiskData A')) := inferInstance
  let Zn : ℕ → Ω → JointSample := fun n ω => (data ω, interpWalkLaw S η' (ε n) ω)
  have hZ : ∀ n, AEMeasurable (Zn n) S.P := fun n =>
    hdata.aemeasurable.prodMk (aemeasurable_interpWalkLaw hS hη' hae (hε0 n))
  have hνP : ∀ n, IsProbabilityMeasure (S.P.map (Zn n)) := fun n =>
    (Measure.isProbabilityMeasure_map_iff (hZ n)).2 inferInstance
  have hmarg : ν''.map Prod.fst = S.P.map data :=
    FirstPass.Derived.map_fst_eq_map_of_tendsto_integral hdata hconv
  have hνμ : ∀ n, (S.P.map (Zn n)).map Prod.fst = S.P.map data := fun n => by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hZ n)]
    rfl
  have hconv' : ∀ f : JointSample →ᵇ ℝ,
      Tendsto (fun n => ∫ q, f q ∂(S.P.map (Zn n))) atTop (𝓝 (∫ q, f q ∂ν'')) := fun f => by
    have heq : ∀ n, ∫ q, f q ∂(S.P.map (Zn n)) = ∫ ω, f (Zn n ω) ∂S.P := fun n =>
      integral_map (hZ n) f.continuous.aestronglyMeasurable
    simp only [heq]
    exact hconv f
  -- the adjoined coordinates and the functionals
  let F : JointSampleData → SubdiskData A × SubdiskData A' := fun x =>
    (subdiskData γ a u b r hr hr1 A x, subdiskData γ a' u' b' r hr hr1 A' x)
  have hF : Measurable F :=
    (measurable_subdiskData γ a u b r hr hr1 A).prodMk (measurable_subdiskData γ a' u' b' r hr hr1 A')
  let G : JointSample → JointSample × (SubdiskData A × SubdiskData A') := fun q => (q, F q.1)
  have hG : Measurable G := measurable_id.prodMk (hF.comp measurable_fst)
  obtain ⟨hdpos, hmesh⟩ := tendsto_inv_toNNReal hmε
  let d : ℕ → ℝ≥0 := fun n => (Real.toNNReal (S.mε (ε n)))⁻¹
  let fs : ℕ → JointSample × (SubdiskData A × SubdiskData A') →
      ((A → ℝ) × (B → ℝ)) × ((A' → ℝ) × (B' → ℝ)) := fun n w =>
    (gridCoordsAdj B (d n) u w.1 w.2.1, gridCoordsAdj B' (d n) u' w.1 w.2.2)
  let f : JointSample × (SubdiskData A × SubdiskData A') →
      ((A → ℝ) × (B → ℝ)) × ((A' → ℝ) × (B' → ℝ)) := fun w =>
    (limitCoordsAdj B u w.1 w.2.1, limitCoordsAdj B' u' w.1 w.2.2)
  have hfsm : ∀ n, Measurable (fs n) := fun n =>
    ((measurable_gridCoordsAdj B (d n) u).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      ((measurable_gridCoordsAdj B' (d n) u').comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hfm : Measurable f :=
    ((measurable_limitCoordsAdj B u).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      ((measurable_limitCoordsAdj B' u').comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  -- weak convergence of the adjoined laws
  let μs : ℕ → ProbabilityMeasure (JointSample × (SubdiskData A × SubdiskData A')) := fun n =>
    ⟨(S.P.map (Zn n)).map G, (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).2 (hνP n)⟩
  let μ₀ : ProbabilityMeasure (JointSample × (SubdiskData A × SubdiskData A')) :=
    ⟨ν''.map G, (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).2 hν''⟩
  have hmapG : ∀ (p : Measure JointSample) (f' : (JointSample × (SubdiskData A × SubdiskData A')) →ᵇ ℝ),
      ∫ x, f' x ∂(p.map G) = ∫ q, f' (q, F q.1) ∂p := fun p f' =>
    integral_map hG.aemeasurable f'.continuous.aestronglyMeasurable
  have hweak : Tendsto μs atTop (𝓝 μ₀) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f' => ?_
    show Tendsto (fun n => ∫ x, f' x ∂((S.P.map (Zn n)).map G)) atTop (𝓝 (∫ x, f' x ∂(ν''.map G)))
    simp only [hmapG]
    exact tendsto_integral_comp_prodMk_of_map_fst_eq hνμ hmarg hconv' hF f'
  -- almost every limiting path crosses both subdisks
  have hcr := (ae_jointLimit_interiorSubdisk_crossing_of_speed hγ hγ2 hS hη' hH hrep hE hconv hspeed
    a u b r hr hr1).and
    (ae_jointLimit_interiorSubdisk_crossing_of_speed hγ hγ2 hS hη' hH hrep hE hconv hspeed a' u' b' r hr hr1)
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hcr)
  let good : Set (JointSample × (SubdiskData A × SubdiskData A')) := {x | x.1 ∉ N ∧ x.2 = F x.1.1}
  have hgoodm : MeasurableSet good :=
    (measurable_fst hNm.compl).inter
      ((measurable_snd.prodMk (hF.comp (measurable_fst.comp measurable_fst)))
        (isClosed_diagonal.measurableSet))
  have hgood : ∀ᵐ x ∂(μ₀ : Measure (JointSample × (SubdiskData A × SubdiskData A'))), x ∈ good := by
    refine (ae_map_iff hG.aemeasurable hgoodm).2 ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with q hq
    exact ⟨hq, rfl⟩
  have hc : ∀ᵐ x ∂(μ₀ : Measure (JointSample × (SubdiskData A × SubdiskData A'))),
      Tendsto (fun p : ℕ × (JointSample × (SubdiskData A × SubdiskData A')) => fs p.1 p.2)
        (atTop ×ˢ 𝓝 x) (𝓝 (f x)) := by
    filter_upwards [hgood] with x hx
    obtain ⟨hxN, hxF⟩ := hx
    have hq : (∀ᵐ p ∂(x.1.2 (x.1.1.2 u) : Measure (ContinuousPath ℂ)),
        ContinuousPath.exitTime {w | 0 ≤ interiorSubdiskGap a u b r hr hr1 x.1.1.2 w} p ≤
          ContinuousPath.exitTime (gapDomain (interiorSubdiskGap a u b r hr hr1 x.1.1.2)) p) ∧
        (∀ᵐ p ∂(x.1.2 (x.1.1.2 u') : Measure (ContinuousPath ℂ)),
        ContinuousPath.exitTime {w | 0 ≤ interiorSubdiskGap a' u' b' r hr hr1 x.1.1.2 w} p ≤
          ContinuousPath.exitTime (gapDomain (interiorSubdiskGap a' u' b' r hr hr1 x.1.1.2)) p) :=
      not_not.1 fun h => hxN (hNsub h)
    rw [tendsto_iff_seq_tendsto]
    intro s hs
    have hn : Tendsto (fun k => (s k).1) atTop atTop := tendsto_fst.comp hs
    have hw : Tendsto (fun k => (s k).2) atTop (𝓝 x) := tendsto_snd.comp hs
    have hD1 : x.2.1.2 = interiorSubdiskGap a u b r hr hr1 x.1.1.2 := by rw [hxF]; rfl
    have hD2 : x.2.2.2 = interiorSubdiskGap a' u' b' r hr hr1 x.1.1.2 := by rw [hxF]; rfl
    refine Tendsto.prodMk_nhds ?_ ?_
    · refine tendsto_gridCoordsAdj B u (d := fun k => d (s k).1) (hn.eventually hdpos) (hmesh.comp hn)
        (w := fun k => ((s k).2.1, (s k).2.2.1)) (w₀ := (x.1, x.2.1))
        (((continuous_fst.tendsto x).comp hw).prodMk_nhds
          (((continuous_fst.comp continuous_snd).tendsto x).comp hw)) ?_
      show ∀ᵐ p ∂(x.1.2 (x.1.1.2 u) : Measure (ContinuousPath ℂ)),
        ContinuousPath.exitTime {z | 0 ≤ x.2.1.2 z} p ≤ ContinuousPath.exitTime (gapDomain x.2.1.2) p
      rw [hD1]
      exact hq.1
    · refine tendsto_gridCoordsAdj B' u' (d := fun k => d (s k).1) (hn.eventually hdpos) (hmesh.comp hn)
        (w := fun k => ((s k).2.1, (s k).2.2.2)) (w₀ := (x.1, x.2.2))
        (((continuous_fst.tendsto x).comp hw).prodMk_nhds
          (((continuous_snd.comp continuous_snd).tendsto x).comp hw)) ?_
      show ∀ᵐ p ∂(x.1.2 (x.1.1.2 u') : Measure (ContinuousPath ℂ)),
        ContinuousPath.exitTime {z | 0 ≤ x.2.2.2 z} p ≤ ContinuousPath.exitTime (gapDomain x.2.2.2) p
      rw [hD2]
      exact hq.2
  have hmain := tendsto_integral_comp_of_ae_tendsto (μ := μ₀) (μs := μs) hweak hfsm hfm hc Φ
  -- identification of the two sides
  have hΓm : ∀ n, Measurable fun q : JointSample => Φ (fs n (G q)) := fun n =>
    Φ.continuous.measurable.comp ((hfsm n).comp hG)
  have hlhs : ∀ n, ∫ x, Φ (fs n x) ∂(μs n : Measure (JointSample × (SubdiskData A × SubdiskData A'))) =
      ∫ ω, Φ
        (finCoords A B (interiorSubdiskChartField γ a u b r (H ω, η' ω),
            gridExitLawAt (Real.toNNReal (S.mε (ε n)))⁻¹ a u b r hr hr1 (η' ω) (interpWalkLaw S η' (ε n) ω)),
          finCoords A' B' (interiorSubdiskChartField γ a' u' b' r (H ω, η' ω),
            gridExitLawAt (Real.toNNReal (S.mε (ε n)))⁻¹ a' u' b' r hr hr1 (η' ω)
              (interpWalkLaw S η' (ε n) ω))) ∂S.P := fun n => by
    show ∫ x, Φ (fs n x) ∂((S.P.map (Zn n)).map G) = _
    have hfn : AEStronglyMeasurable (fun x => Φ (fs n x))
        (Measure.map G (Measure.map (Zn n) S.P)) :=
      (Φ.continuous.measurable.comp (hfsm n)).aestronglyMeasurable
    rw [integral_map hG.aemeasurable hfn, integral_map (hZ n) (hΓm n).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    show Φ (gridCoordsAdj B (d n) u (Zn n ω) (subdiskData γ a u b r hr hr1 A (Zn n ω).1),
      gridCoordsAdj B' (d n) u' (Zn n ω) (subdiskData γ a' u' b' r hr hr1 A' (Zn n ω).1)) = _
    rw [gridCoordsAdj_subdiskData, gridCoordsAdj_subdiskData]
    show Φ (finCoords A B (interiorSubdiskChartField γ a u b r
          (LQGMetric.pairJInv ⊤ (LQGMetric.pairJ ⊤ (H ω)), η' ω),
        gridExitLawAt (d n) a u b r hr hr1 (η' ω) (interpWalkLaw S η' (ε n) ω)),
      finCoords A' B' (interiorSubdiskChartField γ a' u' b' r
          (LQGMetric.pairJInv ⊤ (LQGMetric.pairJ ⊤ (H ω)), η' ω),
        gridExitLawAt (d n) a' u' b' r hr hr1 (η' ω) (interpWalkLaw S η' (ε n) ω))) = _
    rw [LQGMetric.pairJInv_pairJ]
  have hrhs : ∫ x, Φ (f x) ∂(μ₀ : Measure (JointSample × (SubdiskData A × SubdiskData A'))) =
      ∫ q, Φ
        (finCoords A B (interiorSubdiskChartField γ a u b r (LQGMetric.pairJInv ⊤ q.1.1.1, q.1.2),
            limitExitLawAt a u b r hr hr1 q.1.2 q.2),
          finCoords A' B' (interiorSubdiskChartField γ a' u' b' r (LQGMetric.pairJInv ⊤ q.1.1.1, q.1.2),
            limitExitLawAt a' u' b' r hr hr1 q.1.2 q.2)) ∂ν'' := by
    show ∫ x, Φ (f x) ∂(ν''.map G) = _
    have hfn : AEStronglyMeasurable (fun x => Φ (f x)) (Measure.map G ν'') :=
      (Φ.continuous.measurable.comp hfm).aestronglyMeasurable
    rw [integral_map hG.aemeasurable hfn]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    show Φ (limitCoordsAdj B u q (subdiskData γ a u b r hr hr1 A q.1),
      limitCoordsAdj B' u' q (subdiskData γ a' u' b' r hr hr1 A' q.1)) = _
    rw [limitCoordsAdj_subdiskData, limitCoordsAdj_subdiskData]
  have h2 := hmain.congr hlhs
  rw [hrhs] at h2
  exact h2

end MatedCRT
