import MatedCRT.FirstPass.Derived.InteriorIntervalPathExit

/-!
# Grid exit laws converge also when the limiting path may never exit

`tendsto_interiorPathGridExitLaw` assumes almost surely finite exit of the limiting paths. Here this assumption is
dropped: when the limiting path stays in the domain forever, the grid exits of the approximating paths tend to `⊤`.
-/

set_option autoImplicit false

open Filter MarkovProcess MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MatedCRT

private theorem eventually_gridPositions_mem' {d : ℕ → ℝ≥0} {Y : ℕ → ℕ → ℂ}
    {p : ContinuousPath ℂ} {V : ℕ → Set ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hstable : ∀ K : Set ℂ, IsCompact K → K ⊆ U → ∀ᶠ n in atTop, K ⊆ V n)
    (hclose : ∀ T : ℝ≥0, ∀ δ > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ k : ℕ, (k : ℝ≥0) * d n ≤ T → dist (Y n k) (p ((k : ℝ≥0) * d n)) < δ)
    {a b : ℝ≥0} (hp : MapsTo p (Icc a b) U) :
    ∀ᶠ n in atTop, ∀ k : ℕ, (k : ℝ≥0) * d n ∈ Icc a b → Y n k ∈ V n := by
  let K := p '' Icc a b
  have hK : IsCompact K := isCompact_Icc.image p.continuous
  obtain ⟨δ, hδ, hbuf⟩ := hK.exists_cthickening_subset_open hU (image_subset_iff.mpr hp)
  filter_upwards [hstable (cthickening δ K) hK.cthickening hbuf, hclose b δ hδ] with n hn hnear k hk
  exact hn (mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem p hk) (hnear k hk.2).le)

/-- If the limiting path never exits the domain, the grid exits tend to `⊤`. -/
theorem tendsto_interiorPathGridExit_top {φ : ℂ → ℂ} {f : ℕ → ℂ → ℂ}
    {U : Set ℂ} {V : ℕ → Set ℂ} (hφ : IsDiscMap U φ)
    (hf : ∀ᶠ n in atTop, IsDiscMap (V n) (f n))
    (hchart : TendstoUniformlyOn f φ atTop (closedBall 0 1))
    {d : ℕ → ℝ≥0} (hd : ∀ n, 0 < d n)
    {p : ContinuousPath ℂ} {pₙ : ℕ → ContinuousPath ℂ} (hp : Tendsto pₙ atTop (𝓝 p))
    (hτ : ContinuousPath.exitTime U p = ⊤) :
    Tendsto (fun n => interiorPathGridExit (d n) (V n) (pₙ n)) atTop (𝓝 ⊤) := by
  classical
  refine ENNReal.tendsto_nhds_top_iff_nnreal.2 fun t => ?_
  have hmaps : MapsTo p (Icc 0 t) U := fun s hs =>
    ContinuousPath.mem_of_lt_exitTime U p s (by
      rw [hτ]
      exact ENNReal.coe_lt_top)
  have hclose : ∀ T : ℝ≥0, ∀ δ > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ k : ℕ, (k : ℝ≥0) * d n ≤ T → dist (pₙ n ((k : ℝ≥0) * d n)) (p ((k : ℝ≥0) * d n)) < δ := by
    intro T δ hδ
    have hu := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hp
      (Icc 0 T) isCompact_Icc
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu δ hδ] with n hn k hk
    simpa only [dist_comm] using hn ((k : ℝ≥0) * d n) ⟨zero_le, hk⟩
  filter_upwards [eventually_gridPositions_mem' (d := d) (Y := fun n k => pₙ n ((k : ℝ≥0) * d n)) (V := V)
    hφ.isOpen (fun _ hK hKU => hφ.eventually_subset_of_tendstoUniformlyOn hf hchart hK hKU) hclose hmaps]
    with n hn
  unfold interiorPathGridExit
  rcases eq_or_ne (vExitTime {j : ℤ | pₙ n ((j.toNat : ℝ≥0) * d n) ∈ V n} (fun k : ℕ => (k : ℤ))) ⊤ with hk | hk
  · rw [hk]
    simp [(hd n).ne']
  · obtain ⟨k, hk'⟩ := ENat.ne_top_iff_exists.mp hk
    have hout := ((FirstPass36.H2.vExitTime_eq_coe_iff_spec _ _ k).mp hk'.symm).1
    have hkt : t < (k : ℝ≥0) * d n := lt_of_not_ge fun h => hout (by
      simpa only [Int.toNat_natCast, mem_ofPred_eq] using hn k ⟨zero_le, h⟩)
    rw [← hk', ENat.toENNReal_coe, ← ENNReal.coe_natCast, ← ENNReal.coe_mul]
    exact ENNReal.coe_lt_coe.2 hkt

/-- Weak convergence of interpolated path laws gives weak convergence of their grid lifetime laws, under convergence
of the disk charts and the crossing `exitTime (closure U) ≤ exitTime U` almost surely for the limiting path law (the
exit may be infinite). -/
theorem tendsto_interiorPathGridExitLaw_of_crossing {φ : ℂ → ℂ} {f : ℕ → ℂ → ℂ}
    {U : Set ℂ} {D : ℕ → C(ℂ, ℝ)} (hφ : IsDiscMap U φ)
    (hf : ∀ᶠ n in atTop, IsDiscMap (gapDomain (D n)) (f n))
    (hchart : TendstoUniformlyOn f φ atTop (closedBall 0 1))
    {d : ℕ → ℝ≥0} (hd : ∀ n, 0 < d n) (hmesh : Tendsto d atTop (𝓝 0))
    {P : ProbabilityMeasure (ContinuousPath ℂ)} {Pₙ : ℕ → ProbabilityMeasure (ContinuousPath ℂ)}
    (hP : Tendsto Pₙ atTop (𝓝 P))
    (hcross : ∀ᵐ p ∂(P : Measure (ContinuousPath ℂ)),
      ContinuousPath.exitTime (closure U) p ≤ ContinuousPath.exitTime U p) :
    Tendsto
      (fun n => (Pₙ n).map
        (interiorPathGridExit (d n) (gapDomain (D n))))
      atTop (𝓝 (P.map (ContinuousPath.exitTime U))) := by
  have : PolishSpace (ContinuousPath ℂ) := LatticeProb.polishSpace_continuousMap ℝ≥0 ℂ
  obtain ⟨Ω, _, _, Q, hQ, Y, Y₀, hY, hY₀, hmap, hmap₀, hlim⟩ :=
    LQGMetric.DFGPS.L217.exists_skorokhod_representation_sb hP
  have := hQ
  have hcross' := ae_of_ae_map hY₀.aemeasurable (hmap₀.symm ▸ hcross)
  have hgrid : ∀ n, Measurable (interiorPathGridExit (d n) (gapDomain (D n))) := fun n =>
    (measurable_interiorPathGridExit (d n)).comp (measurable_const.prodMk measurable_id)
  have hexit := ContinuousPath.measurable_exitTime U hφ.isOpen
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  have htests (n : ℕ) :
      (∫ t, g t ∂((Pₙ n).map (interiorPathGridExit (d n) (gapDomain (D n))) : Measure ℝ≥0∞)) =
        ∫ ω, g (interiorPathGridExit (d n) (gapDomain (D n)) (Y n ω)) ∂Q := by
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map (hgrid n).aemeasurable g.continuous.measurable.aestronglyMeasurable,
      ← hmap n]
    exact integral_map (hY n).aemeasurable
      (g.continuous.measurable.comp (hgrid n)).aestronglyMeasurable
  have htest :
      (∫ t, g t ∂(P.map (ContinuousPath.exitTime U) : Measure ℝ≥0∞)) =
        ∫ ω, g (ContinuousPath.exitTime U (Y₀ ω)) ∂Q := by
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map hexit.aemeasurable g.continuous.measurable.aestronglyMeasurable,
      ← hmap₀]
    exact integral_map hY₀.aemeasurable (g.continuous.measurable.comp hexit).aestronglyMeasurable
  simp only [htests, htest]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
    (fun n => (g.continuous.measurable.comp ((hgrid n).comp (hY n))).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun ω => g.norm_coe_le_norm _) ?_
  filter_upwards [hcross'] with ω hω
  by_cases hfin : ContinuousPath.exitTime U (Y₀ ω) = ⊤
  · have ht := tendsto_interiorPathGridExit_top hφ hf hchart hd (hlim ω) hfin
    rw [hfin]
    exact (g.continuous.tendsto _).comp ht
  · have hτ : ContinuousPath.exitTime U (Y₀ ω) =
        ((ContinuousPath.exitTime U (Y₀ ω)).toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hfin).symm
    have ht := tendsto_interiorPathGridExit hφ hf hchart hd hmesh (hlim ω) hτ (hτ ▸ hω)
    rw [← hτ] at ht
    exact (g.continuous.tendsto _).comp ht

end MatedCRT
