import MatedCRT.FirstPass.Derived.InteriorIntervalDomainStability
import MatedCRT.FirstPass.Derived.InteriorIntervalGridExit
import MatedCRT.FirstPass.Derived.InteriorIntervalExitLaw
import MatedCRT.FirstPass.Derived.StopAtExitCmpContinuity
import MatedCRT.Proofs.Sec3.ConvergenceHarmonicFunctions.CellWindow
import LatticeProb.LQG.Metric.Papers.DFGPS.L2_17Core3B

/-!
# Grid exits in varying analytic subdomains

Compact path prefixes and exterior intervals have positive spatial buffers.
These buffers allow the discrete exit time to converge along locally uniform
convergence of both the interpolated paths and the disk maps.
-/

set_option autoImplicit false

open Filter MarkovProcess MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MatedCRT

private theorem eventually_gridPositions_mem {d : ℕ → ℝ≥0} {Y : ℕ → ℕ → ℂ}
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

/-- Exit times of sampled walks converge to the crossing exit time of the limiting
path when their grid positions converge locally uniformly and the charts converge
uniformly on the closed disk. -/
theorem tendsto_gridExitTime_of_isDiscMap {φ : ℂ → ℂ} {f : ℕ → ℂ → ℂ}
    {U : Set ℂ} {V : ℕ → Set ℂ} (hφ : IsDiscMap U φ)
    (hf : ∀ᶠ n in atTop, IsDiscMap (V n) (f n))
    (hchart : TendstoUniformlyOn f φ atTop (closedBall 0 1))
    {x : ℕ → ℕ → ℤ} {y : ℕ → ℤ → ℂ} {d : ℕ → ℝ≥0}
    (hd : ∀ n, 0 < d n) (hmesh : Tendsto d atTop (𝓝 0))
    {p : ContinuousPath ℂ} {τ : ℝ≥0} (hτ : ContinuousPath.exitTime U p = τ)
    (hcross : ContinuousPath.exitTime (closure U) p ≤ τ)
    (hclose : ∀ T : ℝ≥0, ∀ δ > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ k : ℕ, (k : ℝ≥0) * d n ≤ T → dist (y n (x n k)) (p ((k : ℝ≥0) * d n)) < δ) :
    Tendsto (fun n => (vExitTime (y n ⁻¹' V n) (x n) : ℝ≥0∞) * (d n : ℝ≥0∞))
      atTop (𝓝 (τ : ℝ≥0∞)) := by
  apply tendsto_gridExitTime hd hmesh
  · intro t ht
    have hp : MapsTo p (Icc 0 t) U := fun s hs =>
      ContinuousPath.mem_of_lt_exitTime U p s (by
        rw [hτ]
        exact ENNReal.coe_lt_coe.mpr (hs.2.trans_lt ht))
    exact (eventually_gridPositions_mem hφ.isOpen
      (fun _ hK hKU => hφ.eventually_subset_of_tendstoUniformlyOn hf hchart hK hKU)
      hclose hp).mono fun n hn k hk => hn k ⟨zero_le, hk⟩
  · intro t ht
    obtain ⟨t', htt', ht't⟩ := exists_between ht
    have hex : ∃ s ≤ t', p s ∉ closure U := by
      by_contra! h
      have hlower : (t' : ℝ≥0∞) ≤ ContinuousPath.exitTime (closure U) p :=
        StopAtExitCmp.le_exitTime_of_forall_le_mem h
      exact (not_le_of_gt (ENNReal.coe_lt_coe.mpr htt')) (hlower.trans hcross)
    obtain ⟨s, hs, hsex⟩ := hex
    have hnb : p ⁻¹' (closure U)ᶜ ∈ 𝓝 s :=
      p.continuous.continuousAt (isClosed_closure.isOpen_compl.mem_nhds hsex)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnb
    obtain ⟨v, hsv, hvt⟩ := exists_between (hs.trans_lt ht't)
    -- Shrink the interval to also lie within the exterior neighborhood.
    let v' := min v (s + Real.toNNReal (ε / 2))
    have hhalf : 0 < Real.toNNReal (ε / 2) := Real.toNNReal_pos.mpr (half_pos hε)
    have hstrict : s < v' := lt_min hsv (lt_add_of_pos_right s hhalf)
    have hvt' : v' < t := (min_le_left _ _).trans_lt hvt
    have hp : MapsTo p (Icc s v') (closure U)ᶜ := by
      intro u hu
      apply hball
      rw [mem_ball, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hu.1))]
      have hle : u ≤ s + Real.toNNReal (ε / 2) := hu.2.trans (min_le_right _ _)
      have hle' : (u : ℝ) ≤ (s : ℝ) + ε / 2 := by
        simpa only [NNReal.coe_add, Real.coe_toNNReal _ (half_pos hε).le] using
          (show (u : ℝ) ≤ ((s + Real.toNNReal (ε / 2) : ℝ≥0) : ℝ) from hle)
      linarith
    refine ⟨s, v', hstrict, hvt', ?_⟩
    have hstable : ∀ K : Set ℂ, IsCompact K → K ⊆ (closure U)ᶜ →
        ∀ᶠ n in atTop, K ⊆ (closure (V n))ᶜ := by
      intro K hK hKU
      exact (hφ.eventually_disjoint_closure_of_tendstoUniformlyOn hf hchart hK
        (subset_compl_iff_disjoint_right.mp hKU)).mono fun _ hn =>
          subset_compl_iff_disjoint_right.mpr hn
    exact (eventually_gridPositions_mem isClosed_closure.isOpen_compl hstable hclose hp).mono
      fun n hn k hk hmem => hn k hk (subset_closure hmem)


/-- The first grid exit, evaluated directly on a continuous path. -/
noncomputable def interiorPathGridExit (d : ℝ≥0) (U : Set ℂ) (p : ContinuousPath ℂ) : ℝ≥0∞ :=
  (vExitTime {j | p ((j.toNat : ℝ≥0) * d) ∈ U} (fun k : ℕ => (k : ℤ)) : ℝ≥0∞) * d

/-- The grid exit can be read measurably from the signed gap and the path. -/
theorem measurable_interiorPathGridExit (d : ℝ≥0) :
    Measurable fun q : C(ℂ, ℝ) × ContinuousPath ℂ => interiorPathGridExit d (gapDomain q.1) q.2 := by
  have hm : ∀ j : ℤ, MeasurableSet {q : C(ℂ, ℝ) × ContinuousPath ℂ |
      q.2 ((j.toNat : ℝ≥0) * d) ∈ gapDomain q.1} := by
    intro j
    have he : Continuous (fun p : ContinuousPath ℂ => p ((j.toNat : ℝ≥0) * d)) :=
      continuous_eval_const _
    have he' : Continuous (fun q : C(ℂ, ℝ) × ℂ => q.1 q.2) := continuous_eval
    exact measurableSet_lt (measurable_const (a := (0 : ℝ)))
      (he'.measurable.comp (measurable_fst.prodMk (he.measurable.comp measurable_snd)))
  have ht := FirstPass.Derived.measurable_vExitTime_param
    (A := fun q : C(ℂ, ℝ) × ContinuousPath ℂ => {j | q.2 ((j.toNat : ℝ≥0) * d) ∈ gapDomain q.1}) hm
  exact ((measurable_of_countable ENat.toENNReal).comp
    (ht.comp (measurable_id.prodMk measurable_const))).mul_const _

/-- Uniform convergence of the chart and locally uniform convergence of the paths
imply convergence of their grid lifetimes at each finite crossing exit. -/
theorem tendsto_interiorPathGridExit {φ : ℂ → ℂ} {f : ℕ → ℂ → ℂ}
    {U : Set ℂ} {V : ℕ → Set ℂ} (hφ : IsDiscMap U φ)
    (hf : ∀ᶠ n in atTop, IsDiscMap (V n) (f n))
    (hchart : TendstoUniformlyOn f φ atTop (closedBall 0 1))
    {d : ℕ → ℝ≥0} (hd : ∀ n, 0 < d n) (hmesh : Tendsto d atTop (𝓝 0))
    {p : ContinuousPath ℂ} {pₙ : ℕ → ContinuousPath ℂ} (hp : Tendsto pₙ atTop (𝓝 p))
    {τ : ℝ≥0} (hτ : ContinuousPath.exitTime U p = τ)
    (hcross : ContinuousPath.exitTime (closure U) p ≤ τ) :
    Tendsto (fun n => interiorPathGridExit (d n) (V n) (pₙ n)) atTop (𝓝 (τ : ℝ≥0∞)) := by
  refine tendsto_gridExitTime_of_isDiscMap hφ hf hchart hd hmesh hτ hcross ?_
  intro T δ hδ
  have hu := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hp
    (Icc 0 T) isCompact_Icc
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu δ hδ] with n hn k hk
  simpa only [Int.toNat_natCast, dist_comm] using hn ((k : ℝ≥0) * d n) ⟨zero_le, hk⟩


/-- Weak convergence of interpolated path laws gives weak convergence of their
grid lifetime laws, under convergence of the disk charts and almost-sure
finite crossing for the limiting path law. -/
theorem tendsto_interiorPathGridExitLaw {φ : ℂ → ℂ} {f : ℕ → ℂ → ℂ}
    {U : Set ℂ} {D : ℕ → C(ℂ, ℝ)} (hφ : IsDiscMap U φ)
    (hf : ∀ᶠ n in atTop, IsDiscMap (gapDomain (D n)) (f n))
    (hchart : TendstoUniformlyOn f φ atTop (closedBall 0 1))
    {d : ℕ → ℝ≥0} (hd : ∀ n, 0 < d n) (hmesh : Tendsto d atTop (𝓝 0))
    {P : ProbabilityMeasure (ContinuousPath ℂ)} {Pₙ : ℕ → ProbabilityMeasure (ContinuousPath ℂ)}
    (hP : Tendsto Pₙ atTop (𝓝 P))
    (hcross : ∀ᵐ p ∂(P : Measure (ContinuousPath ℂ)),
      ContinuousPath.exitTime U p ≠ ⊤ ∧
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
  have hτ : ContinuousPath.exitTime U (Y₀ ω) =
      ((ContinuousPath.exitTime U (Y₀ ω)).toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hω.1).symm
  have ht := tendsto_interiorPathGridExit hφ hf hchart hd hmesh (hlim ω) hτ (hτ ▸ hω.2)
  rw [← hτ] at ht
  exact (g.continuous.tendsto _).comp ht


/-- The grid lifetime of the interpolated original walk is its embedded exit
step divided by the original deterministic speed. -/
theorem interiorPathGridExit_interpPathCM {ε m : ℝ} (hm : 0 < m) (η : ℝ → ℂ)
    (U : Set ℂ) (x : ℕ → ℤ) :
    interiorPathGridExit (Real.toNNReal m)⁻¹ U (interpPathCM (vertexPoint ε η) hm.le x) =
      (embeddedExitTime ε η U x : ℝ≥0∞) / ENNReal.ofReal m := by
  classical
  have hpos (n : ℕ) : interpPathCM (vertexPoint ε η) hm.le x ((n : ℝ≥0) * (Real.toNNReal m)⁻¹) =
      vertexPoint ε η (x n) := by
    have ht : (n : ℝ≥0) * (Real.toNNReal m)⁻¹ = ((n : ℝ) / m).toNNReal := by
      apply NNReal.eq
      rw [NNReal.coe_mul, NNReal.coe_inv, Real.coe_toNNReal _ hm.le,
        Real.coe_toNNReal _ (div_nonneg (Nat.cast_nonneg n) hm.le), NNReal.coe_natCast, div_eq_mul_inv]
    rw [ht]
    exact interpolatedWalk_natCast_div hm η x n
  let A : Set ℤ :=
    {j | interpPathCM (vertexPoint ε η) hm.le x ((j.toNat : ℝ≥0) * (Real.toNNReal m)⁻¹) ∈ U}
  have heq : (fun n : ℕ => (n : ℤ) ∉ A) = fun n => vertexPoint ε η (x n) ∉ U := by
    funext n
    change (interpPathCM (vertexPoint ε η) hm.le x ((((n : ℤ).toNat : ℕ) : ℝ≥0) *
      (Real.toNNReal m)⁻¹) ∉ U) = (vertexPoint ε η (x n) ∉ U)
    rw [Int.toNat_natCast, hpos n]
  have hstep : vExitTime A (fun n : ℕ => (n : ℤ)) = embeddedExitTime ε η U x := by
    have hpoint (n : ℕ) : (n : ℤ) ∉ A ↔ x n ∉ {j | vertexPoint ε η j ∈ U} :=
      Iff.of_eq (congrFun heq n)
    have hsome : (∃ n : ℕ, (n : ℤ) ∉ A) ↔ ∃ n : ℕ, x n ∉ {j | vertexPoint ε η j ∈ U} :=
      exists_congr hpoint
    unfold embeddedExitTime vExitTime
    by_cases hex : ∃ n : ℕ, (n : ℤ) ∉ A
    · rw [dite_eq_left hex, dite_eq_left (hsome.mp hex)]
      congr 1
      exact Nat.find_congr' fun {n} => hpoint n
    · rw [dite_eq_right hex, dite_eq_right fun h => hex (hsome.mpr h)]
  change (vExitTime A (fun n : ℕ => (n : ℤ)) : ℝ≥0∞) * _ = _
  rw [hstep, div_eq_mul_inv, ENNReal.ofReal, ENNReal.coe_inv]
  exact (Real.toNNReal_pos.mpr hm).ne'

end MatedCRT
