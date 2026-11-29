import LatticeProb.Analysis.VagueLimits.VagueLimitSequence

/-!
# A countable family determining vague convergence of lower integrals

A deterministic fact used to pass from countably many test functions to all nonnegative continuous compactly supported
test functions in the proof of the window limits of Sheffield–Wang (2016), proof of Theorem 1.2, p. 11.

Let `μ` be a locally finite measure on `ℂ` and `a k` measures finite on compacts converging vaguely to `μ`. There is a
countable family `G` of nonnegative continuous compactly supported functions such that, for any sequence of measures
`ν k` (not assumed finite on compacts), the convergence `∫⁻ ofReal g dν k → ∫⁻ ofReal g dμ` for `g ∈ G` implies the same
convergence for every nonnegative continuous compactly supported `g`.

* `exists_countable_determining_lintegral`: the statement.
* `tendsto_of_even_odd`: a sequence whose even and odd subsequences converge to `L` converges to `L`.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal

namespace MatedCRT.SheffieldWang

/-- A sequence whose even and odd subsequences converge to `L` converges to `L`. -/
theorem tendsto_of_even_odd {F : ℕ → ℝ} {L : ℝ} (he : Tendsto (fun k => F (2 * k)) atTop (𝓝 L))
    (ho : Tendsto (fun k => F (2 * k + 1)) atTop (𝓝 L)) : Tendsto F atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at he ho ⊢
  intro ε hε
  obtain ⟨A, hA⟩ := he ε hε
  obtain ⟨B, hB⟩ := ho ε hε
  refine ⟨2 * max A B + 2, fun k hk => ?_⟩
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · exact hA m (by omega)
  · exact hB m (by omega)

/-- A nonnegative continuous compactly supported function has a finite lower integral for a measure finite on
compacts, and its integral is the real part of it. -/
theorem ofReal_integral_eq_lintegral_of_compactSupport {ρ : Measure ℂ} [IsFiniteMeasureOnCompacts ρ]
    {g : ℂ → ℝ} (hgc : Continuous g) (hgs : HasCompactSupport g) (hg0 : ∀ z, 0 ≤ g z) :
    ENNReal.ofReal (∫ z, g z ∂ρ) = ∫⁻ z, ENNReal.ofReal (g z) ∂ρ :=
  ofReal_integral_eq_lintegral_ofReal (hgc.integrable_of_hasCompactSupport hgs) (ae_of_all _ hg0)

theorem integral_eq_toReal_lintegral_of_compactSupport {ρ : Measure ℂ} [IsFiniteMeasureOnCompacts ρ]
    {g : ℂ → ℝ} (hgc : Continuous g) (hg0 : ∀ z, 0 ≤ g z) :
    ∫ z, g z ∂ρ = (∫⁻ z, ENNReal.ofReal (g z) ∂ρ).toReal :=
  integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg0) hgc.aestronglyMeasurable

theorem lintegral_ofReal_lt_top_of_compactSupport {ρ : Measure ℂ} [IsFiniteMeasureOnCompacts ρ]
    {g : ℂ → ℝ} (hgc : Continuous g) (hgs : HasCompactSupport g) :
    ∫⁻ z, ENNReal.ofReal (g z) ∂ρ < ⊤ :=
  (hgc.integrable_of_hasCompactSupport hgs).lintegral_lt_top

theorem exists_nat_tsupport_subset_closedBall {g : ℂ → ℝ} (hgs : HasCompactSupport g) :
    ∃ n : ℕ, tsupport g ⊆ closedBall (0 : ℂ) n := by
  obtain ⟨r, hr⟩ := hgs.isCompact.isBounded.subset_closedBall (0 : ℂ)
  exact ⟨⌈r⌉₊, hr.trans (closedBall_subset_closedBall (Nat.le_ceil r))⟩

/-- **A countable family determining the convergence of lower integrals.** -/
theorem exists_countable_determining_lintegral :
    ∃ G : Set (ℂ → ℝ), G.Countable ∧ (∀ g ∈ G, Continuous g ∧ HasCompactSupport g ∧ ∀ z, 0 ≤ g z) ∧
      ∀ (ν a : ℕ → Measure ℂ) (μ : Measure ℂ), IsLocallyFiniteMeasure μ →
        (∀ k, IsFiniteMeasureOnCompacts (a k)) →
        (∀ f : ℂ → ℝ, Continuous f → HasCompactSupport f →
          Tendsto (fun k => ∫ z, f z ∂(a k)) atTop (𝓝 (∫ z, f z ∂μ))) →
        (∀ g ∈ G, Tendsto (fun k => ∫⁻ z, ENNReal.ofReal (g z) ∂(ν k)) atTop
          (𝓝 (∫⁻ z, ENNReal.ofReal (g z) ∂μ))) →
        ∀ g : ℂ → ℝ, Continuous g → HasCompactSupport g → (∀ z, 0 ≤ g z) →
          Tendsto (fun k => ∫⁻ z, ENNReal.ofReal (g z) ∂(ν k)) atTop
            (𝓝 (∫⁻ z, ENNReal.ofReal (g z) ∂μ)) := by
  classical
  obtain ⟨D, hDc, hDcc, hD⟩ := LatticeProb.VagueLimit.exists_countable_determining (X := ℂ)
  let pos : (ℂ → ℝ) → ℂ → ℝ := fun g z => max (g z) 0
  let neg : (ℂ → ℝ) → ℂ → ℝ := fun g z => max (-g z) 0
  refine ⟨(pos '' D ∪ neg '' D) ∪ Set.range (LatticeProb.VagueLimit.ballCutoff (0 : ℂ)), ?_, ?_, ?_⟩
  · exact ((hDc.image _).union (hDc.image _)).union (Set.countable_range _)
  · rintro g ((⟨g', hg', rfl⟩ | ⟨g', hg', rfl⟩) | ⟨n, rfl⟩)
    · exact ⟨(hDcc g' hg').1.max continuous_const,
        (hDcc g' hg').2.comp_left (g := fun t : ℝ => max t 0) (by simp), fun z => le_max_right _ _⟩
    · exact ⟨(hDcc g' hg').1.neg.max continuous_const,
        (hDcc g' hg').2.neg.comp_left (g := fun t : ℝ => max t 0) (by simp), fun z => le_max_right _ _⟩
    · exact ⟨LatticeProb.VagueLimit.continuous_ballCutoff _ n,
        LatticeProb.VagueLimit.hasCompactSupport_ballCutoff _ n,
        LatticeProb.VagueLimit.ballCutoff_nonneg _ n⟩
  intro ν a μ hμ ha haμ hG
  have hfinμ : IsFiniteMeasureOnCompacts μ := inferInstance
  -- the truncation of `ν k` to a ball on which it is finite
  let P : ℕ → ℕ → Prop := fun k n => ν k (closedBall (0 : ℂ) n) < ⊤
  let n : ℕ → ℕ := fun k => Nat.findGreatest (P k) k
  let S : ℕ → Set ℂ := fun k => if P k (n k) then closedBall (0 : ℂ) (n k) else ∅
  let m : ℕ → Measure ℂ := fun k => (ν k).restrict (S k)
  have hmfin : ∀ k, IsFiniteMeasure (m k) := fun k => by
    refine ⟨?_⟩
    simp only [m, Measure.restrict_apply_univ, S]
    split_ifs with h
    · exact h
    · simp
  have hmfoc : ∀ k, IsFiniteMeasureOnCompacts (m k) := fun k => by
    have := hmfin k
    infer_instance
  -- eventually the ball of radius `j` is contained in `S k`
  have hevfin : ∀ j : ℕ, ∀ᶠ k in atTop, P k j := fun j => by
    have hcut := hG _ (Or.inr ⟨j, rfl⟩)
    have hlt : ∫⁻ z, ENNReal.ofReal (LatticeProb.VagueLimit.ballCutoff (0 : ℂ) j z) ∂μ < ⊤ :=
      lintegral_ofReal_lt_top_of_compactSupport (LatticeProb.VagueLimit.continuous_ballCutoff _ j)
        (LatticeProb.VagueLimit.hasCompactSupport_ballCutoff _ j)
    filter_upwards [(tendsto_order.1 hcut).2 ⊤ hlt] with k hk
    calc ν k (closedBall (0 : ℂ) j) = ∫⁻ z in closedBall (0 : ℂ) j, 1 ∂(ν k) := (setLIntegral_one _).symm
      _ ≤ ∫⁻ z in closedBall (0 : ℂ) j, ENNReal.ofReal (LatticeProb.VagueLimit.ballCutoff (0 : ℂ) j z) ∂(ν k) := by
          refine setLIntegral_mono' measurableSet_closedBall fun z hz => ?_
          rw [LatticeProb.VagueLimit.ballCutoff_eq_one (by simpa using hz)]
          simp
      _ ≤ ∫⁻ z, ENNReal.ofReal (LatticeProb.VagueLimit.ballCutoff (0 : ℂ) j z) ∂(ν k) :=
          setLIntegral_le_lintegral _ _
      _ < ⊤ := hk
  have hevS : ∀ j : ℕ, ∀ᶠ k in atTop, closedBall (0 : ℂ) j ⊆ S k := fun j => by
    filter_upwards [hevfin j, eventually_ge_atTop j] with k hk hjk
    have hn : P k (n k) := Nat.findGreatest_spec hjk hk
    have hjn : j ≤ n k := Nat.le_findGreatest hjk hk
    simp only [S, hn, ↓reduceIte]
    exact closedBall_subset_closedBall (by exact_mod_cast hjn)
  -- lower integrals of `ν k` and `m k` agree eventually
  have hagree : ∀ h : ℂ → ℝ, HasCompactSupport h → ∀ᶠ k in atTop,
      ∫⁻ z, ENNReal.ofReal (h z) ∂(ν k) = ∫⁻ z, ENNReal.ofReal (h z) ∂(m k) := fun h hh => by
    obtain ⟨j, hj⟩ := exists_nat_tsupport_subset_closedBall hh
    filter_upwards [hevS j] with k hk
    refine (setLIntegral_eq_of_support_subset ?_).symm
    intro z hz
    have hz' : h z ≠ 0 := by
      intro h0
      apply hz
      simp [h0]
    exact hk (hj (subset_tsupport h hz'))
  have hpos : ∀ h : ℂ → ℝ, Continuous h → HasCompactSupport h → (∀ z, 0 ≤ h z) →
      Tendsto (fun k => ∫⁻ z, ENNReal.ofReal (h z) ∂(ν k)) atTop (𝓝 (∫⁻ z, ENNReal.ofReal (h z) ∂μ)) →
      Tendsto (fun k => ∫ z, h z ∂(m k)) atTop (𝓝 (∫ z, h z ∂μ)) := fun h hc hs h0 ht => by
    have hne : ∫⁻ z, ENNReal.ofReal (h z) ∂μ ≠ ⊤ := (lintegral_ofReal_lt_top_of_compactSupport hc hs).ne
    have hT := (ENNReal.tendsto_toReal hne).comp ht
    rw [integral_eq_toReal_lintegral_of_compactSupport (ρ := μ) hc h0]
    refine hT.congr' ?_
    filter_upwards [hagree h hs] with k hk
    have := hmfoc k
    simp only [Function.comp_apply]
    rw [hk, integral_eq_toReal_lintegral_of_compactSupport hc h0]
  have hD' : ∀ g ∈ D, Tendsto (fun k => ∫ z, g z ∂(m k)) atTop (𝓝 (∫ z, g z ∂μ)) := fun g hg => by
    obtain ⟨hgc, hgs⟩ := hDcc g hg
    have hpc : Continuous fun z => max (g z) 0 := hgc.max continuous_const
    have hps : HasCompactSupport fun z => max (g z) 0 := hgs.comp_left (g := fun t : ℝ => max t 0) (by simp)
    have hnc : Continuous fun z => max (-g z) 0 := hgc.neg.max continuous_const
    have hns : HasCompactSupport fun z => max (-g z) 0 :=
      hgs.neg.comp_left (g := fun t : ℝ => max t 0) (by simp)
    have hp := hpos _ hpc hps (fun z => le_max_right _ _) (hG _ (Or.inl (Or.inl ⟨g, hg, rfl⟩)))
    have hn := hpos _ hnc hns (fun z => le_max_right _ _) (hG _ (Or.inl (Or.inr ⟨g, hg, rfl⟩)))
    have hsplit : ∀ (ρ : Measure ℂ) [IsFiniteMeasureOnCompacts ρ],
        ∫ z, g z ∂ρ = ∫ z, max (g z) 0 ∂ρ - ∫ z, max (-g z) 0 ∂ρ := by
      intro ρ _
      rw [← integral_sub (hpc.integrable_of_hasCompactSupport hps) (hnc.integrable_of_hasCompactSupport hns)]
      exact integral_congr_ae (ae_of_all _ fun z => (max_zero_sub_max_neg_zero_eq_self (g z)).symm)
    rw [hsplit μ]
    refine (hp.sub hn).congr fun k => ?_
    have := hmfoc k
    exact (hsplit (m k)).symm
  -- interleaving with the approximations `a k`
  let M : ℕ → Measure ℂ := fun k => if k % 2 = 0 then m (k / 2) else a (k / 2)
  have hM0 : ∀ k, M (2 * k) = m k := fun k => by simp [M]
  have hM1 : ∀ k, M (2 * k + 1) = a k := fun k => by
    have h1 : (2 * k + 1) % 2 ≠ 0 := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    simp only [M, h1, h2, ↓reduceIte]
  have hMfin : ∀ k, IsFiniteMeasureOnCompacts (M k) := fun k => by
    by_cases h : k % 2 = 0
    · simp only [M, h, ↓reduceIte]
      exact hmfoc _
    · simp only [M, h, ↓reduceIte]
      exact ha _
  have hev : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun x hx => by omega⟩
  have hod : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun x hx => by omega⟩
  have hconv : ∀ g ∈ D, ∃ ℓ : ℝ, Tendsto (fun k => ∫ z, g z ∂(M k)) atTop (𝓝 ℓ) := fun g hg =>
    ⟨∫ z, g z ∂μ, tendsto_of_even_odd (by simpa only [hM0] using hD' g hg)
      (by simpa only [hM1] using haμ g (hDcc g hg).1 (hDcc g hg).2)⟩
  have hF : ∀ f : ℂ → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun k => ∫ z, f z ∂(m k)) atTop (𝓝 (∫ z, f z ∂μ)) := fun f hf hfc => by
    obtain ⟨ℓ, hℓ⟩ := hD M hMfin hconv f hf hfc
    have h1 : Tendsto (fun k => ∫ z, f z ∂(M (2 * k + 1))) atTop (𝓝 ℓ) := hℓ.comp hod
    have h2 := haμ f hf hfc
    simp only [hM1] at h1
    have hℓe : ℓ = ∫ z, f z ∂μ := tendsto_nhds_unique h1 h2
    have h3 : Tendsto (fun k => ∫ z, f z ∂(M (2 * k))) atTop (𝓝 ℓ) := hℓ.comp hev
    simp only [hM0] at h3
    rwa [hℓe] at h3
  intro g hgc hgs hg0
  have hlim := ENNReal.tendsto_ofReal (hF g hgc hgs)
  have e : ENNReal.ofReal (∫ z, g z ∂μ) = ∫⁻ z, ENNReal.ofReal (g z) ∂μ :=
    ofReal_integral_eq_lintegral_of_compactSupport hgc hgs hg0
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [hagree g hgs] with k hk
  have := hmfoc k
  rw [hk]
  exact ofReal_integral_eq_lintegral_of_compactSupport hgc hgs hg0

end MatedCRT.SheffieldWang
