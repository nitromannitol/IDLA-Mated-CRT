import MatedCRT.FirstPass.Derived.SheffieldWangSplit
import MatedCRT.FirstPass.Derived.SheffieldWangWindowLimits
import MatedCRT.FirstPass.Derived.SheffieldWangWindowScales
import MatedCRT.FirstPass.Derived.SheffieldWangWindowDetermining
import LatticeProb.LQG.GaussianMultiplicativeChaos.GMCDyadicLimit

/-!
# The window limits of the whole-plane Gaussian free field

Proof of `WholePlaneWindowLimits` (Sheffield–Wang (2016), proof of Theorem 1.2, p. 11, "as in the proof of Theorem 1.1").
For a whole-plane Gaussian free field with radial pairings, `0 < γ < 2`, `N ≥ 1` and a nonnegative continuous compactly
supported `g`:

* the circle approximations at the scales `2^{-k/N}` converge, in the sense of `∫ g d·`, to `∫ g dμ`, where `μ` is the LQG
  measure (Duplantier–Sheffield (2011), Proposition 1.1, and the convergence along all ratios in `[1/2, 1]`);
* the renormalized envelope mass is within `Y k + Z k` of the circle mass, with `Y` summable and `Z` square summable
  (`envWindow_split`), so the two have the same limit (`tendsto_of_split`);
* a countable family of test functions determines the convergence of lower integrals
  (`exists_countable_determining_lintegral`), so that one null set serves all test functions.

* `isLocallyFiniteMeasure_lqgApprox`: the circle approximation is locally finite when the circle average is continuous.
* `tendsto_of_edist_tendsto_zero`: two sequences at `edist` tending to `0`, one of which converges, have the same limit.
* `wholePlaneWindowLimits_holds`: the proof of `WholePlaneWindowLimits`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
open MatedCRT.LQGMeasureChart

namespace MatedCRT
namespace SheffieldWang

/-- The circle approximation `ε^{γ²/2} e^{γ h_ε(z)} dz` is locally finite when `z ↦ h_ε(z)` is continuous. -/
theorem isLocallyFiniteMeasure_lqgApprox {γ ε : ℝ} {h : ℝ → ℂ → ℝ} (hc : Continuous (h ε)) :
    IsLocallyFiniteMeasure (LatticeProb.LQG.lqgApprox γ h ε) := by
  unfold LatticeProb.LQG.lqgApprox
  exact IsLocallyFiniteMeasure.withDensity_ofReal
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hc)))

/-- If `edist (a k) (b k) → 0` and `b k → L`, then `a k → L`. -/
theorem tendsto_of_edist_tendsto_zero {a b : ℕ → ℝ≥0∞} {L : ℝ≥0∞}
    (hab : Tendsto (fun k => edist (a k) (b k)) atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 L)) :
    Tendsto a atTop (𝓝 L) := by
  have hup : Tendsto (fun k => b k + edist (a k) (b k)) atTop (𝓝 (L + 0)) := hb.add hab
  have hlo : Tendsto (fun k => b k - edist (a k) (b k)) atTop (𝓝 (L - 0)) :=
    ENNReal.Tendsto.sub hb hab (Or.inr ENNReal.zero_ne_top)
  rw [add_zero] at hup
  rw [tsub_zero] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hup (fun k => ?_) (fun k => ENNReal.le_add_edist _ _)
  rw [tsub_le_iff_right]
  have := ENNReal.le_add_edist (b k) (a k)
  rwa [edist_comm] at this

/-- **The window limits of the whole-plane Gaussian free field** (Sheffield–Wang (2016), proof of Theorem 1.2, p. 11):
almost surely the circle approximations converge vaguely along `2^{-k}` to a measure `μ`, and for every `N ≥ 1` and
`b : Bool` the measures `C̃(N) sup e^{h̃_ε(z)} dz` (resp. `C(N) inf e^{h̃_ε(z)} dz`) over the scales
`[2^{-(k+1)/N}, 2^{-k/N}]` converge to `μ` against every nonnegative continuous compactly supported function. -/
theorem wholePlaneWindowLimits_holds : WholePlaneWindowLimits := by
  intro γ hγ0 hγ2 f hf Ω _ P hP hC Hc hGFF hrad
  have := hP
  obtain ⟨G, hGc, hGcc, hGdet⟩ := exists_countable_determining_lintegral
  obtain ⟨μ, hμ⟩ := hGFF.exists_isLQGMeasure hγ0 hγ2
  obtain ⟨H, hHc, -, hHae⟩ := hGFF.exists_jointlyMeasurable_circleAverage
  have hcont : ∀ᵐ ω ∂P, ∀ r, 0 < r → Continuous (Hc ω r) := by
    filter_upwards [hHae] with ω hω r hr
    have : Hc ω r = H ω r := funext fun z => (hω r z).symm
    rw [this]
    exact hHc ω r hr
  -- one test function, one `N`, one envelope
  have hper : ∀ g ∈ G, ∀ N : ℕ, 1 ≤ N → ∀ b : Bool, ∀ᵐ ω ∂P,
      Tendsto (fun k : ℕ => ENNReal.ofReal (envConst γ f N b) *
        ∫⁻ z, ENNReal.ofReal (g z) ∂(cond b (envSup γ f Set.univ (hC ω) N k) (envInf γ f Set.univ (hC ω) N k)))
        atTop (𝓝 (∫⁻ z, ENNReal.ofReal (g z) ∂(μ ω))) := by
    intro g hg N hN b
    obtain ⟨hgc, hgs, hg0⟩ := hGcc g hg
    obtain ⟨Y, Z, -, -, hY, hZ, hd⟩ := envWindow_split hGFF hrad hγ0 hγ2 hf hN b hgc hgs hg0
    have hdist := tendsto_of_split
      (d := fun k ω => edist (ENNReal.ofReal (envConst γ f N b) * envMass γ f b hC N k g ω)
        (∫⁻ z, ENNReal.ofReal (g z) ∂(LatticeProb.LQG.lqgApprox γ (Hc ω) (2 ^ (-(k : ℝ) / N))))) hY hZ hd
    filter_upwards [hdist, hcont, hμ, ae_tendsto_integral_lqgApprox_scaleK hGFF hγ0 hγ2 hgc hgs]
      with ω h1 h2 h3 h4
    obtain ⟨ℓ, hℓ1, hℓ2⟩ := h4
    have hμfin : IsFiniteMeasureOnCompacts (μ ω) := by
      have := h3.isLocallyFiniteMeasure
      infer_instance
    have hℓ : ℓ = ∫ z, g z ∂(μ ω) := tendsto_nhds_unique hℓ1 (h3.tendsto_integral g hgc hgs)
    have hfin : ∀ k : ℕ, IsFiniteMeasureOnCompacts
        (LatticeProb.LQG.lqgApprox γ (Hc ω) ((2 : ℝ) ^ (-(k : ℝ) / N))) := fun k => by
      have := isLocallyFiniteMeasure_lqgApprox (γ := γ) (h := Hc ω) (ε := (2 : ℝ) ^ (-(k : ℝ) / N))
        (h2 _ (Real.rpow_pos_of_pos two_pos _))
      infer_instance
    have hb : Tendsto (fun k : ℕ => ∫⁻ z, ENNReal.ofReal (g z)
        ∂(LatticeProb.LQG.lqgApprox γ (Hc ω) ((2 : ℝ) ^ (-(k : ℝ) / N)))) atTop
        (𝓝 (∫⁻ z, ENNReal.ofReal (g z) ∂(μ ω))) := by
      have hr := ENNReal.tendsto_ofReal (hℓ2 N hN)
      rw [hℓ, ofReal_integral_eq_lintegral_of_compactSupport hgc hgs hg0] at hr
      refine hr.congr fun k => ?_
      have := hfin k
      exact ofReal_integral_eq_lintegral_of_compactSupport hgc hgs hg0
    have ha := tendsto_of_edist_tendsto_zero h1 hb
    have hcond : ∀ k : ℕ, ∫⁻ z, ENNReal.ofReal (g z)
        ∂(cond b (envSup γ f Set.univ (hC ω) N k) (envInf γ f Set.univ (hC ω) N k)) =
          envMass γ f b hC N k g ω := fun k => by
      cases b <;> rfl
    simpa only [hcond] using ha
  -- all test functions, all `N`, all envelopes
  have hall : ∀ᵐ ω ∂P, ∀ g ∈ G, ∀ N : ℕ, 1 ≤ N → ∀ b : Bool,
      Tendsto (fun k : ℕ => ENNReal.ofReal (envConst γ f N b) *
        ∫⁻ z, ENNReal.ofReal (g z) ∂(cond b (envSup γ f Set.univ (hC ω) N k) (envInf γ f Set.univ (hC ω) N k)))
        atTop (𝓝 (∫⁻ z, ENNReal.ofReal (g z) ∂(μ ω))) := by
    refine (ae_ball_iff hGc).2 fun g hg => ?_
    refine ae_all_iff.2 fun N => ?_
    by_cases hN : 1 ≤ N
    · filter_upwards [ae_all_iff.2 (hper g hg N hN)] with ω hω _ b using hω b
    · exact ae_of_all _ fun ω h => absurd h hN
  filter_upwards [hall, hcont, hμ] with ω hω hωc hωμ
  refine ⟨μ ω, ⟨hωμ.isLocallyFiniteMeasure, hωμ.tendsto_integral⟩, fun N hN b g hgc hgs hg0 => ?_⟩
  have hafin : ∀ k : ℕ, IsFiniteMeasureOnCompacts
      (LatticeProb.LQG.lqgApprox γ (Hc ω) (LatticeProb.LQG.dyadicScale k)) := fun k => by
    have := isLocallyFiniteMeasure_lqgApprox (γ := γ) (h := Hc ω) (ε := LatticeProb.LQG.dyadicScale k)
      (hωc _ (pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) k))
    infer_instance
  have hdet := hGdet
    (fun k => ENNReal.ofReal (envConst γ f N b) •
      cond b (envSup γ f Set.univ (hC ω) N k) (envInf γ f Set.univ (hC ω) N k))
    (fun k => LatticeProb.LQG.lqgApprox γ (Hc ω) (LatticeProb.LQG.dyadicScale k)) (μ ω)
    hωμ.isLocallyFiniteMeasure hafin hωμ.tendsto_integral
    (fun g' hg' => by
      simpa only [lintegral_smul_measure, smul_eq_mul] using hω g' hg' N hN b) g hgc hgs hg0
  simpa only [lintegral_smul_measure, smul_eq_mul] using hdet

end SheffieldWang
end MatedCRT
