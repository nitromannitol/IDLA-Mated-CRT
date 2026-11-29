import MatedCRT.FirstPass.Derived.SheffieldWangSplitExp
import MatedCRT.FirstPass.Derived.SheffieldWangSplitNum

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The thick and thin split of the window: the envelope mass is close to the circle mass

Sheffield–Wang (2016), proof of Lemma 3.1 (3.1)-(3.2) and Duplantier–Sheffield (2011), §3.2. For a whole-plane Gaussian free field
with radial pairings, `0 < γ < 2`, a mollifier `f`, `N ≥ 1` and a continuous compactly supported weight `g ≥ 0`, the masses of the
envelope of the smooth approximations and of the circle approximation at the scale `ε_k = 2^{-k/N}` satisfy
`edist (c · envMass k) (lqgMass k) ≤ Y k + Z k`, with `Y k = V · thickMass k` and `Z k = V · κ |∫ g · thin|`,
where `V = e^{γ h_R(0)}`: the thick points (recentred circle average `> α log (R / ε)`) contribute to `Y`, whose expectation
(divided by `V`) is `O(ε^{δ²/2})`, and the thin points to `Z`, whose second moment (divided by `V²`) is `O(ε^{e})`,
`e = 2 − γ² + (2γ − α)²/2 > 0`, by the orthogonality of the windows of centres at distance `≥ 2ε` (Markov property).
Both are summable over the geometric scales, so `Y k → 0` and `Z k → 0` almost surely.

* `envMass`: the mass of the envelope.
* `envWindow_split`: the split.
* `tendsto_of_split`: the difference tends to `0` almost surely.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function Real Metric
open scoped Topology NNReal ENNReal Interval
open LQGDimension.ExistAsm
open MatedCRT.LQGMeasureChart

set_option linter.unusedSectionVars false

namespace MatedCRT
namespace SheffieldWang

/-- The mass `∫ g d(envelope)` at the scale `2^{-k/N}`, for the upper (`b = true`) or lower envelope. -/
def envMass {Ω : Type} (γ : ℝ) (f : ℂ → ℝ) (b : Bool) (hC : Ω → (ℂ → ℝ) → ℝ) (N k : ℕ) (g : ℂ → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (g z) ∂(if b then envSup γ f Set.univ (hC ω) N k else envInf γ f Set.univ (hC ω) N k)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {hC : Ω → (ℂ → ℝ) → ℝ}
  {Hc : Ω → ℝ → ℂ → ℝ} {γ : ℝ} {f : ℂ → ℝ} {N : ℕ}

/-- The thick part of the split. -/
def splitY (γ α : ℝ) (f : ℂ → ℝ) (N : ℕ) (b : Bool) (g : ℂ → ℝ) (Hc H : Ω → ℝ → ℂ → ℝ) (R : ℝ) (k : ℕ)
    (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (γ * Hc ω R 0)) * thickMass γ α f N b g H R k ω

/-- The thin part of the split. -/
def splitZ (γ α : ℝ) (f : ℂ → ℝ) (N : ℕ) (b : Bool) (g : ℂ → ℝ) (Hc H : Ω → ℝ → ℂ → ℝ) (R : ℝ) (k : ℕ)
    (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (γ * Hc ω R 0)) *
    ENNReal.ofReal (scaleK N k ^ (γ ^ 2 / 2) * |∫ z, g z * thinTH γ α (scaleK N k) R f N b H ω z|)

theorem measurable_thickMass (γ α : ℝ) (f : ℂ → ℝ) (N : ℕ) (b : Bool) {g : ℂ → ℝ} (hgm : Measurable g)
    {H : Ω → ℝ → ℂ → ℝ} (hHm : ∀ r, 0 < r → Measurable fun p : ℂ × Ω => H p.2 r p.1) {R : ℝ} (hR : 0 < R)
    (k : ℕ) : Measurable (thickMass γ α f N b g H R k) := by
  have hε := scaleK_pos N k
  have hm := measurable_massIntegrand γ f N b hHm hε hR (measurable_thickF γ (α * Real.log (R / scaleK N k))) (s := 1)
  have : Measurable fun q : Ω × ℂ => ENNReal.ofReal (g q.2 * scaleK N k ^ (γ ^ 2 / 2) *
      thickF γ (α * Real.log (R / scaleK N k)) (H q.1 (scaleK N k) q.2 - H q.1 R 0) *
      (envConst γ f N b * (winModel γ f N b H (scaleK N k) q.2 q.1).toReal + 1)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    have h2 := ((hgm.comp measurable_snd).mul (measurable_const (a := scaleK N k ^ (γ ^ 2 / 2)))).mul hm
    convert h2 using 1
    funext q
    simp only [Pi.mul_apply, Function.comp_apply]
    ring
  exact this.lintegral_prod_right'

theorem measurable_thinInt (γ α : ℝ) (f : ℂ → ℝ) (N : ℕ) (b : Bool) {g : ℂ → ℝ} (hgm : Measurable g)
    {H : Ω → ℝ → ℂ → ℝ} (hHm : ∀ r, 0 < r → Measurable fun p : ℂ × Ω => H p.2 r p.1) {R : ℝ} (hR : 0 < R)
    (k : ℕ) : Measurable fun ω => ∫ z, g z * thinTH γ α (scaleK N k) R f N b H ω z := by
  have hε := scaleK_pos N k
  have hm := measurable_massIntegrand γ f N b hHm hε hR (measurable_thinF γ (α * Real.log (R / scaleK N k))) (s := -1)
  have h2 : Measurable fun q : Ω × ℂ => g q.2 * thinTH γ α (scaleK N k) R f N b H q.1 q.2 := by
    have h3 := (hgm.comp measurable_snd).mul hm
    convert h3 using 1
    funext q
    simp only [Pi.mul_apply, Function.comp_apply, thinTH, sub_eq_add_neg]
  exact (h2.stronglyMeasurable.integral_prod_right').measurable

/-- **The pointwise split.** At a sample point where the circle averages are the continuous version `H`, the window of each centre
is its finite model, and the thin mass is finite, the extended distance between the (renormalized) envelope mass and the circle mass
is at most the thick part plus the thin part. -/
theorem edist_split_pointwise (hγ0 : 0 < γ) {α : ℝ} (b : Bool) (hc0 : 0 ≤ envConst γ f N b) (k : ℕ) {R : ℝ}
    {g : ℂ → ℝ} (hgm : Measurable g) (hg0 : ∀ z, 0 ≤ g z) (hgint : Integrable g) {H : Ω → ℝ → ℂ → ℝ} (ω : Ω)
    (hHm : ∀ r, 0 < r → Measurable fun p : ℂ × Ω => H p.2 r p.1)
    (hH : ∀ r z, H ω r z = Hc ω r z) (hHc : Measurable (H ω (scaleK N k)))
    (hW : ∀ z, envWindow γ f (hC ω) (Hc ω) N b (scaleK N k) z = winModel γ f N b H (scaleK N k) z ω)
    (hfin : ∀ z, winModel γ f N b H (scaleK N k) z ω < ⊤) (hthin : thinMass γ α f N b g H R k ω < ⊤) :
    edist (ENNReal.ofReal (envConst γ f N b) * envMass γ f b hC N k g ω)
        (∫⁻ z, ENNReal.ofReal (g z) ∂(LatticeProb.LQG.lqgApprox γ (Hc ω) (2 ^ (-(k : ℝ) / N)))) ≤
      splitY γ α f N b g Hc H R k ω + splitZ γ α f N b g Hc H R k ω := by
  have hε := scaleK_pos N k
  have hWm : Measurable fun z => winModel γ f N b H (scaleK N k) z ω := by
    have h1 := measurable_winModel γ f N b hHm hε
    have h2 : Measurable fun z : ℂ => ((ω, z) : Ω × ℂ) := measurable_const.prodMk measurable_id
    have h3 := h1.comp h2
    simpa only [Function.comp_def] using h3
  have hscale : (2 : ℝ) ^ (-(k : ℝ) / N) = scaleK N k := by unfold scaleK; rfl
  have e1 := mass_env_eq (hC := hC) b k R hgm hg0 hc0 ω hH hHc hWm hW hfin
  have e2 := mass_lqg_eq (γ := γ) (N := N) k R hgm hg0 ω hH hHc
  have hsplit := edist_split_le (g := g) (Am := fun z => H ω (scaleK N k) z - H ω R 0)
    (Wr := fun z => (winModel γ f N b H (scaleK N k) z ω).toReal) (γ := γ) (κ := scaleK N k ^ (γ ^ 2 / 2))
    (c := envConst γ f N b) (a := α * Real.log (R / scaleK N k)) hγ0 (Real.rpow_pos_of_pos hε _).le hc0 hgm hg0 hgint
    (hHc.sub measurable_const) hWm.ennreal_toReal (fun z => ENNReal.toReal_nonneg) hthin
  calc edist (ENNReal.ofReal (envConst γ f N b) * envMass γ f b hC N k g ω)
        (∫⁻ z, ENNReal.ofReal (g z) ∂(LatticeProb.LQG.lqgApprox γ (Hc ω) (2 ^ (-(k : ℝ) / N))))
      = edist (ENNReal.ofReal (Real.exp (γ * Hc ω R 0)) * ∫⁻ z, ENNReal.ofReal (g z * scaleK N k ^ (γ ^ 2 / 2) *
          Real.exp (γ * (H ω (scaleK N k) z - H ω R 0)) * (envConst γ f N b *
            (winModel γ f N b H (scaleK N k) z ω).toReal)))
        (ENNReal.ofReal (Real.exp (γ * Hc ω R 0)) * ∫⁻ z, ENNReal.ofReal (g z * scaleK N k ^ (γ ^ 2 / 2) *
          Real.exp (γ * (H ω (scaleK N k) z - H ω R 0)))) := by
        rw [hscale]; unfold envMass; rw [e1, e2]
    _ = ENNReal.ofReal (Real.exp (γ * Hc ω R 0)) * edist (∫⁻ z, ENNReal.ofReal (g z * scaleK N k ^ (γ ^ 2 / 2) *
          Real.exp (γ * (H ω (scaleK N k) z - H ω R 0)) * (envConst γ f N b *
            (winModel γ f N b H (scaleK N k) z ω).toReal)))
        (∫⁻ z, ENNReal.ofReal (g z * scaleK N k ^ (γ ^ 2 / 2) * Real.exp (γ * (H ω (scaleK N k) z - H ω R 0)))) :=
        ENNReal.edist_mul_left _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (γ * Hc ω R 0)) * (thickMass γ α f N b g H R k ω +
          ENNReal.ofReal (scaleK N k ^ (γ ^ 2 / 2) * |∫ z, g z * thinTH γ α (scaleK N k) R f N b H ω z|)) :=
        mul_le_mul_right hsplit _
    _ = splitY γ α f N b g Hc H R k ω + splitZ γ α f N b g Hc H R k ω := by
        unfold splitY splitZ; rw [mul_add]

theorem measurable_thinMass (γ α : ℝ) (f : ℂ → ℝ) (N : ℕ) (b : Bool) {g : ℂ → ℝ} (hgm : Measurable g)
    {H : Ω → ℝ → ℂ → ℝ} (hHm : ∀ r, 0 < r → Measurable fun p : ℂ × Ω => H p.2 r p.1) {R : ℝ} (hR : 0 < R)
    (k : ℕ) : Measurable (thinMass γ α f N b g H R k) := by
  have hε := scaleK_pos N k
  have hm := measurable_massIntegrand γ f N b hHm hε hR (measurable_thinF γ (α * Real.log (R / scaleK N k))) (s := 0)
  have : Measurable fun q : Ω × ℂ => ENNReal.ofReal (g q.2 * scaleK N k ^ (γ ^ 2 / 2) *
      thinF γ (α * Real.log (R / scaleK N k)) (H q.1 (scaleK N k) q.2 - H q.1 R 0) *
      (envConst γ f N b * (winModel γ f N b H (scaleK N k) q.2 q.1).toReal)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    have h2 := ((hgm.comp measurable_snd).mul (measurable_const (a := scaleK N k ^ (γ ^ 2 / 2)))).mul hm
    convert h2 using 1
    funext q
    simp only [Pi.mul_apply, Function.comp_apply, add_zero]
    ring
  exact this.lintegral_prod_right'

/-- Almost surely, the thick masses are summable. -/
theorem ae_tsum_thickMass_ne_top (hγ0 : 0 < γ) (hγ2 : γ < 2) (hf : IsMollifier f)
    (hGFF : LatticeProb.Gauss.IsWholePlaneGFF P hC Hc) (hrad : RadialPairing f hC Hc P) (hN : 1 ≤ N) (b : Bool)
    {R : ℝ} (hR : 0 < R) {H : Ω → ℝ → ℂ → ℝ} (hHm : ∀ r, 0 < r → Measurable fun p : ℂ × Ω => H p.2 r p.1)
    (hHae : ∀ᵐ ω ∂P, ∀ r z, H ω r z = Hc ω r z) {g : ℂ → ℝ} (hgm : Measurable g) (hg0 : ∀ z, 0 ≤ g z)
    (hgint : Integrable g) (hgR : ∀ k z, g z ≠ 0 → ‖z‖ + scaleK N k ≤ R) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∑' k, thickMass γ (γ + δ) f N b g H R k ω ≠ ⊤ := by
  have hI : ∫⁻ z, ENNReal.ofReal (g z) ≠ ⊤ := hgint.lintegral_lt_top.ne
  have hbound : ∀ k : ℕ, ∫⁻ ω, thickMass γ (γ + δ) f N b g H R k ω ∂P ≤
      ENNReal.ofReal (2 * Real.exp (Real.log R * (γ ^ 2 / 2 - δ ^ 2 / 2)) *
        Real.exp (δ ^ 2 / 2 * Real.log (scaleK N k))) * ∫⁻ z, ENNReal.ofReal (g z) := fun k => by
    refine (lintegral_thickMass_le hγ0 hγ2 hf hGFF hrad hN b hR hHm hHae hgm hg0 k (hgR k) (α := γ + δ)
      (by linarith)).trans ?_
    rw [thick_closed γ δ _ R (scaleK_pos N k) hR]
  have hsum : ∑' k, ∫⁻ ω, thickMass γ (γ + δ) f N b g H R k ω ∂P ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbound)
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top (tsum_ofReal_scaleK_ne_top hN (by positivity) _) hI
  have hmeas : ∀ k, Measurable (thickMass γ (γ + δ) f N b g H R k) := fun k =>
    measurable_thickMass γ (γ + δ) f N b hgm hHm hR k
  have h2 : ∫⁻ ω, ∑' k, thickMass γ (γ + δ) f N b g H R k ω ∂P ≠ ⊤ := by
    rw [lintegral_tsum fun k => (hmeas k).aemeasurable]
    exact hsum
  exact (ae_lt_top' (Measurable.tsum hmeas).aemeasurable h2).mono fun ω h => h.ne

/-- Almost surely, the squares of the thin parts are summable. -/
theorem ae_tsum_thinSq_ne_top (hγ0 : 0 < γ) (hγ2 : γ < 2) (hf : IsMollifier f)
    (hGFF : LatticeProb.Gauss.IsWholePlaneGFF P hC Hc) (hrad : RadialPairing f hC Hc P) (hN : 1 ≤ N) (b : Bool)
    {R : ℝ} (hR : 0 < R) {H : Ω → ℝ → ℂ → ℝ} (hHm : ∀ r, 0 < r → Measurable fun p : ℂ × Ω => H p.2 r p.1)
    (hHae : ∀ᵐ ω ∂P, ∀ r z, H ω r z = Hc ω r z) {g : ℂ → ℝ} (hgc : Continuous g) (hgs : HasCompactSupport g)
    (hgR : ∀ k z, g z ≠ 0 → ‖z‖ + scaleK N k ≤ R) {C : ℝ} (hC0 : ∀ z, |g z| ≤ C) {δ : ℝ} (hδγ : δ ≤ γ)
    (he : 0 < 2 - γ ^ 2 + (γ - δ) ^ 2 / 2) :
    ∀ᵐ ω ∂P, ∑' k, ENNReal.ofReal (scaleK N k ^ (γ ^ 2 / 2) *
      |∫ z, g z * thinTH γ (γ + δ) (scaleK N k) R f N b H ω z|) ^ 2 ≠ ⊤ := by
  have hgm := hgc.measurable
  have hbound : ∀ k : ℕ, ∫⁻ ω, ENNReal.ofReal (scaleK N k ^ (γ ^ 2 / 2) *
      |∫ z, g z * thinTH γ (γ + δ) (scaleK N k) R f N b H ω z|) ^ 2 ∂P ≤
      ENNReal.ofReal (envConst γ f N b ^ 2 * (envSqBound γ f N).toReal * C * (4 * Real.pi) * (∫ z, |g z|) *
        Real.exp (Real.log R * (2 * γ ^ 2 - (γ - δ) ^ 2 / 2)) *
        Real.exp ((2 - γ ^ 2 + (γ - δ) ^ 2 / 2) * Real.log (scaleK N k))) := fun k => by
    have hε := scaleK_pos N k
    obtain ⟨-, -, hint, hle⟩ := thinTH_facts hγ0 hγ2 hf hGFF hrad hN b hε hR hHm hHae hgc hgs (hgR k)
      (α := γ + δ) (by linarith) hC0
    set κ := scaleK N k ^ (γ ^ 2 / 2) with hκ
    have hκ0 : 0 ≤ κ := (Real.rpow_pos_of_pos hε _).le
    have e1 : ∀ ω, ENNReal.ofReal (κ * |∫ z, g z * thinTH γ (γ + δ) (scaleK N k) R f N b H ω z|) ^ 2 =
        ENNReal.ofReal (κ ^ 2 * (∫ z, g z * thinTH γ (γ + δ) (scaleK N k) R f N b H ω z) ^ 2) := fun ω => by
      rw [← ENNReal.ofReal_pow (mul_nonneg hκ0 (abs_nonneg _)), mul_pow, sq_abs]
    simp_rw [e1]
    rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul (κ ^ 2))
      (Eventually.of_forall fun ω => mul_nonneg (sq_nonneg κ) (sq_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_const_mul]
    have hB := mul_le_mul_of_nonneg_left hle (sq_nonneg κ)
    refine hB.trans (le_of_eq ?_)
    rw [volume_real_ball_complex (by positivity)]
    unfold thinBound
    have := thin_closed γ δ (scaleK N k) R (envConst γ f N b ^ 2 * (envSqBound γ f N).toReal) C (∫ z, |g z|) hε hR
    rw [hκ] at *
    have h2 : (2 * γ - (γ + δ)) = γ - δ := by ring
    rw [h2] at this ⊢
    convert this using 1
  have hsum : ∑' k, ∫⁻ ω, ENNReal.ofReal (scaleK N k ^ (γ ^ 2 / 2) *
      |∫ z, g z * thinTH γ (γ + δ) (scaleK N k) R f N b H ω z|) ^ 2 ∂P ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbound)
    exact tsum_ofReal_scaleK_ne_top hN he _
  have hmeas : ∀ k, Measurable fun ω => ENNReal.ofReal (scaleK N k ^ (γ ^ 2 / 2) *
      |∫ z, g z * thinTH γ (γ + δ) (scaleK N k) R f N b H ω z|) ^ 2 := fun k =>
    (ENNReal.measurable_ofReal.comp (measurable_const.mul (continuous_abs.measurable.comp
      (measurable_thinInt γ (γ + δ) f N b hgm hHm hR k)))).pow_const 2
  have h2 : ∫⁻ ω, ∑' k, ENNReal.ofReal (scaleK N k ^ (γ ^ 2 / 2) *
      |∫ z, g z * thinTH γ (γ + δ) (scaleK N k) R f N b H ω z|) ^ 2 ∂P ≠ ⊤ := by
    rw [lintegral_tsum fun k => (hmeas k).aemeasurable]
    exact hsum
  exact (ae_lt_top' (Measurable.tsum hmeas).aemeasurable h2).mono fun ω h => h.ne

/-- **The window split** (Sheffield–Wang (2016), proof of Lemma 3.1, (3.1)-(3.2); Duplantier–Sheffield (2011), §3.2): the
renormalized mass of the envelope of the smooth approximations at the scale `2^{-k/N}` is within `Y k + Z k` of the mass of the circle
approximation, where `Y` and `Z` are almost surely summable (`Y`) and square summable (`Z`). -/
theorem envWindow_split (hGFF : LatticeProb.Gauss.IsWholePlaneGFF P hC Hc) (hrad : RadialPairing f hC Hc P)
    (hγ0 : 0 < γ) (hγ2 : γ < 2) (hf : IsMollifier f) (hN : 1 ≤ N) (b : Bool) {g : ℂ → ℝ} (hgc : Continuous g)
    (hgs : HasCompactSupport g) (hg0 : ∀ z, 0 ≤ g z) :
    ∃ Y Z : ℕ → Ω → ℝ≥0∞, (∀ k, AEMeasurable (Y k) P) ∧ (∀ k, AEMeasurable (Z k) P) ∧
      (∀ᵐ ω ∂P, ∑' k, Y k ω ≠ ∞) ∧ (∀ᵐ ω ∂P, ∑' k, Z k ω ^ 2 ≠ ∞) ∧
      ∀ᵐ ω ∂P, ∀ᶠ k in atTop, edist (ENNReal.ofReal (envConst γ f N b) * envMass γ f b hC N k g ω)
        (∫⁻ z, ENNReal.ofReal (g z) ∂(LatticeProb.LQG.lqgApprox γ (Hc ω) (2 ^ (-(k : ℝ) / N)))) ≤ Y k ω + Z k ω := by
  obtain ⟨H, hHcont, hHm, hHae⟩ := hGFF.exists_jointlyMeasurable_circleAverage
  have hgm : Measurable g := hgc.measurable
  have hgint : Integrable g := hgc.integrable_of_hasCompactSupport hgs
  obtain ⟨R0, hR0⟩ := hgs.isCompact.isBounded.exists_norm_le
  set R : ℝ := max R0 0 + 1 with hRdef
  have hR : 0 < R := by have := le_max_right R0 0; linarith
  have hgR : ∀ k z, g z ≠ 0 → ‖z‖ + scaleK N k ≤ R := fun k z hz => by
    have h1 := hR0 z (subset_tsupport g (Function.mem_support.2 hz))
    have h2 := scaleK_le_one N k
    have h3 := le_max_left R0 0
    linarith
  obtain ⟨C, hCb⟩ := hgc.bounded_above_of_compact_support hgs
  have hC0 : ∀ z, |g z| ≤ C := fun z => by simpa [Real.norm_eq_abs] using hCb z
  obtain ⟨δ, hδ0, hδγ, he⟩ := exists_exponent hγ0 hγ2
  have hc0 : 0 ≤ envConst γ f N b := (envConst_pos_of_isMollifier hf N b).le
  have hI : ∫⁻ z, ENNReal.ofReal (g z) ≠ ⊤ := hgint.lintegral_lt_top.ne
  have hV : Measurable fun ω => ENNReal.ofReal (Real.exp (γ * Hc ω R 0)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul (hGFF.measurable_circle R 0 hR)))
  refine ⟨splitY γ (γ + δ) f N b g Hc H R, splitZ γ (γ + δ) f N b g Hc H R, fun k => ?_, fun k => ?_, ?_, ?_, ?_⟩
  · exact (hV.mul (measurable_thickMass γ (γ + δ) f N b hgm hHm hR k)).aemeasurable
  · exact (hV.mul (ENNReal.measurable_ofReal.comp (measurable_const.mul (continuous_abs.measurable.comp
      (measurable_thinInt γ (γ + δ) f N b hgm hHm hR k))))).aemeasurable
  · filter_upwards [ae_tsum_thickMass_ne_top hγ0 hγ2 hf hGFF hrad hN b hR hHm hHae hgm hg0 hgint hgR hδ0] with ω h
    unfold splitY
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h
  · filter_upwards [ae_tsum_thinSq_ne_top hγ0 hγ2 hf hGFF hrad hN b hR hHm hHae hgc hgs hgR hC0 hδγ he] with ω h
    unfold splitZ
    simp_rw [mul_pow]
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) h
  · have hmods : ∀ᵐ ω ∂P, ∀ k z, envWindow γ f (hC ω) (Hc ω) N b (scaleK N k) z =
        winModel γ f N b H (scaleK N k) z ω :=
      ae_all_iff.2 fun k => ae_envWindow_eq_winModel hf hGFF hrad hN b (scaleK_pos N k) hHae
    have hfins : ∀ᵐ ω ∂P, ∀ k z, envWindow γ f (hC ω) (Hc ω) N b (scaleK N k) z < ⊤ :=
      ae_all_iff.2 fun k => ae_envWindow_lt_top_all hf hGFF hrad hN b (scaleK_pos N k)
    have hthins : ∀ᵐ ω ∂P, ∀ k, thinMass γ (γ + δ) f N b g H R k ω < ⊤ := by
      refine ae_all_iff.2 fun k => ?_
      have hle := lintegral_thinMass_le hγ0 hγ2 hf hGFF hrad hN b hR hHm hHae hgm hg0 k (hgR k) (γ + δ)
      exact ae_lt_top' (measurable_thinMass γ (γ + δ) f N b hgm hHm hR k).aemeasurable
        (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI) hle)
    filter_upwards [hmods, hfins, hthins, hHae] with ω h1 h2 h3 h4
    refine Eventually.of_forall fun k => ?_
    exact edist_split_pointwise hγ0 b hc0 k hgm hg0 hgint ω hHm (h4 · ·)
      (hHcont ω _ (scaleK_pos N k)).measurable (h1 k) (fun z => (h1 k z) ▸ h2 k z) (h3 k)

/-- **The envelope mass and the circle mass differ by a quantity tending to `0`**: a bound by a summable and a square summable
sequence, eventually, implies convergence to `0`. -/
theorem tendsto_of_split {Y Z d : ℕ → Ω → ℝ≥0∞} (hY : ∀ᵐ ω ∂P, ∑' k, Y k ω ≠ ∞) (hZ : ∀ᵐ ω ∂P, ∑' k, Z k ω ^ 2 ≠ ∞)
    (hd : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, d k ω ≤ Y k ω + Z k ω) :
    ∀ᵐ ω ∂P, Tendsto (fun k => d k ω) atTop (𝓝 0) := by
  filter_upwards [hY, hZ, hd] with ω h1 h2 h3
  have hy : Tendsto (fun k => Y k ω) atTop (𝓝 0) := ENNReal.tendsto_atTop_zero_of_tsum_ne_top h1
  have hz2 : Tendsto (fun k => Z k ω ^ 2) atTop (𝓝 0) := ENNReal.tendsto_atTop_zero_of_tsum_ne_top h2
  have hz : Tendsto (fun k => Z k ω) atTop (𝓝 0) := by
    have h := ((ENNReal.continuous_rpow_const (y := (1 : ℝ) / 2)).tendsto 0).comp hz2
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h
    refine h.congr fun k => ?_
    simp only [Function.comp_apply]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have := hy.add hz
  rw [add_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds this (Eventually.of_forall fun k => zero_le) h3

end SheffieldWang
end MatedCRT
