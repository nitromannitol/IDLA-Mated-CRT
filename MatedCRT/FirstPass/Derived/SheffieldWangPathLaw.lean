-- Adapted from Leonardo Bonanno's lean-formalizations (QuantumZipper/Proofs/Zipper/AreaWinMkBM.lean:
-- `map_restrict_path_preBM` and `lintegral_comp_preBM_eq`)
import MatedCRT.FirstPass.Derived.SheffieldWangRiemann

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Functionals of a Brownian path on the rational times

The law of a pre-Brownian motion on a countable set of times is determined by its finite marginals
(`lintegral_comp_preBM_eq`). The window functional of Sheffield–Wang (2016), p. 10, is a functional of the
whole path, but on good paths it is the iterated `limsup` of the Riemann sums `radialApprox`, which involve
the path at rational times only, and the `limsup` of measurable functions is measurable. Hence the mean of the
window functional is the same for any two pre-Brownian motions with good paths.

* `ratTimes`: the nonnegative rational times, a countable set.
* `windowLim`, `windowFun`: the functional through `limsup` of the Riemann sums, and its supremum
  (`b = true`) or infimum (otherwise) over the rational window `envDeltaSet N`.
* `windowFun_eq_of_good`: on good paths it is the supremum or infimum of `exp (radialInt)`.
* `lintegral_windowFun_eq`: the mean of the functional is the same for any two pre-Brownian motions.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function Real
open scoped Topology NNReal ENNReal Interval
open LQGDimension.ExistAsm

namespace MatedCRT
namespace SheffieldWang

/-- The law of the path `(B t)_{t ∈ D}` of a pre-Brownian motion on a finite subset. -/
theorem map_restrict_path_preBM {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {D : Set ℝ≥0} (I : Finset D) :
    P.map (fun ω (i : I) => B i.1.1 ω) =
      (BrownianReal.projectiveFamily (I.map (Embedding.subtype _))).map
        (fun (g : (I.map (Embedding.subtype _)) → ℝ) (i : I) =>
          g ⟨i.1.1, Finset.mem_map_of_mem _ i.2⟩) := by
  set J := I.map (Embedding.subtype _)
  have hL := hB.hasLaw J
  have he : Measurable (fun (g : J → ℝ) (i : I) => g ⟨i.1.1, Finset.mem_map_of_mem _ i.2⟩) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  rw [← hL.map_eq, AEMeasurable.map_map_of_aemeasurable he.aemeasurable hL.aemeasurable]
  rfl

/-- Functionals of a pre-Brownian path on a countable time set have the same mean for any two
pre-Brownian motions. -/
theorem lintegral_comp_preBM_eq {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {B : ℝ≥0 → Ω → ℝ} {B' : ℝ≥0 → Ω' → ℝ} (hB : IsPreBrownianReal B P)
    (hB' : IsPreBrownianReal B' P') {D : Set ℝ≥0} (hD : D.Countable)
    {Φ : (D → ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (fun t : D => B t ω) ∂P = ∫⁻ ω, Φ (fun t : D => B' t ω) ∂P' := by
  have : Countable D := hD.to_subtype
  have hF : AEMeasurable (fun ω (t : D) => B t ω) P :=
    AEMeasurable.of_eval fun t => hB.aemeasurable t
  have hF' : AEMeasurable (fun ω (t : D) => B' t ω) P' :=
    AEMeasurable.of_eval fun t => hB'.aemeasurable t
  have hmaps : P.map (fun ω (t : D) => B t ω) = P'.map (fun ω (t : D) => B' t ω) := by
    have h1 : IsProjectiveLimit (P.map (fun ω (t : D) => B t ω))
        (fun I : Finset D => (P'.map (fun ω (t : D) => B' t ω)).map I.restrict) := by
      intro I
      show _ = (P'.map (fun ω (t : D) => B' t ω)).map I.restrict
      rw [AEMeasurable.map_map_of_aemeasurable (Finset.measurable_restrict _).aemeasurable hF,
        AEMeasurable.map_map_of_aemeasurable (Finset.measurable_restrict _).aemeasurable hF']
      exact (map_restrict_path_preBM hB I).trans (map_restrict_path_preBM hB' I).symm
    have h2 : IsProjectiveLimit (P'.map (fun ω (t : D) => B' t ω))
        (fun I : Finset D => (P'.map (fun ω (t : D) => B' t ω)).map I.restrict) :=
      fun _ => rfl
    exact h1.unique h2
  rw [← lintegral_map' hΦ.aemeasurable hF, ← lintegral_map' hΦ.aemeasurable hF', hmaps]

/-- The nonnegative rational times. -/
def ratTimes : Set ℝ≥0 := {t | ∃ q : ℚ, (q : ℝ) = t}

theorem ratTimes_countable : ratTimes.Countable :=
  (Set.countable_range (fun q : ℚ => (q : ℝ).toNNReal)).mono (by
    intro t ht
    obtain ⟨q, hq⟩ := ht
    exact ⟨q, by simp only [hq, Real.toNNReal_coe]⟩)

instance : Countable ratTimes := ratTimes_countable.to_subtype

theorem toNNReal_mem_ratTimes (k m : ℕ) {N : ℕ} {Δ : ℝ} (hΔ : Δ ∈ envDeltaSet N) :
    ((k : ℝ) / m + Δ).toNNReal ∈ ratTimes := by
  obtain ⟨h0, -, q, hq⟩ := hΔ
  refine ⟨(k : ℚ) / m + q, ?_⟩
  rw [Real.coe_toNNReal _ (by positivity)]
  push_cast
  rw [hq]

open Classical in
/-- The path with coordinates `x` on the rational times, extended by `0`. -/
def yx (x : ratTimes → ℝ) (t : ℝ) : ℝ :=
  if h : t.toNNReal ∈ ratTimes then x ⟨t.toNNReal, h⟩ else 0

theorem measurable_yx (t : ℝ) : Measurable fun x : ratTimes → ℝ => yx x t := by
  by_cases h : t.toNNReal ∈ ratTimes
  · have : (fun x : ratTimes → ℝ => yx x t) = fun x => x ⟨t.toNNReal, h⟩ := by
      funext x; simp [yx, h]
    rw [this]; exact measurable_pi_apply _
  · have : (fun x : ratTimes → ℝ => yx x t) = fun _ => 0 := by
      funext x; simp [yx, h]
    rw [this]; exact measurable_const

theorem measurable_radialApprox (γ : ℝ) (f : ℂ → ℝ) (Δ : ℝ) (m T : ℕ) :
    Measurable fun x : ratTimes → ℝ => radialApprox γ f (yx x) Δ m T := by
  unfold radialApprox rsum
  exact measurable_const.mul ((Finset.measurable_sum _ fun k _ =>
    measurable_const.mul (measurable_yx _)).sub measurable_const)

/-- The functional of a path: the iterated `limsup` of the exponentials of the Riemann sums. -/
def windowLim (γ : ℝ) (f : ℂ → ℝ) (Δ : ℝ) (y : ℝ → ℝ) : ℝ≥0∞ :=
  limsup (fun T : ℕ => limsup (fun n : ℕ =>
    ENNReal.ofReal (Real.exp (radialApprox γ f y Δ (n + 1) T))) atTop) atTop

/-- The supremum (`b = true`) or infimum (otherwise) over the rational window of `windowLim`. -/
def windowFun (γ : ℝ) (f : ℂ → ℝ) (N : ℕ) (b : Bool) (y : ℝ → ℝ) : ℝ≥0∞ :=
  if b then ⨆ Δ ∈ envDeltaSet N, windowLim γ f Δ y else ⨅ Δ ∈ envDeltaSet N, windowLim γ f Δ y

theorem measurable_windowLim (γ : ℝ) (f : ℂ → ℝ) (Δ : ℝ) :
    Measurable fun x : ratTimes → ℝ => windowLim γ f Δ (yx x) := by
  unfold windowLim
  refine Measurable.limsup fun T => Measurable.limsup fun n => ?_
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_radialApprox γ f Δ (n + 1) T))

theorem measurable_windowFun (γ : ℝ) (f : ℂ → ℝ) (N : ℕ) (b : Bool) :
    Measurable fun x : ratTimes → ℝ => windowFun γ f N b (yx x) := by
  unfold windowFun
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    exact Measurable.biInf _ (envDeltaSet_countable N) fun Δ _ => measurable_windowLim γ f Δ
  · simp only [ite_true]
    exact Measurable.biSup _ (envDeltaSet_countable N) fun Δ _ => measurable_windowLim γ f Δ

/-- On good paths, `windowLim` is `exp (radialInt)`. -/
theorem windowLim_eq_of_good {f : ℂ → ℝ} (hfc : Continuous f) (hfk : HasCompactSupport f) {y : ℝ → ℝ}
    (hy : GoodPath y) (γ : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    windowLim γ f Δ y = ENNReal.ofReal (Real.exp (radialInt γ f y Δ)) := by
  unfold windowLim
  have hin : ∀ T : ℕ, limsup (fun n : ℕ => ENNReal.ofReal (Real.exp (radialApprox γ f y Δ (n + 1) T))) atTop =
      ENNReal.ofReal (Real.exp (2 * π * γ * ∫ t in (0 : ℝ)..T, (y (t + Δ) - γ * Δ / 2) * envWeight f t)) := by
    intro T
    refine Tendsto.limsup_eq ?_
    exact (ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto _).comp
      (tendsto_radialApprox hfc hfk hy.1 γ Δ T)))
  simp_rw [hin]
  refine Tendsto.limsup_eq ?_
  exact ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto _).comp
    (tendsto_radialApprox_horizon hfc hfk hy γ hΔ))

theorem radialApprox_congr {γ : ℝ} {f : ℂ → ℝ} {y₁ y₂ : ℝ → ℝ} {Δ : ℝ} {m T : ℕ}
    (h : ∀ k : ℕ, y₁ ((k : ℝ) / m + Δ) = y₂ ((k : ℝ) / m + Δ)) :
    radialApprox γ f y₁ Δ m T = radialApprox γ f y₂ Δ m T := by
  unfold radialApprox rsum
  simp only [h]

theorem windowLim_congr {γ : ℝ} {f : ℂ → ℝ} {y₁ y₂ : ℝ → ℝ} {Δ : ℝ}
    (h : ∀ k m : ℕ, y₁ ((k : ℝ) / m + Δ) = y₂ ((k : ℝ) / m + Δ)) :
    windowLim γ f Δ y₁ = windowLim γ f Δ y₂ := by
  unfold windowLim
  simp only [radialApprox_congr (fun k => h k _)]

/-! ### Goodness of a path as a functional of the rational coordinates -/

/-- A cut-off equal to `1` on the unit disc, so that `envWeight f₀ t = e^{-2t}` for `t ≥ 0`. -/
def cutoff (z : ℂ) : ℝ := max 0 (min 1 (2 - ‖z‖))

theorem continuous_cutoff : Continuous cutoff := by
  unfold cutoff; fun_prop

theorem hasCompactSupport_cutoff : HasCompactSupport cutoff := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 2) fun z hz => ?_
  have : 2 < ‖z‖ := by simpa using hz
  have h : min 1 (2 - ‖z‖) ≤ 0 := (min_le_right _ _).trans (by linarith)
  simp only [cutoff, max_eq_left h]

theorem envWeight_cutoff {t : ℝ} (ht : 0 ≤ t) : envWeight cutoff t = Real.exp (-2 * t) := by
  have h1 : ‖((Real.exp (-t) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by linarith)
  have h2 : cutoff ((Real.exp (-t) : ℝ) : ℂ) = 1 := by
    unfold cutoff
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  rw [envWeight, h2, one_mul]

theorem cutoff_nonneg (z : ℂ) : 0 ≤ cutoff z := le_max_left _ _

/-- The Riemann sums of `∫ |y(u)| e^{-2u} du`, iterated `limsup`. -/
def absLim (y : ℝ → ℝ) : ℝ≥0∞ :=
  limsup (fun T : ℕ => limsup (fun n : ℕ =>
    ENNReal.ofReal (rsum cutoff (n + 1) T (fun t => |y t|))) atTop) atTop

theorem measurable_absLim : Measurable fun x : ratTimes → ℝ => absLim (yx x) := by
  unfold absLim
  refine Measurable.limsup fun T => Measurable.limsup fun n => ?_
  unfold rsum
  exact ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun k _ =>
    measurable_const.mul (continuous_abs.measurable.comp (measurable_yx _)))

theorem absLim_congr {y₁ y₂ : ℝ → ℝ} (h : ∀ k m : ℕ, y₁ ((k : ℝ) / m) = y₂ ((k : ℝ) / m)) :
    absLim y₁ = absLim y₂ := by
  unfold absLim rsum
  simp only [h]

theorem integral_abs_mul_cutoff {y : ℝ → ℝ} (T : ℕ) :
    ∫ t in (0 : ℝ)..T, |y t| * envWeight cutoff t = ∫ t in (0 : ℝ)..T, ‖y t * Real.exp (-2 * t)‖ := by
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le (by positivity)] at ht
  simp only [envWeight_cutoff ht.1, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]

theorem limsup_inner_absLim {y : ℝ → ℝ} (hy : Continuous y) (T : ℕ) :
    limsup (fun n : ℕ => ENNReal.ofReal (rsum cutoff (n + 1) T (fun t => |y t|))) atTop =
      ENNReal.ofReal (∫ t in (0 : ℝ)..T, ‖y t * Real.exp (-2 * t)‖) := by
  rw [← integral_abs_mul_cutoff]
  refine Tendsto.limsup_eq (ENNReal.tendsto_ofReal ?_)
  have := tendsto_integral_step continuous_cutoff hasCompactSupport_cutoff T (g := fun t => |y t|) hy.abs
  refine this.congr fun n => ?_
  exact integral_step_eq_rsum continuous_cutoff (n + 1) T (Nat.succ_pos n) (fun t => |y t|)

/-- A continuous path with `y(u) e^{-2u}` integrable has finite `absLim`. -/
theorem absLim_lt_top_of_integrable {y : ℝ → ℝ} (hy : Continuous y)
    (hint : IntegrableOn (fun u => y u * Real.exp (-2 * u)) (Ioi (0 : ℝ))) : absLim y < ⊤ := by
  unfold absLim
  simp_rw [limsup_inner_absLim hy]
  have : Tendsto (fun T : ℕ => ENNReal.ofReal (∫ t in (0 : ℝ)..T, ‖y t * Real.exp (-2 * t)‖)) atTop
      (𝓝 (ENNReal.ofReal (∫ t in Ioi (0 : ℝ), ‖y t * Real.exp (-2 * t)‖))) :=
    ENNReal.tendsto_ofReal (intervalIntegral_tendsto_integral_Ioi 0 hint.norm tendsto_natCast_atTop_atTop)
  rw [this.limsup_eq]
  exact ENNReal.ofReal_lt_top

/-- A continuous path with finite `absLim` has `y(u) e^{-2u}` integrable. -/
theorem integrableOn_of_absLim_lt_top {y : ℝ → ℝ} (hy : Continuous y) (h : absLim y < ⊤) :
    IntegrableOn (fun u => y u * Real.exp (-2 * u)) (Ioi (0 : ℝ)) := by
  unfold absLim at h
  simp_rw [limsup_inner_absLim hy] at h
  obtain ⟨b, hb1, hb2⟩ := exists_between h
  have hev := Filter.eventually_lt_of_limsup_lt hb1
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded b.toReal 0
    (b := fun T : ℕ => (T : ℝ)) (l := atTop) (fun T => ?_) tendsto_natCast_atTop_atTop ?_
  · exact (hy.mul (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · filter_upwards [hev] with T hT
    have hint : 0 ≤ ∫ t in (0 : ℝ)..T, ‖y t * Real.exp (-2 * t)‖ :=
      intervalIntegral.integral_nonneg (by positivity) fun _ _ => norm_nonneg _
    exact ((ENNReal.ofReal_lt_iff_lt_toReal hint hb2.ne).1 hT).le

/-! ### Transfer of almost sure properties and of means from `swBM` -/

/-- The path of the rational coordinates of the fixed Wiener motion, and the continuous time version of a
process. -/
theorem yx_coord_eq {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {ω : Ω} {t : ℝ} (h : t.toNNReal ∈ ratTimes) :
    yx (fun d : ratTimes => B d ω) t = B t.toNNReal ω := by
  simp [yx, h]

theorem div_toNNReal_mem (k m : ℕ) : ((k : ℝ) / m).toNNReal ∈ ratTimes :=
  ⟨(k : ℚ) / m, by rw [Real.coe_toNNReal _ (by positivity)]; push_cast; rfl⟩

/-- A measurable property of the rational coordinates which holds almost surely for the fixed Wiener
motion holds almost surely for any pre-Brownian motion. -/
theorem ae_coord_of_ae_swBM {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {S : Set (ratTimes → ℝ)} (hS : MeasurableSet S)
    (h : ∀ᵐ ω ∂stdP, (fun d : ratTimes => swBM d ω) ∈ S) :
    ∀ᵐ ω ∂P, (fun d : ratTimes => B d ω) ∈ S := by
  have hΦ : Measurable (Sᶜ.indicator (fun _ : ratTimes → ℝ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hS.compl
  have h1 := lintegral_comp_preBM_eq hB isBrownianReal_swBM.toIsPreBrownianReal ratTimes_countable hΦ
  have h2 : ∫⁻ ω, Sᶜ.indicator (fun _ : ratTimes → ℝ => (1 : ℝ≥0∞)) (fun d : ratTimes => swBM d ω) ∂stdP = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [h] with ω hω
    simp [hω]
  rw [h2] at h1
  have hm : AEMeasurable (fun ω => Sᶜ.indicator (fun _ : ratTimes → ℝ => (1 : ℝ≥0∞)) (fun d : ratTimes => B d ω)) P :=
    hΦ.comp_aemeasurable (AEMeasurable.of_eval fun t => hB.aemeasurable t)
  have h3 := (lintegral_eq_zero_iff' hm).1 h1
  filter_upwards [h3] with ω hω
  by_contra hn
  simp [hn] at hω

/-- The paths of a pre-Brownian motion with continuous paths are almost surely good. -/
theorem ae_goodPath {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hc : ∀ᵐ ω ∂P, Continuous fun t : ℝ => B t.toNNReal ω) :
    ∀ᵐ ω ∂P, GoodPath fun t : ℝ => B t.toNNReal ω := by
  have hS : MeasurableSet {x : ratTimes → ℝ | absLim (yx x) < ⊤} :=
    measurableSet_lt measurable_absLim measurable_const
  have hsw : ∀ᵐ ω ∂stdP, (fun d : ratTimes => swBM d ω) ∈ {x : ratTimes → ℝ | absLim (yx x) < ⊤} := by
    filter_upwards [continuous_swBMAt_ae, ae_integrableOn_swBM_weight continuous_cutoff hasCompactSupport_cutoff]
      with ω hcω hint
    have hint' : IntegrableOn (fun u => swBMAt u ω * Real.exp (-2 * u)) (Ioi (0 : ℝ)) :=
      hint.congr_fun (fun t ht => by simp only [envWeight_cutoff (le_of_lt ht)]) measurableSet_Ioi
    have h1 := absLim_lt_top_of_integrable hcω hint'
    have h2 : absLim (yx fun d : ratTimes => swBM d ω) = absLim (fun t => swBMAt t ω) :=
      absLim_congr fun k m => yx_coord_eq (B := swBM) (div_toNNReal_mem k m)
    show absLim (yx fun d : ratTimes => swBM d ω) < ⊤
    rw [h2]; exact h1
  have hB' := ae_coord_of_ae_swBM hB hS hsw
  filter_upwards [hB', hc] with ω hω hcω
  refine ⟨hcω, integrableOn_of_absLim_lt_top hcω ?_⟩
  have h1 : absLim (yx fun d : ratTimes => B d ω) < ⊤ := hω
  have h2 : absLim (yx fun d : ratTimes => B d ω) = absLim (fun t : ℝ => B t.toNNReal ω) :=
    absLim_congr fun k m => yx_coord_eq (B := B) (div_toNNReal_mem k m)
  rwa [h2] at h1

theorem windowFun_eq_of_good {f : ℂ → ℝ} (hfc : Continuous f) (hfk : HasCompactSupport f) {y : ℝ → ℝ}
    (hy : GoodPath y) (γ : ℝ) (N : ℕ) (b : Bool) :
    windowFun γ f N b y =
      if b then ⨆ Δ ∈ envDeltaSet N, ENNReal.ofReal (Real.exp (radialInt γ f y Δ))
      else ⨅ Δ ∈ envDeltaSet N, ENNReal.ofReal (Real.exp (radialInt γ f y Δ)) := by
  unfold windowFun
  split_ifs
  · exact iSup_congr fun Δ => iSup_congr fun hΔ => windowLim_eq_of_good hfc hfk hy γ hΔ.1
  · exact iInf_congr fun Δ => iInf_congr fun hΔ => windowLim_eq_of_good hfc hfk hy γ hΔ.1

theorem windowFun_yx_eq {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (ω : Ω) (γ : ℝ) (f : ℂ → ℝ) (N : ℕ) (b : Bool) :
    windowFun γ f N b (yx fun d : ratTimes => B d ω) = windowFun γ f N b (fun t : ℝ => B t.toNNReal ω) := by
  unfold windowFun
  split_ifs
  · exact iSup_congr fun Δ => iSup_congr fun hΔ =>
      windowLim_congr fun k m => yx_coord_eq (toNNReal_mem_ratTimes k m hΔ)
  · exact iInf_congr fun Δ => iInf_congr fun hΔ =>
      windowLim_congr fun k m => yx_coord_eq (toNNReal_mem_ratTimes k m hΔ)

/-- **The mean of the window functional of a path is the same for every pre-Brownian motion with
continuous paths**: it is `envDen`, the one of the fixed Wiener motion. -/
theorem lintegral_windowFun_path {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hc : ∀ᵐ ω ∂P, Continuous fun t : ℝ => B t.toNNReal ω) {f : ℂ → ℝ} (hfc : Continuous f)
    (hfk : HasCompactSupport f) (γ : ℝ) (N : ℕ) (b : Bool) :
    ∫⁻ ω, (if b then ⨆ Δ ∈ envDeltaSet N,
        ENNReal.ofReal (Real.exp (radialInt γ f (fun t : ℝ => B t.toNNReal ω) Δ))
      else ⨅ Δ ∈ envDeltaSet N,
        ENNReal.ofReal (Real.exp (radialInt γ f (fun t : ℝ => B t.toNNReal ω) Δ)))  ∂P = envDen γ f N b := by
  have h1 := lintegral_comp_preBM_eq hB isBrownianReal_swBM.toIsPreBrownianReal ratTimes_countable
    (Φ := fun x => windowFun γ f N b (yx x)) (measurable_windowFun γ f N b)
  have hL : ∀ᵐ ω ∂P, windowFun γ f N b (yx fun d : ratTimes => B d ω) =
      (if b then ⨆ Δ ∈ envDeltaSet N,
        ENNReal.ofReal (Real.exp (radialInt γ f (fun t : ℝ => B t.toNNReal ω) Δ))
      else ⨅ Δ ∈ envDeltaSet N,
        ENNReal.ofReal (Real.exp (radialInt γ f (fun t : ℝ => B t.toNNReal ω) Δ))) := by
    filter_upwards [ae_goodPath hB hc] with ω hω
    rw [windowFun_yx_eq, windowFun_eq_of_good hfc hfk hω]
  have hsw : ∀ᵐ ω ∂stdP, Continuous fun t : ℝ => swBM t.toNNReal ω := continuous_swBMAt_ae
  have hR : ∀ᵐ ω ∂stdP, windowFun γ f N b (yx fun d : ratTimes => swBM d ω) =
      (if b then ⨆ Δ ∈ envDeltaSet N, ENNReal.ofReal (Real.exp (envFun γ f Δ ω))
      else ⨅ Δ ∈ envDeltaSet N, ENNReal.ofReal (Real.exp (envFun γ f Δ ω))) := by
    filter_upwards [ae_goodPath isBrownianReal_swBM.toIsPreBrownianReal hsw] with ω hω
    rw [windowFun_yx_eq, windowFun_eq_of_good hfc hfk hω]
    rfl
  rw [lintegral_congr_ae hL, lintegral_congr_ae hR] at h1
  exact h1

end SheffieldWang
end MatedCRT
