import MatedCRT.FirstPass.Derived.SheffieldWangEnvMeasurable
import MatedCRT.FirstPass.Derived.SheffieldWangRadialMean
import MatedCRT.FirstPass.Derived.SheffieldWangVague
import MatedCRT.FirstPass.Derived.SheffieldWangWindowLimits
import MatedCRT.FirstPass.Derived.LQGMeasureChartPerturb

/-!
# The harmonic shift of the envelopes on a disc

Let `G` be the pairings of a field on `ℂ` which, on the test functions supported in a disc `D`, are those of a
distribution `g` on `D` plus the integral against a function `u` harmonic in `D`, and let `H` be circle averages
which are those of `g` plus `u` on the closed discs in `D`. By the mean value property with a radial weight, the
smooth exponent of `G` is that of `g` plus `γ u(z)` at every `z` with `B̄_ε(z) ⊆ D`. Hence on a compact subset of
`D` and at small scales, the envelope and circle approximation measures of `g` are those of `G` with the density
`e^{-γ u}`, and the vague limits are transported (Sheffield–Wang (2016), §2 and p. 11).

* `MatedCRT.SheffieldWang.smoothExponent_shift`: the shift of the smooth exponent.
* `MatedCRT.SheffieldWang.envelope_vague_limits_on_disc`: from the window limits of `G` to the vague limits of the
  envelopes and the circle approximations of `g` on the disc.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace MatedCRT.SheffieldWang

open LQGMeasureChart

/-- A density which is the product of a density measurable on `K` and a weight inverse to a measurable weight has
the same restriction to `K`. -/
theorem restrict_withDensity_eq_of_mul {K : Set ℂ} (hK : MeasurableSet K) {ρd ρw w w' : ℂ → ℝ≥0∞}
    (hρd : AEMeasurable ρd (volume.restrict K)) (hw : AEMeasurable w (volume.restrict K))
    (hw' : AEMeasurable w' (volume.restrict K))
    (hpt : ∀ z ∈ K, ρw z = w' z * ρd z ∧ w z * w' z = 1) :
    (volume.withDensity ρd).restrict K = ((volume.withDensity ρw).withDensity w).restrict K := by
  have hae : ∀ᵐ z ∂(volume.restrict K), z ∈ K := ae_restrict_mem hK
  have hρw : AEMeasurable ρw (volume.restrict K) :=
    (hw'.mul hρd).congr (by filter_upwards [hae] with z hz using ((hpt z hz).1).symm)
  rw [restrict_withDensity hK, restrict_withDensity hK, restrict_withDensity hK, ← withDensity_mul₀ hρw hw]
  refine withDensity_congr_ae ?_
  filter_upwards [hae] with z hz
  obtain ⟨h1, h2⟩ := hpt z hz
  rw [Pi.mul_apply, h1]
  calc ρd z = ρd z * (w z * w' z) := by rw [h2, mul_one]
    _ = w' z * ρd z * w z := by ring

/-- **The harmonic shift of the smooth exponent.** -/
theorem smoothExponent_shift {γ : ℝ} {f : ℂ → ℝ} (hf : IsMollifier f) {c : ℂ} {r : ℝ}
    (g : LQGMetric.DistOn (disc c r)) (Gw : (ℂ → ℝ) → ℝ) {uu : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd uu (ball c r))
    (hG : ∀ φ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ ball c r →
      Gw φ = pairFun g φ + ∫ x, uu x * φ x) {ε : ℝ} (hε : 0 < ε) {z : ℂ}
    (hz : closedBall z ε ⊆ ball c r) :
    smoothExponent γ f Gw ε z = smoothExponent γ f (pairFun g) ε z + γ * uu z := by
  have hφd : ContDiff ℝ (⊤ : ℕ∞) fun w => mollScale f ε (z - w) :=
    contDiff_const.mul (hf.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hφs : tsupport (fun w => mollScale f ε (z - w)) ⊆ ball c r :=
    (tsupport_mollScale_sub_subset hf hε z).trans (ball_subset_closedBall.trans hz)
  have h1 := hG _ hφd (hasCompactSupport_mollScale_sub hf hε z) hφs
  have h2 := integral_mul_mollScale_sub_of_harmonic hf hu hε hz
  unfold smoothExponent
  rw [h1, h2]
  ring

/-- Compact sets of a disc are at positive distance of its complement: small discs around their points stay in it. -/
theorem eventually_closedBall_subset {c : ℂ} {r : ℝ} {K : Set ℂ} (hK : IsCompact K) (hKV : K ⊆ ball c r)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) :
    ∀ᶠ k in atTop, ∀ z ∈ K, closedBall z (t k) ⊆ ball c r := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open isOpen_ball hKV
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with k hk z hz
  exact (closedBall_subset_cthickening hz (t k)).trans ((cthickening_mono hk.le K).trans hsub)

/-- The scales `2^{-k/N}` tend to `0`. -/
theorem tendsto_two_rpow_neg_div (N : ℕ) (hN : 1 ≤ N) :
    Tendsto (fun k : ℕ => (2 : ℝ) ^ (-(k : ℝ) / N)) atTop (𝓝 0) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hr0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(1 : ℝ) / N) := by positivity
  have hr1 : (2 : ℝ) ^ (-(1 : ℝ) / N) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (div_neg_of_neg_of_pos (by norm_num) hNpos)
  refine (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).congr fun j => ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

open Classical in
/-- The weight `-u` on the disc, `0` off it. -/
def discWeight (c : ℂ) (r : ℝ) (uu : ℂ → ℝ) : ℂ → ℝ :=
  (ball c r).piecewise (fun z => -uu z) fun _ => 0

open Classical in
theorem discWeight_of_mem {c : ℂ} {r : ℝ} {uu : ℂ → ℝ} {z : ℂ} (hz : z ∈ ball c r) :
    discWeight c r uu z = -uu z := by
  unfold discWeight
  rw [Set.piecewise_eq_of_mem _ _ _ hz]

open Classical in
theorem measurable_discWeight {c : ℂ} {r : ℝ} {uu : ℂ → ℝ} (hu : ContinuousOn uu (ball c r)) :
    Measurable (discWeight c r uu) := by
  have h1 : ContinuousOn (fun z => -uu z) (ball c r) := hu.neg
  exact ContinuousOn.measurable_piecewise h1 continuousOn_const measurableSet_ball

theorem continuousOn_discWeight {c : ℂ} {r : ℝ} {uu : ℂ → ℝ} (hu : ContinuousOn uu (ball c r)) :
    ContinuousOn (discWeight c r uu) (ball c r) :=
  hu.neg.congr fun _ hz => discWeight_of_mem hz

/-- **The upper envelope of the field on the disc is the harmonic shift of the whole-plane upper envelope**,
on a compact subset of the disc and at small scales. -/
theorem envSup_restrict_eq {γ : ℝ} {f : ℂ → ℝ} (hf : IsMollifier f) {c : ℂ} {r : ℝ}
    (g : LQGMetric.DistOn (disc c r)) (Gw : (ℂ → ℝ) → ℝ) {uu : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd uu (ball c r))
    (hG : ∀ φ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ ball c r →
      Gw φ = pairFun g φ + ∫ x, uu x * φ x) {N : ℕ} (hN : 1 ≤ N) {K : Set ℂ} (hK : IsCompact K)
    (hKV : K ⊆ ball c r) :
    ∀ᶠ k in atTop, (envSup γ f (ball c r) (pairFun g) N k).restrict K =
      ((envSup γ f univ Gw N k).withDensity
        fun z => ENNReal.ofReal (Real.exp (γ * discWeight c r uu z))).restrict K := by
  filter_upwards [eventually_closedBall_subset hK hKV (tendsto_two_rpow_neg_div N hN)] with k hk
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have ha : 0 < (2 : ℝ) ^ (-((k : ℝ) + 1) / N) := Real.rpow_pos_of_pos two_pos _
  have hab : (2 : ℝ) ^ (-((k : ℝ) + 1) / N) < (2 : ℝ) ^ (-(k : ℝ) / N) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by
      rw [div_lt_div_iff_of_pos_right hNpos]
      linarith)
  have hshift : ∀ z ∈ K, ∀ ε ∈ Icc ((2 : ℝ) ^ (-((k : ℝ) + 1) / N)) ((2 : ℝ) ^ (-(k : ℝ) / N)),
      smoothExponent γ f Gw ε z = smoothExponent γ f (pairFun g) ε z + γ * uu z := fun z hz ε hε =>
    smoothExponent_shift hf g Gw hu hG (ha.trans_le hε.1)
      ((closedBall_subset_closedBall hε.2).trans (hk z hz))
  have hum : ContinuousOn uu K := hu.continuousOn.mono hKV
  have hw' : AEMeasurable (fun z => ENNReal.ofReal (Real.exp (γ * uu z))) (volume.restrict K) :=
    ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hum)).aemeasurable
      hK.measurableSet).ennreal_ofReal
  have hw : AEMeasurable (fun z => ENNReal.ofReal (Real.exp (γ * discWeight c r uu z)))
      (volume.restrict K) :=
    ((Real.measurable_exp.comp (measurable_const.mul
      (measurable_discWeight hu.continuousOn))).ennreal_ofReal).aemeasurable
  have hρ := aemeasurable_iSup_smoothDensity hf γ g hK ha hab hk
  unfold envSup
  refine restrict_withDensity_eq_of_mul hK.measurableSet
    (w' := fun z => ENNReal.ofReal (Real.exp (γ * uu z))) ?_ hw hw' ?_
  · refine hρ.congr ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    simp only [hk z hz, ↓reduceIte]
  · intro z hz
    refine ⟨?_, ?_⟩
    · simp only [hk z hz, ite_true, subset_univ, ENNReal.mul_iSup]
      refine iSup_congr fun ε => iSup_congr fun hε => ?_
      rw [hshift z hz ε hε, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
    · rw [discWeight_of_mem (hKV hz), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      simp

/-- **The lower envelope of the field on the disc is the harmonic shift of the whole-plane lower envelope**,
on a compact subset of the disc and at small scales. -/
theorem envInf_restrict_eq {γ : ℝ} {f : ℂ → ℝ} (hf : IsMollifier f) {c : ℂ} {r : ℝ}
    (g : LQGMetric.DistOn (disc c r)) (Gw : (ℂ → ℝ) → ℝ) {uu : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd uu (ball c r))
    (hG : ∀ φ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ ball c r →
      Gw φ = pairFun g φ + ∫ x, uu x * φ x) {N : ℕ} (hN : 1 ≤ N) {K : Set ℂ} (hK : IsCompact K)
    (hKV : K ⊆ ball c r) :
    ∀ᶠ k in atTop, (envInf γ f (ball c r) (pairFun g) N k).restrict K =
      ((envInf γ f univ Gw N k).withDensity
        fun z => ENNReal.ofReal (Real.exp (γ * discWeight c r uu z))).restrict K := by
  filter_upwards [eventually_closedBall_subset hK hKV (tendsto_two_rpow_neg_div N hN)] with k hk
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have ha : 0 < (2 : ℝ) ^ (-((k : ℝ) + 1) / N) := Real.rpow_pos_of_pos two_pos _
  have hab : (2 : ℝ) ^ (-((k : ℝ) + 1) / N) < (2 : ℝ) ^ (-(k : ℝ) / N) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by
      rw [div_lt_div_iff_of_pos_right hNpos]
      linarith)
  have hshift : ∀ z ∈ K, ∀ ε ∈ Icc ((2 : ℝ) ^ (-((k : ℝ) + 1) / N)) ((2 : ℝ) ^ (-(k : ℝ) / N)),
      smoothExponent γ f Gw ε z = smoothExponent γ f (pairFun g) ε z + γ * uu z := fun z hz ε hε =>
    smoothExponent_shift hf g Gw hu hG (ha.trans_le hε.1)
      ((closedBall_subset_closedBall hε.2).trans (hk z hz))
  have hum : ContinuousOn uu K := hu.continuousOn.mono hKV
  have hw' : AEMeasurable (fun z => ENNReal.ofReal (Real.exp (γ * uu z))) (volume.restrict K) :=
    ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hum)).aemeasurable
      hK.measurableSet).ennreal_ofReal
  have hw : AEMeasurable (fun z => ENNReal.ofReal (Real.exp (γ * discWeight c r uu z)))
      (volume.restrict K) :=
    ((Real.measurable_exp.comp (measurable_const.mul
      (measurable_discWeight hu.continuousOn))).ennreal_ofReal).aemeasurable
  have hρ := aemeasurable_iInf_smoothDensity hf γ g hK ha hab hk
  unfold envInf
  refine restrict_withDensity_eq_of_mul hK.measurableSet
    (w' := fun z => ENNReal.ofReal (Real.exp (γ * uu z))) ?_ hw hw' ?_
  · refine hρ.congr ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    simp only [hk z hz, ↓reduceIte]
  · intro z hz
    refine ⟨?_, ?_⟩
    · have hC0 : ENNReal.ofReal (Real.exp (γ * uu z)) ≠ 0 := by simp [Real.exp_pos]
      simp only [hk z hz, ite_true, subset_univ, ENNReal.mul_iInf_of_ne hC0 ENNReal.ofReal_ne_top]
      refine iInf_congr fun ε => iInf_congr fun hε => ?_
      rw [hshift z hz ε hε, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
    · rw [discWeight_of_mem (hKV hz), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      simp

/-- **The circle approximations of the field on the disc are the harmonic shift of those of the whole-plane
field**, on a compact subset of the disc and at small scales. -/
theorem lqgApprox_restrict_eq {γ : ℝ} {c : ℂ} {r : ℝ} {g : LQGMetric.DistOn (disc c r)}
    {hcirc : ℝ → ℂ → ℝ} (hcp : IsCircleProcess c r g hcirc) (Hw : ℝ → ℂ → ℝ) {uu : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd uu (ball c r))
    (hH : ∀ s z, 0 < s → closedBall z s ⊆ ball c r → Hw s z = hcirc s z + uu z) {K : Set ℂ}
    (hK : IsCompact K) (hKV : K ⊆ ball c r) :
    ∀ᶠ k in atTop, (HarmonicBalls.lqgApprox γ hcirc (HarmonicBalls.dyadicScale k)).restrict K =
      ((HarmonicBalls.lqgApprox γ Hw (HarmonicBalls.dyadicScale k)).withDensity
        fun z => ENNReal.ofReal (Real.exp (γ * discWeight c r uu z))).restrict K := by
  have hts : Tendsto (fun k : ℕ => HarmonicBalls.dyadicScale k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [eventually_closedBall_subset hK hKV hts] with k hk
  have hε : 0 < HarmonicBalls.dyadicScale k := by unfold HarmonicBalls.dyadicScale; positivity
  have hum : ContinuousOn uu K := hu.continuousOn.mono hKV
  have hw' : AEMeasurable (fun z => ENNReal.ofReal (Real.exp (γ * uu z))) (volume.restrict K) :=
    ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hum)).aemeasurable
      hK.measurableSet).ennreal_ofReal
  have hw : AEMeasurable (fun z => ENNReal.ofReal (Real.exp (γ * discWeight c r uu z)))
      (volume.restrict K) :=
    ((Real.measurable_exp.comp (measurable_const.mul
      (measurable_discWeight hu.continuousOn))).ennreal_ofReal).aemeasurable
  have hcz : ContinuousOn (fun z => hcirc (HarmonicBalls.dyadicScale k) z) K := by
    have h2 : ContinuousOn (fun z : ℂ => (HarmonicBalls.dyadicScale k, z)) K :=
      continuousOn_const.prodMk continuousOn_id
    exact hcp.1.comp h2 fun z hz => ⟨hε, hk z hz⟩
  have hρ : AEMeasurable (fun z => ENNReal.ofReal
      (HarmonicBalls.dyadicScale k ^ (γ ^ 2 / 2) * Real.exp (γ * hcirc (HarmonicBalls.dyadicScale k) z)))
      (volume.restrict K) := by
    refine ((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul hcz))).aemeasurable hK.measurableSet).ennreal_ofReal
  unfold HarmonicBalls.lqgApprox
  refine restrict_withDensity_eq_of_mul hK.measurableSet
    (w' := fun z => ENNReal.ofReal (Real.exp (γ * uu z))) hρ hw hw' ?_
  intro z hz
  refine ⟨?_, ?_⟩
  · rw [hH _ z hε (hk z hz), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [mul_add, Real.exp_add]
    ring
  · rw [discWeight_of_mem (hKV hz), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    simp

/-- **From the window limits of a field on the plane to the envelope limits of a field on a disc.** If the pairings
`Gw` and circle averages `Hw` of a field are those of `g` plus the harmonic function `uu` on the disc, and the
envelopes of `Gw` multiplied by `Kc N b` converge, against nonnegative continuous functions with compact support,
to a locally finite measure `μ` (the vague limit of the circle approximations of `Hw`), then the envelopes of `g`
and the circle approximations of the circle process `hcirc` of `g` converge vaguely in the disc to the measures
`(Kc N b)⁻¹ μ'`, `μ' = e^{-γ uu} μ`. -/
theorem envelope_vague_limits_on_disc {γ : ℝ} {f : ℂ → ℝ} (hf : IsMollifier f) {c : ℂ} {r : ℝ}
    (g : LQGMetric.DistOn (disc c r)) {hcirc : ℝ → ℂ → ℝ} (hcp : IsCircleProcess c r g hcirc)
    (Gw : (ℂ → ℝ) → ℝ) (Hw : ℝ → ℂ → ℝ) {uu : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd uu (ball c r))
    (hG : ∀ φ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ ball c r →
      Gw φ = pairFun g φ + ∫ x, uu x * φ x)
    (hH : ∀ s z, 0 < s → closedBall z s ⊆ ball c r → Hw s z = hcirc s z + uu z)
    (Kc : ℕ → Bool → ℝ) (hKc : ∀ N b, 0 < Kc N b) {μ : Measure ℂ} (hμ : HarmonicBalls.IsLQGLimit γ Hw μ)
    (hlim : ∀ N : ℕ, 1 ≤ N → ∀ b : Bool, ∀ g : ℂ → ℝ, Continuous g → HasCompactSupport g →
      (∀ z, 0 ≤ g z) → Tendsto (fun k : ℕ => ENNReal.ofReal (Kc N b) *
        ∫⁻ z, ENNReal.ofReal (g z) ∂(cond b (envSup γ f univ Gw N k) (envInf γ f univ Gw N k)))
          atTop (𝓝 (∫⁻ z, ENNReal.ofReal (g z) ∂μ))) :
    ∃ μ' : Measure ℂ, QuantumZipper.IsVagueLimitOn (ball c r)
        (fun k => HarmonicBalls.lqgApprox γ hcirc (HarmonicBalls.dyadicScale k)) μ' ∧
      ∀ N : ℕ, 1 ≤ N →
        QuantumZipper.IsVagueLimitOn (ball c r) (fun k => envSup γ f (ball c r) (pairFun g) N k)
          (ENNReal.ofReal (Kc N true)⁻¹ • μ') ∧
        QuantumZipper.IsVagueLimitOn (ball c r) (fun k => envInf γ f (ball c r) (pairFun g) N k)
          (ENNReal.ofReal (Kc N false)⁻¹ • μ') := by
  have := hμ.isLocallyFiniteMeasure
  have hV : IsOpen (ball c r) := isOpen_ball
  have hβc := continuousOn_discWeight (c := c) (r := r) hu.continuousOn
  have hβm := measurable_discWeight (c := c) (r := r) hu.continuousOn
  have hunif : ∀ K : Set ℂ, IsCompact K → K ⊆ ball c r →
      TendstoUniformlyOn (fun _ : ℕ => discWeight c r uu) (discWeight c r uu) atTop K :=
    fun K _ _ => Metric.tendstoUniformlyOn_iff.2 fun ε hε =>
      Filter.Eventually.of_forall fun k z _ => by simpa using hε
  have hL : QuantumZipper.IsVagueLimitOn (ball c r)
      (fun k => HarmonicBalls.lqgApprox γ Hw (HarmonicBalls.dyadicScale k)) (μ.restrict (ball c r)) :=
    isVagueLimitOn_restrict_of_subset hV (subset_univ _)
      ⟨by simp, fun K hK _ => hK.measure_lt_top, fun f hf hfc _ => hμ.tendsto_integral f hf hfc⟩
  have hL2 := isVagueLimitOn_withDensity_exp hV hL γ hβc (βs := fun _ => discWeight c r uu)
    (fun _ => hβm) hunif
  refine ⟨(μ.restrict (ball c r)).withDensity fun z => ENNReal.ofReal (Real.exp (γ * discWeight c r uu z)),
    isVagueLimitOn_of_eventually_restrict_eq hL2 fun K hK hKV => lqgApprox_restrict_eq hcp Hw hu hH hK hKV,
    fun N hN => ⟨?_, ?_⟩⟩
  · have hE : QuantumZipper.IsVagueLimitOn (ball c r) (fun k => envSup γ f univ Gw N k)
        (ENNReal.ofReal (Kc N true)⁻¹ • μ.restrict (ball c r)) :=
      isVagueLimitOn_of_lintegral_tendsto hV (hKc N true) fun gg hgc hgk _ hg0 => hlim N hN true gg hgc hgk hg0
    have hE2 := isVagueLimitOn_withDensity_exp hV hE γ hβc (βs := fun _ => discWeight c r uu)
      (fun _ => hβm) hunif
    have := isVagueLimitOn_of_eventually_restrict_eq hE2 fun K hK hKV =>
      envSup_restrict_eq hf g Gw hu hG hN hK hKV
    rwa [withDensity_smul_measure] at this
  · have hE : QuantumZipper.IsVagueLimitOn (ball c r) (fun k => envInf γ f univ Gw N k)
        (ENNReal.ofReal (Kc N false)⁻¹ • μ.restrict (ball c r)) :=
      isVagueLimitOn_of_lintegral_tendsto hV (hKc N false) fun gg hgc hgk _ hg0 => hlim N hN false gg hgc hgk hg0
    have hE2 := isVagueLimitOn_withDensity_exp hV hE γ hβc (βs := fun _ => discWeight c r uu)
      (fun _ => hβm) hunif
    have := isVagueLimitOn_of_eventually_restrict_eq hE2 fun K hK hKV =>
      envInf_restrict_eq hf g Gw hu hG hN hK hKV
    rwa [withDensity_smul_measure] at this

end MatedCRT.SheffieldWang
