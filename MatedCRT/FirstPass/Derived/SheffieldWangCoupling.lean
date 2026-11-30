import MatedCRT.FirstPass.Derived.SheffieldWangGlueField
import MatedCRT.FirstPass.Derived.SheffieldWangRadialPairing
import MatedCRT.FirstPass.Derived.SheffieldWangCircleProcess
import MatedCRT.FirstPass.Derived.SheffieldWangRadialMean
import MatedCRT.FirstPass.Derived.LQGMeasureChartMarkov
import MatedCRT.FirstPass.Derived.NormalizedGFFCoordinateBridge

/-!
# The zero-boundary field on a disc inside a whole-plane field

For a zero-boundary Gaussian free field `h` on a disc `D = B(c, r)` with a continuous circle-average process
`hcirc`, there is a whole-plane Gaussian free field, on a product space `Ω × Ω'`, which is `h + u` on `D` with `u`
harmonic on `D`, whose circle averages are `hcirc + u` on the closed discs in `D`, and whose pairings with the
mollifiers are the radial integrals of its circle averages (`RadialPairing`). This is the Markov property of the
whole-plane field (Sheffield (2007), Section 2.6; Gwynne–Miller–Sheffield, arXiv:1807.07511, Lemma 2.2): the
whole-plane field is the sum of a zero-boundary field on `D` and an independent harmonic function, and the law of
the zero-boundary field is unique; the zero-boundary part is replaced by `h` through a conditional sample driven by
an independent uniform variable.

The whole-plane field is first recentred at the circle of radius `2r` about `c`, which is disjoint from the disc
(`LQGMetric.DFGPS.isNormalizedAt_recenter` and the disjointness `hV` in `exists_markovPair`). Gwynne–Miller–Sheffield,
Lemma 2.2 (pp. 15-16), is stated with the field pinned on the unit circle, which may meet the disc; the Lean uses this
exterior normalization before the gluing (the circle `∂B(c, 2r)` is also the normalization circle of
`LQGMeasureChartMarkov.lean`).

* `MatedCRT.SheffieldWang.exists_markovPair`: the Markov decomposition with measurable parts.
* `MatedCRT.SheffieldWang.exists_wholePlane_extension`: the extension.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric

namespace MatedCRT.SheffieldWang

open LQGMetric LQGMeasureChart MatedCRT.ConeAreaCovariance

/-- **The Markov decomposition of a whole-plane field with measurable parts.** There is a whole-plane field
`hz0 + hh0` with `hh0` independent of `hz0`, `hh0` harmonic on the disc, and the zero-boundary part `hz0`
restricted to the disc has the law of `h`. -/
theorem exists_markovPair {c : ℂ} {r : ℝ} (hr : 0 < r) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DistOn (disc c r)} (hh : LQGMetric.IsZeroBoundaryGFF (disc c r) h P) :
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (_ : IsProbabilityMeasure P₀)
      (hh0 hz0 : Ω₀ → DistC), Measurable hh0 ∧ Measurable hz0 ∧
      LQGMetric.IsWholePlaneGFF (fun ω => hz0 ω + hh0 ω) P₀ ∧ IndepFun hh0 hz0 P₀ ∧
      (∀ᵐ ω ∂P₀, ∃ g : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd g (ball c r) ∧
        ∀ φ : TestOn (disc c r), restrictTo (disc c r) (hh0 ω) φ = ∫ x, g x * φ x) ∧
      P.map h = P₀.map (fun ω => restrictTo (disc c r) (hz0 ω)) := by
  obtain ⟨Ω₀, m0, P₀, hP₀, X₀, hX₀⟩ := LQGMetric.GFFExist.exists_normalizedWPGFF
  have h2r : (0 : ℝ) < 2 * r := by positivity
  obtain ⟨hX', hn⟩ := LQGMetric.DFGPS.isNormalizedAt_recenter hX₀.1 h2r c
  have hV : Disjoint ((disc c r : TopologicalSpace.Opens ℂ) : Set ℂ) (sphere c (2 * r)) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    have h1 : dist x c < r := hx
    have h2 : dist x c = 2 * r := hx'
    linarith
  obtain ⟨hh', hz', hsum, hharm, ⟨G, hGm, hGae⟩, hind, hzb, -, -⟩ := LQGMetric.DFGPS.markov_normAt
    LQGMetric.MarkovFinal.lmLem2_1 P₀ _ hX' h2r c hn (disc c r) hV
  set X' : Ω₀ → DistC := fun ω => addConst (X₀ ω) (-circleAvg (X₀ ω) (2 * r) c) with hX'def
  have hGmeas : Measurable G :=
    Measurable.mono hGm (LQGMetric.MarkovZBIndep.fieldSigmaClosed_le hX' _) le_rfl
  have hzae : (fun ω => hz' ω) =ᵐ[P₀] fun ω => X' ω - G ω := by
    filter_upwards [hGae] with ω hω
    have h3 : X' ω = hh' ω + hz' ω := hsum ω
    rw [hω] at h3
    rw [h3]
    abel
  have hz0m : Measurable fun ω => X' ω - G ω := by
    refine GFFInv.measurable_distC_iff.2 fun φ => ?_
    have h1 : Measurable fun ω => X' ω φ := (GFFInv.measurable_pair φ).comp hX'.measurable
    have h2 : Measurable fun ω => G ω φ := (GFFInv.measurable_pair φ).comp hGmeas
    have h3 : Measurable fun ω => X' ω φ - G ω φ := h1.sub h2
    simpa using h3
  refine ⟨Ω₀, m0, P₀, hP₀, G, fun ω => X' ω - G ω, hGmeas, hz0m, ?_, hind.congr hGae hzae, ?_, ?_⟩
  · have : (fun ω => (X' ω - G ω) + G ω) = X' := funext fun ω => sub_add_cancel _ _
    rw [this]
    exact hX'
  · filter_upwards [hharm, hGae] with ω h1 h2
    rwa [← h2]
  · rw [hh.map_eq hzb]
    refine Measure.map_congr ?_
    filter_upwards [hzae] with ω hω
    rw [hω]

/-- Addition of distributions is measurable. -/
theorem measurable_add_distC : Measurable fun p : DistC × DistC => p.1 + p.2 :=
  GFFInv.measurable_distC_iff.2 fun φ => by
    have h1 : Measurable fun p : DistC × DistC => p.1 φ :=
      (GFFInv.measurable_pair φ).comp measurable_fst
    have h2 : Measurable fun p : DistC × DistC => p.2 φ :=
      (GFFInv.measurable_pair φ).comp measurable_snd
    have h3 : Measurable fun p : DistC × DistC => p.1 φ + p.2 φ := h1.add h2
    simpa using h3

/-- **Restriction to the disc of a whole-plane field shifted by a constant**: if `W = Z + H` and the restriction of
`H` to the disc is the harmonic function `g`, then the restriction of `W - k` is the restriction of `Z` plus
`g - k`. -/
theorem restrictTo_addConst_eq {c : ℂ} {r : ℝ} {Wf Zf Hf : DistC} (hsum : Wf = Zf + Hf) {g : ℂ → ℝ}
    (hg : ContinuousOn g (ball c r))
    (hH : ∀ φ : TestOn (disc c r), restrictTo (disc c r) Hf φ = ∫ x, g x * φ x) (k : ℝ)
    (φ : TestOn (disc c r)) :
    restrictTo (disc c r) (addConst Wf (-k)) φ =
      restrictTo (disc c r) Zf φ + ∫ x, (g x - k) * φ x := by
  let ψ : TestC := ⟨φ, φ.contDiff, φ.hasCompactSupport, subset_univ _⟩
  have hψ : ∀ x, ψ x = φ x := fun _ => rfl
  rw [restrictTo_apply_eq_of_coe _ φ ψ hψ, restrictTo_apply_eq_of_coe _ φ ψ hψ]
  have hgφ := hH φ
  rw [restrictTo_apply_eq_of_coe _ φ ψ hψ] at hgφ
  have hs := congrArg (fun T : DistC => T ψ) hsum
  simp only [add_apply] at hs
  simp only [addConst, addFun, add_apply, ofCont_apply, ContinuousMap.const_apply, hψ]
  have hi1 : Integrable fun x => g x * φ x := integrable_mul_testOn_of_continuousOn hg φ
  have hi2 : Integrable fun x => φ x :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have e1 : ∫ x, (g x - k) * φ x = (∫ x, g x * φ x) - k * ∫ x, φ x := by
    rw [← integral_const_mul, ← integral_sub hi1 (hi2.const_mul k)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    ring
  have e2 : ∫ x, φ x * -k = -(k * ∫ x, φ x) := by
    rw [integral_mul_const]
    ring
  rw [e1, e2]
  linarith

/-- **The zero-boundary field on a disc inside a whole-plane field.** -/
theorem exists_wholePlane_extension {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℂ} {r : ℝ} (hr : 0 < r) {h : Ω → DistOn (disc c r)}
    (hh : LQGMetric.IsZeroBoundaryGFF (disc c r) h P) {hcirc : Ω → ℝ → ℂ → ℝ}
    (hcv : ∀ᵐ ω ∂P, IsCircleProcess c r (h ω) (hcirc ω)) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (hC : Ω × Ω' → (ℂ → ℝ) → ℝ) (Hc : Ω × Ω' → ℝ → ℂ → ℝ) (u : Ω × Ω' → ℂ → ℝ),
      LatticeProb.Gauss.IsWholePlaneGFF (P.prod P') hC Hc ∧
      (∀ f : ℂ → ℝ, IsMollifier f → RadialPairing f hC Hc (P.prod P')) ∧
      ∀ᵐ q ∂(P.prod P'),
        InnerProductSpace.HarmonicOnNhd (u q) (ball c r) ∧
        (∀ φ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ ball c r →
          hC q φ = pairFun (h q.1) φ + ∫ x, u q x * φ x) ∧
        ∀ (s : ℝ) (z : ℂ), 0 < s → closedBall z s ⊆ ball c r → Hc q s z = hcirc q.1 s z + u q z := by
  classical
  obtain ⟨Ω₀, m0, P₀, hP₀, hh0, hz0, hh0m, hz0m, hWP₀, hind, hharm, hlaw⟩ := exists_markovPair hr hh
  obtain ⟨Z, hZm, hZD, hZlaw⟩ := exists_glued_field hh.measurable hh0m hz0m hind hlaw
  set P' : Measure (unitInterval × Ω₀) := (volume : Measure unitInterval).prod P₀ with hP'
  have hP'prob : IsProbabilityMeasure P' := inferInstance
  set Q : Measure (Ω × (unitInterval × Ω₀)) := P.prod P' with hQ
  have hQprob : IsProbabilityMeasure Q := inferInstance
  -- the glued whole-plane field
  set W : Ω × (unitInterval × Ω₀) → DistC := fun q => Z q + hh0 q.2.2 with hW
  have hpm : Measurable fun q : Ω × (unitInterval × Ω₀) => (Z q, hh0 q.2.2) :=
    hZm.prodMk (hh0m.comp (measurable_snd.comp measurable_snd))
  have hWm : Measurable W := measurable_add_distC.comp hpm
  have hWlaw : Q.map W = P₀.map (fun ω => hz0 ω + hh0 ω) := by
    have e : W = (fun p : DistC × DistC => p.1 + p.2) ∘ fun q => (Z q, hh0 q.2.2) := rfl
    rw [e, ← Measure.map_map measurable_add_distC hpm, hZlaw,
      Measure.map_map measurable_add_distC (hz0m.prodMk hh0m)]
    rfl
  have hWP : LQGMetric.IsWholePlaneGFF W Q := isWholePlaneGFF_of_map_eq hWP₀ hWm hWlaw
  -- the field normalised on the unit circle
  obtain ⟨hXn, hn⟩ := LQGMetric.DFGPS.isNormalizedAt_recenter hWP one_pos 0
  set X : Ω × (unitInterval × Ω₀) → DistC := fun q => addConst (W q) (-circleAvg (W q) 1 0) with hXdef
  obtain ⟨hC, Hc, hIWP, hpair, hcirc', -⟩ := exists_normalizedGFF_coordinates (X := X) ⟨hXn, hn⟩
  -- the harmonic part as a function
  obtain ⟨G, hGdef⟩ : ∃ G : Ω₀ → ℂ → ℝ, ∀ ω, G ω =
      if hex : ∃ g : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd g (ball c r) ∧
        ∀ φ : TestOn (disc c r), restrictTo (disc c r) (hh0 ω) φ = ∫ x, g x * φ x
      then hex.choose else 0 := ⟨_, fun _ => rfl⟩
  have hG : ∀ᵐ ω ∂P₀, InnerProductSpace.HarmonicOnNhd (G ω) (ball c r) ∧
      ∀ φ : TestOn (disc c r), restrictTo (disc c r) (hh0 ω) φ = ∫ x, G ω x * φ x := by
    filter_upwards [hharm] with ω hω
    rw [hGdef ω, dite_eq_left hω]
    exact hω.choose_spec
  have hsnd : MeasureTheory.Measure.QuasiMeasurePreserving
      (fun q : Ω × (unitInterval × Ω₀) => q.2.2) Q P₀ :=
    (measurePreserving_snd.comp measurePreserving_snd).quasiMeasurePreserving
  have hfst : MeasureTheory.Measure.QuasiMeasurePreserving
      (fun q : Ω × (unitInterval × Ω₀) => q.1) Q P := measurePreserving_fst.quasiMeasurePreserving
  have hGQ := hsnd.ae hG
  have hcvQ := hfst.ae hcv
  refine ⟨unitInterval × Ω₀, inferInstance, P', hP'prob, hC, Hc,
    fun q x => G q.2.2 x - circleAvg (W q) 1 0, hIWP, ?_, ?_⟩
  · intro f hf
    exact radialPairing_of_wholePlaneGFF hXn hpair hcirc' hIWP.ae_continuousOn_circle hf
  · have hsr := ae_scaleRegular_wp hXn
    have hlog := ae_abs_circleAvg_le_log hXn
    have hHc : ∀ᵐ q ∂Q, EqOn (fun p : ℝ × ℂ => Hc q p.1 p.2)
        (fun p : ℝ × ℂ => circleAvg (X q) p.1 p.2) (Ioi 0 ×ˢ univ) := by
      refine ae_eqOn_of_continuousOn (isOpen_Ioi.prod isOpen_univ) hIWP.ae_continuousOn_circle ?_
        fun p hp => hcirc' p.1 hp.1 p.2
      filter_upwards [hsr] with q hq
      exact continuousOn_circleAvg_of_scaleRegular hq
    filter_upwards [hGQ, hcvQ, hZD, hsr, hlog, hHc] with q hGq hcq hZq hsrq hlogq hHq
    obtain ⟨hgh, hgd⟩ := hGq
    set k : ℝ := circleAvg (W q) 1 0 with hk
    have hharmu : InnerProductSpace.HarmonicOnNhd (fun x => G q.2.2 x - k) (ball c r) :=
      hgh.sub (InnerProductSpace.harmonicOnNhd_const k)
    have hu : ContinuousOn (fun x => G q.2.2 x - k) (ball c r) := hharmu.continuousOn
    have hd : ∀ φ : TestOn (disc c r), restrictTo (disc c r) (X q) φ =
        h q.1 φ + ∫ x, (G q.2.2 x - k) * φ x := by
      intro φ
      have := restrictTo_addConst_eq (c := c) (r := r) (Wf := W q) (Zf := Z q) (Hf := hh0 q.2.2) rfl
        hgh.continuousOn hgd k φ
      rw [hZq] at this
      exact this
    refine ⟨hharmu, ?_, ?_⟩
    · intro φ hφ hφc hφs
      let T : TestC := ⟨φ, hφ, hφc, subset_univ _⟩
      let φD : TestOn (disc c r) := ⟨φ, hφ, hφc, hφs⟩
      have e : hC q φ = X q T := hpair q T
      have e2 : restrictTo (disc c r) (X q) φD = X q T :=
        restrictTo_apply_eq_of_coe _ φD T fun _ => rfl
      have e3 : pairFun (h q.1) φ = h q.1 φD := by
        rw [pairFun, dite_eq_left ⟨hφ, hφc, hφs⟩]
      rw [e, e3, ← e2, hd φD]
      rfl
    · intro s z hs hz
      have hproc : IsCircleProcess c r (h q.1)
          (fun s z => circleAvg (X q) s z - Real.circleAverage (fun x => G q.2.2 x - k) z s) := by
        refine ⟨?_, fun z ε hε hzε v hv hvrad hvs =>
          pairFun_sub_eq_intervalIntegral hsrq hlogq hu hd hε hzε hv hvrad hvs⟩
        have h1 : ContinuousOn (fun p : ℝ × ℂ => circleAvg (X q) p.1 p.2)
            {p : ℝ × ℂ | 0 < p.1 ∧ closedBall p.2 p.1 ⊆ ball c r} :=
          (continuousOn_circleAvg_of_scaleRegular hsrq).mono fun p hp => ⟨hp.1, mem_univ _⟩
        have h2 : ContinuousOn (fun p : ℝ × ℂ => Real.circleAverage (fun x => G q.2.2 x - k) p.2 p.1)
            {p : ℝ × ℂ | 0 < p.1 ∧ closedBall p.2 p.1 ⊆ ball c r} :=
          (continuousOn_circleAverage_of_continuousOn hu).mono fun p hp => ⟨hp.1.le, hp.2⟩
        exact h1.sub h2
      have huniq := isCircleProcess_unique hcq hproc hs hz
      have hmv : Real.circleAverage (fun x => G q.2.2 x - k) z s = G q.2.2 z - k := by
        have hsub : closedBall z |s| ⊆ ball c r := by
          rw [abs_of_pos hs]
          exact hz
        exact (hharmu.mono hsub).circleAverage_eq
      have hH : Hc q s z = circleAvg (X q) s z :=
        hHq (show (s, z) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℂ) from ⟨hs, mem_univ _⟩)
      rw [hH]
      rw [hmv] at huniq
      linarith

end MatedCRT.SheffieldWang
