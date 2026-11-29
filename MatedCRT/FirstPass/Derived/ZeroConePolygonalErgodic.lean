import MatedCRT.FirstPass.Derived.ZeroConePolygonalPremises
import MatedCRT.FirstPass.Derived.IGFieldDistantCentreMixingProof
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4Proof
import MatedCRT.FirstPass.Derived.ZeroConePhaseFactorProof

/-!
# Ergodicity modulo scaling of the zero-cone polygonal configuration

For the mating-of-trees coupling `D`, a measurable version `G` of the boundary-length pair of the zero-cone curve
and a default point `H₀`, let `Φ_G p := polygonalConfig H₀ (phaseShiftedData η₀ G 1 p)`, `p = (ω, θ)`. This file
proves ergodicity modulo scaling for the law of `Φ_G` (hypothesis 2 of Gwynne–Miller–Sheffield,
arXiv:1705.11161v5, Theorem 1.7, the hypotheses of the invariance principle of arXiv:1807.07515v3, Theorem 1.16):
every Borel set of configurations invariant under `H ↦ C (H - z)` has probability `0` or `1`.

The argument follows the paragraph "Ergodicity modulo scaling" of the proof of Proposition 3.1 of
Gwynne–Miller–Sheffield (arXiv:1705.11161v5, pp. 22-24), applied here to the polygonal configuration in place of the
cell configuration (3.1) of the zero-cone curve (Section 3.1, p. 22):

* the configuration is a measurable function `Cfg` of the zero-cone field, the Lebesgue-parametrized space-filling
  curve and the phase, with the coordinate change identity (3.2) (`ZeroConePolygonalConfigCovariance`, proved in
  `ZeroConePolygonalErgodicCode` from the similarity covariance of the polygonal construction);
* averaging over the phase and Lemma A.1 for the zero-cone field and the curve make a bounded similarity-invariant
  observable of `Φ_G` independent of the field and the curve (`ae_eq_const_of_configCovariance`, following
  `zeroConeTailTriviality_of_lemmaA1Pos`);
* the arbitrarily small phase periods of the observable (`ZeroConePolygonalPhasePeriods`, for the printed step
  "`G` is a.s. equal to a function of only `θ`", p. 23) make it a function of the field and the curve, hence
  constant
  (`phaseFactor_of_periods`, following `zeroConePhaseFactorStep`);
* an almost surely constant indicator of an invariant set gives probability `0` or `1`
  (`ergodicModuloScaling_map_of_ae_const`).

Main statement: `ergodicModuloScaling_polygonalConfig`, from Lemma A.1 for the zero cone
(`ZeroConeCircleAverageLemmaA1`), the scale and translation invariance of the law of the space-filling SLE
(`SpaceFillingSLESimilarityLaw`), Lemma A.4 at uniform roots (`ZeroConeUniformRootLemmaA4`), the phase periods and
the configuration covariance.
-/

set_option autoImplicit false

noncomputable section

namespace MatedCRT.ZeroConePolygonal

open MeasureTheory ProbabilityTheory Set Filter Topology ReflectedGMS.GMS MatedCRTHarmonic
open MatedCRTHarmonic.MatedCRT MatedCRTHarmonic.GMS4b
open scoped NNReal ENNReal

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {X X₀ hIG₀ : Ω → Field} {B B' B₀ B₀' : ℝ≥0 → Ω → ℝ} {U : Ω → ℝ}
  {ηL η η₀ : Ω → C(ℝ, ℂ)} {bm : Ω → Path2}

/-- **The polygonal configuration as a function of `(h, η̂, θ)` with the coordinate change identity (3.2)**
(arXiv:1705.11161v5, proof of Proposition 3.1, p. 22, for the polygonal configuration). There is a
measurable `Cfg` such that for every measurable version `G` of the boundary-length pair, `Φ_G` is almost surely
`Cfg((h, η̂), θ)` (`η̂` represented by the Lebesgue-parametrized curve `ηL`), and, for almost every `h` (law of the
zero-cone field) and almost every `η̂` (law of `ηL`), for all `C > 0` and `z ∈ ℂ` there is a phase shift `s` such
that for almost every `θ` the configuration of `(h(C · + z) + Q log C, ψ⁻¹ ∘ η̂ re-rooted at the hitting time of z,
(θ + s) mod 1)`, `ψ(w) = C w + z`, is `C⁻¹ (H - z)` for `H` the configuration of `(h, η̂, θ)`. It is proved in
`ZeroConePolygonalErgodicCode` from the similarity covariance of the polygonal construction; it is the analogue of
`ZeroConeConfigCovariance` with the realization of the cells of the curve replaced by `Φ_G`. -/
def ZeroConePolygonalConfigCovariance (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm)
    (hγ : γ ∈ Ioo (0 : ℝ) 2) (H₀ : GMSSpace) : Prop :=
  ∃ Cfg : (Field × C(ℝ, ℂ)) × ℝ → GMSSpace, Measurable Cfg ∧
    (∀ G : Ω → Path2, IsZeroConeBoundaryPair D hγ G →
      ∀ᵐ p ∂P.prod zeroConePhase, polygonalConfig H₀ (GMS310Transfer.phaseShiftedData η₀ G 1 p) =
        Cfg ((zeroConeFieldOf γ X₀ B₀ B₀' p.1, ηL p.1), p.2)) ∧
    ∀ᵐ h ∂P.map (zeroConeFieldOf γ X₀ B₀ B₀'), ∀ᵐ e ∂P.map ηL, ∀ C : ℝ, ∀ hC : 0 < C, ∀ z : ℂ,
      ∃ s : ℝ, ∀ᵐ θ ∂zeroConePhase,
        IsSimilar C⁻¹ (Complex.orthonormalBasisOneI.repr z) (inv_pos.2 hC) (Cfg ((h, e), θ))
          (Cfg ((lqgSimilarityField γ C z h, affineReroot z C 0 e), toIcoMod (zero_lt_one' ℝ) 0 (θ + s)))

/-- **The step from `(h, η̂)` to `θ`** (arXiv:1705.11161v5, proof of Proposition 3.1, p. 23), for any random
configuration
`F` which is almost surely `Cfg((h, η̂), θ)`: if a bounded observable `Φ(F)` has, almost surely in the sample,
arbitrarily small periods in the phase and is independent of the pair (zero-cone field, `ηL`), then it is almost
surely constant. For almost every sample the circle function `θ ↦ Φ(Cfg((h, η̂), θ))` equals its phase average, so
`Φ(F)` is a function of `(h, η̂)` independent of `(h, η̂)` (the proof of `zeroConePhaseFactorStep`). -/
theorem phaseFactor_of_periods (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm)
    (hγ : γ ∈ Ioo (0 : ℝ) 2) {Cfg : (Field × C(ℝ, ℂ)) × ℝ → GMSSpace} (hCm : Measurable Cfg)
    {F : Ω × ℝ → GMSSpace}
    (hCF : ∀ᵐ p ∂P.prod zeroConePhase, F p = Cfg ((zeroConeFieldOf γ X₀ B₀ B₀' p.1, ηL p.1), p.2))
    {Φ : GMSSpace → ℝ} (hΦm : Measurable Φ)
    (hper : ∀ᵐ ω ∂P, ∃ Dp : ℕ → ℝ, (∀ j, 0 < Dp j) ∧ Tendsto Dp atTop (𝓝 0) ∧
      ∀ j, ∀ᵐ θ ∂zeroConePhase, Φ (F (ω, toIcoMod (zero_lt_one' ℝ) 0 (θ + Dp j))) = Φ (F (ω, θ)))
    (hind : IndepFun (fun p => Φ (F p)) (fun p => (zeroConeFieldOf γ X₀ B₀ B₀' p.1, ηL p.1))
      (P.prod zeroConePhase)) :
    ∃ c : ℝ, ∀ᵐ p ∂P.prod zeroConePhase, Φ (F p) = c := by
  have hP : IsProbabilityMeasure P := D.isProbabilityMeasure
  obtain ⟨H', hH'm, -, hH'eq⟩ := exists_zeroConeField_version_indepFun_igCurve D hγ
  have hηm : Measurable ηL := D.measurable_curves.1
  set Y : Ω → Field × C(ℝ, ℂ) := fun ω => (H' ω, ηL ω) with hYdef
  have hYm : Measurable Y := hH'm.prodMk hηm
  set v : (Field × C(ℝ, ℂ)) × ℝ → ℝ := fun q => Φ (Cfg q) with hvdef
  have hvm : Measurable v := hΦm.comp hCm
  set m : Field × C(ℝ, ℂ) → ℝ := fun y => ∫ θ, v (y, θ) ∂zeroConePhase with hmdef
  have hms : StronglyMeasurable fun y : Field × C(ℝ, ℂ) => ∫ θ, v (y, θ) ∂zeroConePhase :=
    hvm.stronglyMeasurable.integral_prod_right'
  have hmm : Measurable m := hms.measurable
  have hYfst : Measurable fun p : Ω × ℝ => Y p.1 := hYm.comp measurable_fst
  have hH'eq' : ∀ᵐ ω ∂P, H' ω = zeroConeFieldOf γ X₀ B₀ B₀' ω := hH'eq
  have hFv : ∀ᵐ p ∂P.prod zeroConePhase, Φ (F p) = v (Y p.1, p.2) := by
    filter_upwards [hCF, Measure.quasiMeasurePreserving_fst.ae hH'eq'] with p hp hq
    rw [hp]
    show Φ (Cfg ((zeroConeFieldOf γ X₀ B₀ B₀' p.1, ηL p.1), p.2)) = Φ (Cfg ((H' p.1, ηL p.1), p.2))
    rw [hq]
  have hS5 : ∀ᵐ ω ∂P, ∀ᵐ θ ∂zeroConePhase, v (Y ω, θ) = m (Y ω) := by
    filter_upwards [hper, Measure.ae_ae_of_ae_prod hFv] with ω hωp hωF
    obtain ⟨Dp, hDpos, hD0, hDper⟩ := hωp
    have hvper : ∀ j, ∀ᵐ θ ∂zeroConePhase,
        v (Y ω, toIcoMod (zero_lt_one' ℝ) 0 (θ + Dp j)) = v (Y ω, θ) := by
      intro j
      filter_upwards [ae_zeroConePhase_toIcoMod (Dp j) hωF, hωF, hDper j] with θ h1 h2 h3
      exact h1.symm.trans (h3.trans h2)
    obtain ⟨c, hc⟩ := ae_eq_const_of_phasePeriods (f := fun θ => v (Y ω, θ))
      (hvm.comp measurable_prodMk_left) hDpos hD0 hvper
    have hmc : m (Y ω) = c := by
      calc m (Y ω) = ∫ _θ, c ∂zeroConePhase := integral_congr_ae hc
        _ = c := by simp
    filter_upwards [hc] with θ hθ
    rw [hmc]
    exact hθ
  have hmeasS : MeasurableSet {p : Ω × ℝ | v (Y p.1, p.2) = m (Y p.1)} :=
    measurableSet_eq_fun (hvm.comp (hYfst.prodMk measurable_snd)) (hmm.comp hYfst)
  have hS6 : ∀ᵐ p ∂P.prod zeroConePhase, v (Y p.1, p.2) = m (Y p.1) :=
    (Measure.ae_prod_iff_ae_ae hmeasS).2 hS5
  have hΦm' : (fun p : Ω × ℝ => Φ (F p)) =ᵐ[P.prod zeroConePhase] fun p => m (Y p.1) := by
    filter_upwards [hFv, hS6] with p h1 h2
    exact h1.trans h2
  have hYeq : (fun p : Ω × ℝ => (zeroConeFieldOf γ X₀ B₀ B₀' p.1, ηL p.1)) =ᵐ[P.prod zeroConePhase]
      fun p => Y p.1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hH'eq'] with p hp
    show (zeroConeFieldOf γ X₀ B₀ B₀' p.1, ηL p.1) = (H' p.1, ηL p.1)
    rw [hp]
  have hind1 := hind.congr hΦm' hYeq
  have hind2 := hind1.comp measurable_id hmm
  obtain ⟨c, hc⟩ :=
    ae_eq_const_of_indepFun_self (f := fun p : Ω × ℝ => m (Y p.1)) (hmm.comp hYfst) hind2
  refine ⟨c, ?_⟩
  filter_upwards [hΦm', hc] with p h1 h2
  exact h1.trans h2

/-- **Independence of the observables from the field and the curve, from Lemma A.1** (arXiv:1705.11161v5, proof
of Proposition 3.1, pp. 22-23), for any random configuration `F` which is almost surely `Cfg((h, η̂), θ)` with the
coordinate
change identity (3.2). For a bounded measurable similarity-invariant `Φ` and each measurable `A`, the phase average
`G'(h, η̂) = P[Φ(Cfg((h, η̂), θ)) ∈ A | h, η̂]` is invariant under the joint coordinate change, hence almost surely
constant, so `Φ(F)` is independent of `(h, η̂)`; the step `hphase` from `(h, η̂)` to `θ` concludes (the proof of
`zeroConeTailTriviality_of_lemmaA1Pos`). -/
theorem ae_eq_const_of_configCovariance
    (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm) (hγ : γ ∈ Ioo (0 : ℝ) 2)
    (hA1 : ZeroConeLemmaA1Pos D hγ) (hlaw : SpaceFillingSLESimilarityLaw D hγ)
    (hcurve : ZeroConeCurveFactorStep D hγ) {Cfg : (Field × C(ℝ, ℂ)) × ℝ → GMSSpace}
    (hCfgm : Measurable Cfg)
    (hinv : ∀ᵐ h ∂P.map (zeroConeFieldOf γ X₀ B₀ B₀'), ∀ᵐ e ∂P.map ηL, ∀ C : ℝ, ∀ hC : 0 < C, ∀ z : ℂ,
      ∃ s : ℝ, ∀ᵐ θ ∂zeroConePhase,
        IsSimilar C⁻¹ (Complex.orthonormalBasisOneI.repr z) (inv_pos.2 hC) (Cfg ((h, e), θ))
          (Cfg ((lqgSimilarityField γ C z h, affineReroot z C 0 e), toIcoMod (zero_lt_one' ℝ) 0 (θ + s))))
    {F : Ω × ℝ → GMSSpace}
    (hreal : ∀ᵐ p ∂P.prod zeroConePhase, F p = Cfg ((zeroConeFieldOf γ X₀ B₀ B₀' p.1, ηL p.1), p.2))
    {Φ : GMSSpace → ℝ} (hΦm : Measurable Φ)
    (hΦinv : ∀ (s : ℝ) (u) (hs : 0 < s) (H H' : GMSSpace), IsSimilar s u hs H H' → Φ H' = Φ H)
    (hphase : IndepFun (fun p => Φ (F p)) (fun p => (zeroConeFieldOf γ X₀ B₀ B₀' p.1, ηL p.1))
      (P.prod zeroConePhase) → ∃ c : ℝ, ∀ᵐ p ∂P.prod zeroConePhase, Φ (F p) = c) :
    ∃ c : ℝ, ∀ᵐ p ∂P.prod zeroConePhase, Φ (F p) = c := by
  have hP : IsProbabilityMeasure P := D.isProbabilityMeasure
  obtain ⟨H', hH'm, -, hH'eq⟩ := exists_zeroConeField_version_indepFun_igCurve D hγ
  have hηm : Measurable ηL := D.measurable_curves.1
  have hΨm : Measurable fun q : (Field × C(ℝ, ℂ)) × ℝ => Φ (Cfg q) := hΦm.comp hCfgm
  refine hphase ?_
  have hxm : Measurable fun p : Ω × ℝ => (H' p.1, ηL p.1) :=
    (hH'm.comp measurable_fst).prodMk (hηm.comp measurable_fst)
  have hfs : IndepFun (Prod.fst : Ω × ℝ → Ω) Prod.snd (P.prod zeroConePhase) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, Measure.map_fst_prod, Measure.map_snd_prod, measure_univ,
      measure_univ, one_smul, one_smul]
    exact Measure.map_id
  have hxy : IndepFun (fun p : Ω × ℝ => (H' p.1, ηL p.1)) Prod.snd (P.prod zeroConePhase) :=
    hfs.comp (hH'm.prodMk hηm) measurable_id
  have hmapx : (P.prod zeroConePhase).map (fun p : Ω × ℝ => (H' p.1, ηL p.1)) =
      P.map (fun ω => (H' ω, ηL ω)) := by
    rw [show (fun p : Ω × ℝ => (H' p.1, ηL p.1)) = (fun ω => (H' ω, ηL ω)) ∘ Prod.fst from rfl,
      ← Measure.map_map (hH'm.prodMk hηm) measurable_fst, Measure.map_fst_prod, measure_univ,
      one_smul]
  have hmapy : (P.prod zeroConePhase).map Prod.snd = zeroConePhase := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hsec : ∀ A : Set ℝ, MeasurableSet A → ∃ c : ℝ≥0∞,
      ∀ᵐ a ∂(P.prod zeroConePhase).map (fun p : Ω × ℝ => (H' p.1, ηL p.1)),
        (P.prod zeroConePhase).map Prod.snd
          (Prod.mk a ⁻¹' ((fun q : (Field × C(ℝ, ℂ)) × ℝ => Φ (Cfg q)) ⁻¹' A)) = c := by
    intro A hA
    rw [hmapx, hmapy]
    let G' : Field × C(ℝ, ℂ) → ℝ := fun a => (zeroConePhase (Prod.mk a ⁻¹'
      ((fun q : (Field × C(ℝ, ℂ)) × ℝ => Φ (Cfg q)) ⁻¹' A))).toReal
    have hG'm : Measurable G' := (measurable_measure_prodMk_left (hΨm hA)).ennreal_toReal
    have hG'01 : ∀ a, 0 ≤ G' a ∧ G' a ≤ 1 := fun a =>
      ⟨ENNReal.toReal_nonneg, toReal_measure_le_one zeroConePhase _⟩
    have hG'inv : ∀ᵐ h ∂P.map (zeroConeFieldOf γ X₀ B₀ B₀'), ∀ᵐ e ∂P.map ηL, ∀ C : ℝ, 0 < C →
        ∀ z : ℂ, G' (lqgSimilarityField γ C z h, affineReroot z C 0 e) = G' (h, e) := by
      filter_upwards [hinv] with h hh
      filter_upwards [hh] with e he C hC z
      obtain ⟨s, hs⟩ := he C hC z
      have hfm : Measurable fun θ => Φ (Cfg ((lqgSimilarityField γ C z h, affineReroot z C 0 e), θ)) :=
        hΨm.comp measurable_prodMk_left
      have key := zeroConePhase_preimage_eq_of_ae_toIcoMod
        (g := fun θ => Φ (Cfg ((h, e), θ))) hfm s
        (by
          filter_upwards [hs] with θ hθ
          exact hΦinv _ _ _ _ _ hθ) hA
      exact congrArg ENNReal.toReal key
    obtain ⟨c, hc⟩ :=
      ae_eq_const_of_jointInvariance_of_lemmaA1Pos D hγ hA1 hlaw hcurve hG'm hG'01 hG'inv
    refine ⟨ENNReal.ofReal c, ?_⟩
    have hc' : ∀ᵐ ω ∂P, G' (H' ω, ηL ω) = c := by
      filter_upwards [hc, hH'eq] with ω h1 h2
      rw [h2]
      exact h1
    have hc'' : ∀ᵐ a ∂P.map (fun ω => (H' ω, ηL ω)), G' a = c :=
      (ae_map_iff (hH'm.prodMk hηm).aemeasurable (measurableSet_eq_fun hG'm measurable_const)).2 hc'
    filter_upwards [hc''] with a ha
    rw [← ha, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hind := indepFun_of_ae_const_section hxm measurable_snd hxy hΨm hsec
  have hlift : ∀ᵐ p ∂P.prod zeroConePhase, H' p.1 = zeroConeFieldOf γ X₀ B₀ B₀' p.1 :=
    Measure.quasiMeasurePreserving_fst.ae hH'eq
  refine hind.congr ?_ ?_
  · filter_upwards [hreal, hlift] with p h1 h2
    show Φ (Cfg ((H' p.1, ηL p.1), p.2)) = Φ (F p)
    rw [h2, h1]
  · filter_upwards [hlift] with p hp
    show (H' p.1, ηL p.1) = (zeroConeFieldOf γ X₀ B₀ B₀' p.1, ηL p.1)
    rw [hp]

/-- **Ergodicity modulo scaling from almost surely constant invariant observables**: if every bounded
measurable similarity-invariant observable of the random configuration `F` is
almost surely constant, the law of `F` gives every invariant Borel set probability `0` or `1` (the proof of
`ergodicModuloScaling_map_of_zeroConeTailTriviality`). -/
theorem ergodicModuloScaling_map_of_ae_const {μ : Measure (Ω × ℝ)} [IsProbabilityMeasure μ]
    {F : Ω × ℝ → GMSSpace} (hFm : AEMeasurable F μ)
    (hT : ∀ Φ : GMSSpace → ℝ, Measurable Φ → (∃ M : ℝ, ∀ H, |Φ H| ≤ M) →
      (∀ (s : ℝ) (u) (hs : 0 < s) (H H' : GMSSpace), IsSimilar s u hs H H' → Φ H' = Φ H) →
      ∃ c : ℝ, ∀ᵐ p ∂μ, Φ (F p) = c) :
    ErgodicModuloScaling (μ.map F) := by
  have hν : IsProbabilityMeasure (μ.map F) := (Measure.isProbabilityMeasure_map_iff hFm).2 inferInstance
  intro A hA hinv
  have hbd : ∃ M : ℝ, ∀ H, |A.indicator (fun _ => (1 : ℝ)) H| ≤ M := by
    refine ⟨1, fun H => ?_⟩
    by_cases h : H ∈ A <;> simp [h]
  have hinv' : ∀ (s : ℝ) (u : ReflectedGMS.Plane) (hs : 0 < s) (H H' : GMSSpace),
      IsSimilar s u hs H H' →
        A.indicator (fun _ => (1 : ℝ)) H' = A.indicator (fun _ => (1 : ℝ)) H := by
    intro s u hs H H' hHH'
    have hiff := hinv s u hs H H' hHH'
    by_cases h : H ∈ A
    · simp [h, hiff.1 h]
    · have h' : H' ∉ A := fun h' => h (hiff.2 h')
      simp [h, h']
  obtain ⟨c, hc⟩ := hT _ (measurable_const.indicator hA) hbd hinv'
  by_cases hc1 : c = 1
  · right
    have hae : ∀ᵐ H ∂(μ.map F), H ∈ A := by
      refine (ae_map_iff (p := fun H => H ∈ A) hFm hA).2 ?_
      filter_upwards [hc] with p hp
      show F p ∈ A
      by_contra hn
      have h0 : A.indicator (fun _ => (1 : ℝ)) (F p) = 0 := by simp [hn]
      rw [h0] at hp
      exact zero_ne_one (hp.trans hc1)
    have h0 : μ.map F Aᶜ = 0 := by
      rw [Set.compl_def]
      exact ae_iff.mp hae
    exact (prob_compl_eq_zero_iff hA).1 h0
  · left
    have hae : ∀ᵐ H ∂(μ.map F), H ∉ A := by
      refine (ae_map_iff (p := fun H => H ∉ A) hFm hA.compl).2 ?_
      filter_upwards [hc] with p hp
      show F p ∉ A
      intro hmem
      have h1 : A.indicator (fun _ => (1 : ℝ)) (F p) = 1 := by simp [hmem]
      exact hc1 (hp.symm.trans h1)
    have h0 := ae_iff.mp hae
    simp only [not_not, Set.ofPred_mem_eq] at h0
    exact h0

/-- **Ergodicity modulo scaling of the zero-cone polygonal configuration** (hypothesis 2 of
Gwynne–Miller–Sheffield, arXiv:1705.11161v5, Theorem 1.7, verified for the cell configuration (3.1) of the zero-cone
curve in the proof of Proposition 3.1 there, pp. 22-24). For every measurable version `G` of the boundary-length
pair and every default point `H₀`, if `Φ_G p = polygonalConfig H₀ (phaseShiftedData η₀ G 1 p)` is almost everywhere
measurable, its law under `P ⊗ Unif[0, 1]` is ergodic modulo scaling. Inputs: Lemma A.1 for the zero cone
(`ZeroConeCircleAverageLemmaA1`), the scale and translation invariance of the law of the space-filling SLE
(`SpaceFillingSLESimilarityLaw`), Lemma A.4 at uniform roots (`ZeroConeUniformRootLemmaA4`), the configuration
covariance (`ZeroConePolygonalConfigCovariance`) and the phase periods (`ZeroConePolygonalPhasePeriods`); the
mixing of the imaginary-geometry field under dilations and at distant centres is proved. -/
theorem ergodicModuloScaling_polygonalConfig
    (D : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm) (hγ : γ ∈ Ioo (0 : ℝ) 2)
    (H₀ : GMSSpace) (hA1 : ZeroConeCircleAverageLemmaA1 γ hγ) (hlaw : SpaceFillingSLESimilarityLaw D hγ)
    (hA4 : ZeroConeUniformRootLemmaA4 γ hγ) (hcov : ZeroConePolygonalConfigCovariance D hγ H₀)
    (hper : ZeroConePolygonalPhasePeriods D hγ H₀) {G : Ω → Path2} (hG : IsZeroConeBoundaryPair D hγ G)
    (hm : AEMeasurable (fun p => polygonalConfig H₀ (GMS310Transfer.phaseShiftedData η₀ G 1 p))
      (P.prod zeroConePhase)) :
    ErgodicModuloScaling ((P.prod zeroConePhase).map
      fun p => polygonalConfig H₀ (GMS310Transfer.phaseShiftedData η₀ G 1 p)) := by
  have hP : IsProbabilityMeasure P := D.isProbabilityMeasure
  have hA1' := zeroConeLemmaA1Pos D hγ hA1 (igFieldDilationMixing γ hγ)
  have hcurve := zeroConeCurveFactorStep D hγ
    (zeroConeJointLemmaA1 D hγ hA1 hlaw (igFieldDistantCentreMixing γ hγ) (zeroConeLemmaA4 γ hγ hA4))
  obtain ⟨Cfg, hCm, hreal, hinv⟩ := hcov
  refine ergodicModuloScaling_map_of_ae_const hm fun Φ hΦm hΦb hΦinv => ?_
  exact ae_eq_const_of_configCovariance D hγ hA1' hlaw hcurve hCm hinv (hreal G hG) hΦm hΦinv
    fun hind => phaseFactor_of_periods D hγ hCm (hreal G hG) hΦm (hper G hG Φ hΦm hΦb hΦinv) hind

end MatedCRT.ZeroConePolygonal
