import MatedCRT.FirstPass.Derived.BG20FrozenWindowLawComparisonProof
import MatedCRT.FirstPass.Derived.InteriorIntervalJointLimit
import MatedCRT.FirstPass.Derived.InteriorIntervalExitLawComparisonLimit
import MatedCRT.FirstPass.Derived.InteriorIntervalExitLawComparisonGood

/-!
# The recorded exit law at the marked point is close to the grid exit law, along a jointly convergent sequence

The proof of `FrozenPath.tendsto_prob_abs_sub_of_jointLimit` with exit-time laws in place of chart path laws. Both the
recorded exit law at the marked point and the grid exit law of the interpolated walk law at `η u` converge, along
admissible sequences of the extended continuous mapping theorem in probability, to the exit-time law of the limit
under the limiting walk law at `η u`.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Set Metric MarkovProcess
open MatedCRT.FirstPass.Derived (walkLawModulus maxCellDiam pathLevyProkhorovEDist)
open scoped NNReal ENNReal BoundedContinuousFunction

namespace MatedCRT

variable {Ω : Type} [MeasurableSpace Ω]

/-- The deterministic properties used at every mesh size: the window is good, its visits happen in `(a, b)`, the time
fibre of `u` is a singleton and the multiplicities are the frontier-side multiplicities. -/
def InteriorCompGood (S : MatedCRTEnv Ω) (η' : Ω → C(ℝ, ℂ)) (ε : ℕ → ℝ) (a u b : ℝ) (ω : Ω) : Prop :=
  interiorWindowGood a u b (η' ω) ∧ (∀ t, η' ω t ∈ windowDomain (η' ω) a u b → t ∈ Ioo a b) ∧
    (∀ t, η' ω t = η' ω u → t = u) ∧ ∀ n, S.mult (ε n) ω = cellSideMult (ε n) (η' ω)

/-- The environments at level `n` where the comparison is deterministic. -/
def InteriorGoodAt (S : MatedCRTEnv Ω) (η' : Ω → C(ℝ, ℂ)) (ε : ℕ → ℝ) (a u b r : ℝ) (n : ℕ) (ω : Ω) : Prop :=
  InteriorCompGood S η' ε a u b ω ∧ InteriorGoodMesh a u b r (ε n) (η' ω) ∧ 0 < S.mε (ε n)

theorem measurableSet_interiorWindowGood (a u b : ℝ) :
    MeasurableSet {η : C(ℝ, ℂ) | interiorWindowGood a u b η} := by
  have hmark : ∀ n : ℕ, MeasurableSet {η : C(ℝ, ℂ) | interiorWindowMark a u b η n} := by
    intro n
    have he : Measurable (fun η : C(ℝ, ℂ) => η (ratEnum n : ℝ)) := (continuous_eval_const _).measurable
    have hu : Measurable (fun η : C(ℝ, ℂ) => η u) := (continuous_eval_const u).measurable
    change MeasurableSet {η : C(ℝ, ℂ) | ((ratEnum n : ℝ) ∈ Ioo a b ∧
      η (ratEnum n : ℝ) ∈ windowDomain η a u b) ∧ η (ratEnum n : ℝ) ≠ η u}
    exact ((MeasurableSet.const _).inter (measurableSet_setOf_mem_windowDomain a u b he)).inter
      (measurableSet_eq_fun he hu).compl
  have heq : {η : C(ℝ, ℂ) | interiorWindowGood a u b η} =
      {η : C(ℝ, ℂ) | HasOpenWindowDiscMap a u b η} ∩ ⋃ n : ℕ, {η : C(ℝ, ℂ) | interiorWindowMark a u b η n} := by
    ext η
    simp [interiorWindowGood]
  rw [heq]
  exact (measurableSet_setOf_hasOpenWindowDiscMap a u b).inter (MeasurableSet.iUnion hmark)

/-- On a good environment the recorded exit law at the marked point is the grid exit law of the walk from the cell
of `u`. -/
theorem exitLawAtPoint_eq_of_interiorGoodAt {S : MatedCRTEnv Ω} {η' : Ω → C(ℝ, ℂ)} {ε : ℕ → ℝ}
    {a u b r : ℝ} (hau : a < u) (hub : u < b) (hr : 0 < r) (hr1 : r < 1) {n : ℕ} {ω : Ω}
    (hε0 : 0 < ε n) (hG : InteriorGoodAt S η' ε a u b r n ω) :
    ((interiorIntervalObs a u b (ε n) (η' ω) (S.mult (ε n) ω)).exitLawAtPoint (ε n) r (S.mε (ε n))
        (Finset.Ioc ⌊a / ε n⌋ ⌈b / ε n⌉) 0 : Measure ℝ≥0∞) =
      (walkPathLaw S (fun ω => vertexPoint (ε n) (⇑(η' ω))) (S.mε_nonneg (ε n)) (ε n) ⌈u / ε n⌉ ω :
          Measure (ContinuousPath ℂ)).map
        (interiorPathGridExit (Real.toNNReal (S.mε (ε n)))⁻¹
          (gapDomain (interiorSubdiskGap a u b r hr hr1 (η' ω)))) := by
  obtain ⟨⟨hgood, hpre, hfib, hmult⟩, ⟨R, q, hbuf, hdiam⟩, hmε⟩ := hG
  obtain ⟨K, δ, hδ, hK, hbuffer, hsmall⟩ := exists_buffer_of_interiorBuffer hgood hbuf hdiam
  have hl : ⌈u / ε n⌉ ∈ Finset.Ioc ⌊a / ε n⌋ ⌈b / ε n⌉ := by
    rw [Finset.mem_Ioc]
    refine ⟨?_, Int.ceil_mono (by gcongr)⟩
    have h1 : (⌊a / ε n⌋ : ℝ) < ⌈u / ε n⌉ :=
      (Int.floor_le _).trans_lt (((div_lt_div_iff_of_pos_right hε0).2 hau).trans_le (Int.le_ceil _))
    exact_mod_cast h1
  exact exitLawAtPoint_eq_map_walkPathLaw hr hr1 hgood hpre (hmult n) hfib hδ hK hbuffer hsmall hε0 hmε hl

/-- **The comparison along an admissible sequence.** Along environments `x l` that are good at the levels `k l`, whose
curves and chart codes converge to those of a good limit window, whose walk laws from the start cell stay
Lévy–Prokhorov close to the interpolated laws at `η u`, and whose interpolated laws converge to a family defining a
time-changed Brownian motion, the recorded exit law at the marked point and the grid exit law of the interpolated walk
law at `η u` have the same limiting integrals. -/
theorem tendsto_abs_sub_interiorExitLaw_of_admissible
    {S : MatedCRTEnv Ω} {η' : Ω → C(ℝ, ℂ)} {ε : ℕ → ℝ} (hε0 : ∀ n, 0 < ε n)
    (a u b r : ℝ) (hau : a < u) (hub : u < b) (hr : 0 < r) (hr1 : r < 1) (g : ℝ≥0∞ →ᵇ ℝ)
    {k : ℕ → ℕ} {x : ℕ → Ω} (hGood : ∀ l, InteriorGoodAt S η' ε a u b r (k l) (x l))
    (hmε : Tendsto (fun l => S.mε (ε (k l))) atTop atTop)
    {ηlim : C(ℝ, ℂ)} (hgoodlim : interiorWindowGood a u b ηlim)
    (hη : Tendsto (fun l => η' (x l)) atTop (𝓝 ηlim))
    (hΦ : Tendsto (fun l => openWindowDiscCode a u b (η' (x l))) atTop (𝓝 (openWindowDiscCode a u b ηlim)))
    {K : PathLawFamily} (hKs : Tendsto (fun l => interpWalkLaw S η' (ε (k l)) (x l)) atTop (𝓝 K))
    (hLP : Tendsto (fun l => (pathLevyProkhorovEDist
      (walkPathLaw S (fun ω => vertexPoint (ε (k l)) (⇑(η' ω))) (S.mε_nonneg (ε (k l))) (ε (k l))
        ⌈u / ε (k l)⌉ (x l)) (interpWalkLaw S η' (ε (k l)) (x l) (η' (x l) u))).toReal) atTop (𝓝 0))
    (hK : DefinesTimeChangedBM K) :
    Tendsto (fun l => |∫ t, g t ∂((interiorIntervalObs a u b (ε (k l)) (η' (x l)) (S.mult (ε (k l)) (x l))).exitLawAtPoint
          (ε (k l)) r (S.mε (ε (k l))) (Finset.Ioc ⌊a / ε (k l)⌋ ⌈b / ε (k l)⌉) 0 : Measure ℝ≥0∞) -
        ∫ t, g t ∂((interpWalkLaw S η' (ε (k l)) (x l) (η' (x l) u) : Measure (ContinuousPath ℂ)).map
          (interiorPathGridExit (Real.toNNReal (S.mε (ε (k l))))⁻¹
            (gapDomain (interiorSubdiskGap a u b r hr hr1 (η' (x l)))))  : Measure ℝ≥0∞)|) atTop (𝓝 0) := by
  set Φlim := openWindowDiscCode a u b ηlim with hΦlim
  have hgoods : ∀ l, interiorWindowGood a u b (η' (x l)) := fun l => (hGood l).1.1
  have hm0 : ∀ l, 0 < S.mε (ε (k l)) := fun l => (hGood l).2.2
  -- the walk laws from the start cell converge to the limiting law at `η(u)`
  have hzs : Tendsto (fun l => η' (x l) u) atTop (𝓝 (ηlim u)) := ((continuous_eval_const u).tendsto _).comp hη
  have hKz : Tendsto (fun l => interpWalkLaw S η' (ε (k l)) (x l) (η' (x l) u)) atTop (𝓝 (K (ηlim u))) :=
    (continuous_eval.tendsto (K, ηlim u)).comp (hKs.prodMk_nhds hzs)
  have hW : Tendsto (fun l => walkPathLaw S (fun ω => vertexPoint (ε (k l)) (⇑(η' ω)))
      (S.mε_nonneg (ε (k l))) (ε (k l)) ⌈u / ε (k l)⌉ (x l)) atTop (𝓝 (K (ηlim u))) :=
    FrozenPath.tendsto_of_tendsto_pathLevyProkhorovEDist hKz hLP
  -- almost every limiting path crosses the subdisc
  have hdisc : IsOpenDiscMap (windowDomain ηlim a u b) (Φlim ∘ discToPlane) :=
    (isNormalizedOpenDiscMap_openWindowDiscMap hgoodlim.1).isOpenDiscMap
  have hz : ηlim u ∈ (Φlim ∘ discToPlane) '' ball 0 r :=
    ⟨0, mem_ball_zero_iff.2 (by simpa using hr),
      (isNormalizedOpenDiscMap_openWindowDiscMap hgoodlim.1).apply_zero⟩
  have hcross := ae_interiorSubdisk_crossing_of_definesTimeChangedBM hK hdisc hr hr1 hz
  -- both integrals converge to the same limit
  have hB := tendsto_integral_interiorExit_of_admissible hr hr1 hgoodlim hgoods hΦ hmε hm0 hKz hcross g
  have hA := tendsto_integral_interiorExit_of_admissible hr hr1 hgoodlim hgoods hΦ hmε hm0 hW hcross g
  have hdiff := (hA.sub hB).abs
  rw [sub_self, abs_zero] at hdiff
  refine hdiff.congr fun l => ?_
  rw [exitLawAtPoint_eq_of_interiorGoodAt hau hub hr hr1 (hε0 (k l)) (hGood l)]

/-- **The comparison along a jointly convergent sequence.** Let the laws of (curve, interpolated walk law at level
`ε n`) converge weakly to `ν₀`, under which almost every law family defines a time change of Brownian motion. Then the
integral of `g` against the recorded exit law at the marked point is close in probability to its integral against the
grid exit law of the interpolated walk law at `η u`. -/
theorem tendsto_prob_abs_sub_interiorExitLaw_of_jointLimit {𝒮 : SpaceFillingSLEModel} {γ : ℝ}
    (hγ : 0 < γ) (hγ2 : γ < 2) {S : MatedCRTEnv Ω} (hS : S.IsValid 𝒮 γ)
    (hcell : MatingOfTreesCellSideIdentity 𝒮) {η' : Ω → C(ℝ, ℂ)} (hη' : Measurable η')
    (hae : ∀ᵐ ω ∂S.P, ⇑(η' ω) = S.η ω) {ε : ℕ → ℝ} (hε0 : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    (hmε : Tendsto (fun n => S.mε (ε n)) atTop atTop)
    (hEqLaw : ∀ R a : ℝ, 0 < a → ∃ δ > 0, ∀ᶠ n in atTop,
      S.P {ω | ENNReal.ofReal a < walkLawModulus S η' (ε n) R δ ω} ≤ ENNReal.ofReal a)
    (hdiam : ∀ R a : ℝ, 0 < a →
      Tendsto (fun n => S.P {ω | ENNReal.ofReal a < maxCellDiam (ε n) (⇑(η' ω)) R}) atTop (𝓝 0))
    {ν₀ : Measure (C(ℝ, ℂ) × PathLawFamily)} [IsProbabilityMeasure ν₀]
    (hconv : ∀ f : (C(ℝ, ℂ) × PathLawFamily) →ᵇ ℝ,
      Tendsto (fun n => ∫ ω, f (η' ω, interpWalkLaw S η' (ε n) ω) ∂S.P) atTop (𝓝 (∫ x, f x ∂ν₀)))
    (hdef : ∀ᵐ x ∂ν₀, DefinesTimeChangedBM x.2)
    (a u b r : ℝ) (hau : a < u) (hub : u < b) (hr : 0 < r) (hr1 : r < 1)
    (hgood : ∀ᵐ ω ∂S.P, interiorWindowGood a u b (η' ω))
    (g : ℝ≥0∞ →ᵇ ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => S.P {ω | δ ≤
      |∫ t, g t ∂((interiorIntervalObs a u b (ε n) (η' ω) (S.mult (ε n) ω)).exitLawAtPoint (ε n) r
            (S.mε (ε n)) (Finset.Ioc ⌊a / ε n⌋ ⌈b / ε n⌉) 0 : Measure ℝ≥0∞) -
        ∫ t, g t ∂((interpWalkLaw S η' (ε n) ω (η' ω u) : Measure (ContinuousPath ℂ)).map
          (interiorPathGridExit (Real.toNNReal (S.mε (ε n)))⁻¹
            (gapDomain (interiorSubdiskGap a u b r hr hr1 (η' ω))))  : Measure ℝ≥0∞)|})
      atTop (𝓝 0) := by
  classical
  have hPP := hS.isProbabilityMeasure
  have : PolishSpace C(ℝ, ℂ) := LatticeProb.polishSpace_continuousMap ℝ ℂ
  have : PolishSpace C(ℂ, ℂ) := LatticeProb.polishSpace_continuousMap ℂ ℂ
  have : PolishSpace PathLawFamily :=
    LatticeProb.polishSpace_continuousMap ℂ (ProbabilityMeasure (ContinuousPath ℂ))
  -- the curve, the interpolated walk law and the adjoined chart code
  let Fa : C(ℝ, ℂ) → C(ℂ, ℂ) := openWindowDiscCode a u b
  have hFa : Measurable Fa := measurable_openWindowDiscCode a u b
  let Z : ℕ → Ω → C(ℝ, ℂ) × PathLawFamily := fun n ω => (η' ω, interpWalkLaw S η' (ε n) ω)
  have hZ : ∀ n, AEMeasurable (Z n) S.P := fun n =>
    hη'.aemeasurable.prodMk (aemeasurable_interpWalkLaw hS hη' hae (hε0 n))
  let gr : C(ℝ, ℂ) × PathLawFamily → (C(ℝ, ℂ) × PathLawFamily) × C(ℂ, ℂ) := fun x => (x, Fa x.1)
  have hgr : Measurable gr := measurable_id.prodMk (hFa.comp measurable_fst)
  let I : ℕ → Ω → (C(ℝ, ℂ) × PathLawFamily) × C(ℂ, ℂ) := fun n ω => gr (Z n ω)
  have hI : ∀ n, AEMeasurable (I n) S.P := fun n => hgr.comp_aemeasurable (hZ n)
  let μs : ℕ → ProbabilityMeasure ((C(ℝ, ℂ) × PathLawFamily) × C(ℂ, ℂ)) := fun n =>
    ⟨S.P.map (I n), (Measure.isProbabilityMeasure_map_iff (hI n)).2 inferInstance⟩
  let μ : ProbabilityMeasure ((C(ℝ, ℂ) × PathLawFamily) × C(ℂ, ℂ)) :=
    ⟨ν₀.map gr, (Measure.isProbabilityMeasure_map_iff hgr.aemeasurable).2 inferInstance⟩
  have hmarg : ν₀.map Prod.fst = S.P.map η' := FirstPass.Derived.map_fst_eq_map_of_tendsto_integral hη' hconv
  have hνμ : ∀ n, (S.P.map (Z n)).map Prod.fst = S.P.map η' := fun n => by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hZ n)]
    rfl
  have hconv' : ∀ f : (C(ℝ, ℂ) × PathLawFamily) →ᵇ ℝ,
      Tendsto (fun n => ∫ x, f x ∂(S.P.map (Z n))) atTop (𝓝 (∫ x, f x ∂ν₀)) := fun f =>
    (hconv f).congr fun n => (integral_map (hZ n) f.continuous.aestronglyMeasurable).symm
  have hweak : Tendsto μs atTop (𝓝 μ) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
    have h1 : ∀ n, ∫ x, f x ∂(μs n : Measure ((C(ℝ, ℂ) × PathLawFamily) × C(ℂ, ℂ))) =
        ∫ x, f (x, Fa x.1) ∂(S.P.map (Z n)) := fun n => by
      show ∫ x, f x ∂(S.P.map (gr ∘ Z n)) = _
      rw [← AEMeasurable.map_map_of_aemeasurable hgr.aemeasurable (hZ n)]
      exact integral_map hgr.aemeasurable f.continuous.aestronglyMeasurable
    have h2 : ∫ x, f x ∂(μ : Measure ((C(ℝ, ℂ) × PathLawFamily) × C(ℂ, ℂ))) =
        ∫ x, f (x, Fa x.1) ∂ν₀ :=
      integral_map hgr.aemeasurable f.continuous.aestronglyMeasurable
    rw [h2]
    exact (tendsto_integral_comp_prodMk_of_map_fst_eq hνμ hmarg hconv' hFa f).congr fun n => (h1 n).symm
  -- the good environments
  have hprop : ∀ᵐ ω ∂S.P, Tendsto (⇑(η' ω)) (cocompact ℝ) (cocompact ℂ) := by
    filter_upwards [hS.ae_tendsto_cocompact, hae] with ω h1 h2
    rw [h2]
    exact h1
  have hCG : ∀ᵐ ω ∂S.P, InteriorCompGood S η' ε a u b ω := by
    have hm : ∀ᵐ ω ∂S.P, ∀ n, S.mult (ε n) ω = cellSideMult (ε n) (η' ω) :=
      ae_all_iff.2 fun n => by
        filter_upwards [hcell γ hγ hγ2 Ω S hS (ε n) (hε0 n), hae] with ω h1 h2
        rw [h2]
        exact h1
    filter_upwards [hgood, ae_windowDomain_preimage_subset_Ioo hS hae a u b,
      hS.ae_fixedTime_singleton_fibre u, hm, hae] with ω h1 h2 h3 h4 h5
    exact ⟨h1, h2, fun t ht => h3 t (by rw [← h5]; exact ht), h4⟩
  have hnull : S.P {ω | ¬ InteriorCompGood S η' ε a u b ω} = 0 := ae_iff.1 hCG
  have hmesh : ∀ n, MeasurableSet {ω | ¬ InteriorGoodMesh a u b r (ε n) (η' ω)} := fun n =>
    (hη' (measurableSet_interiorGoodMesh a u b hr hr1 (ε n))).compl
  -- the badness: Lévy–Prokhorov distance at `η(u)` plus the indicator of the bad environments
  let LPd : ℕ → Ω → ℝ := fun n ω => (pathLevyProkhorovEDist
    (walkPathLaw S (fun ω => vertexPoint (ε n) (⇑(η' ω))) (S.mε_nonneg (ε n)) (ε n) ⌈u / ε n⌉ ω)
    (interpWalkLaw S η' (ε n) ω (η' ω u))).toReal
  let h : ℕ → Ω → ℝ := fun n ω => LPd n ω + if InteriorGoodAt S η' ε a u b r n ω then 0 else 1
  have hLPd0 : ∀ n ω, 0 ≤ LPd n ω := fun _ _ => ENNReal.toReal_nonneg
  have hind0 : ∀ n ω, (0 : ℝ) ≤ if InteriorGoodAt S η' ε a u b r n ω then 0 else 1 := fun n ω => by
    split_ifs <;> norm_num
  have hh : ∀ c : ℝ, 0 < c → Tendsto (fun n => S.P {ω | c < h n ω}) atTop (𝓝 0) := by
    intro c hc
    have hA := FrozenPath.tendsto_prob_pathLevyProkhorovEDist_ceil hS hη' hae hε0 hε hEqLaw hdiam u hc
    have hB : Tendsto (fun n => S.P {ω | ¬ InteriorGoodMesh a u b r (ε n) (η' ω)}) atTop (𝓝 0) := by
      refine FrozenPath.tendsto_measure_of_ae_eventually_notMem hmesh ?_
      filter_upwards [hCG, hprop] with ω hω hp
      filter_upwards [eventually_interiorGoodMesh hω.1 hr hr1 hp hε] with n hn
      exact fun h' => h' hn
    have hsum := hA.add hB
    rw [add_zero] at hsum
    have hpos : ∀ᶠ n in atTop, 0 < S.mε (ε n) := hmε.eventually_gt_atTop 0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hpos] with n hn
    have hsub : {ω | c < h n ω} ⊆ {ω | ENNReal.ofReal c < pathLevyProkhorovEDist
        (walkPathLaw S (fun ω => vertexPoint (ε n) (⇑(η' ω))) (S.mε_nonneg (ε n)) (ε n) ⌈u / ε n⌉ ω)
        (interpWalkLaw S η' (ε n) ω (η' ω u))} ∪
          {ω | ¬ InteriorGoodMesh a u b r (ε n) (η' ω)} ∪ {ω | ¬ InteriorCompGood S η' ε a u b ω} := by
      intro ω hω
      have hω' : c < LPd n ω + if InteriorGoodAt S η' ε a u b r n ω then 0 else 1 := hω
      by_cases hP : InteriorGoodAt S η' ε a u b r n ω
      · rw [ite_eq_left hP, add_zero] at hω'
        refine Or.inl (Or.inl ?_)
        exact (ENNReal.ofReal_lt_iff_lt_toReal hc.le (FrozenPath.pathLevyProkhorovEDist_ne_top _ _)).2 hω'
      · by_cases hg : InteriorCompGood S η' ε a u b ω
        · by_cases hm : InteriorGoodMesh a u b r (ε n) (η' ω)
          · exact absurd ⟨hg, hm, hn⟩ hP
          · exact Or.inl (Or.inr hm)
        · exact Or.inr hg
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [hnull, add_zero]
    exact measure_union_le _ _
  -- almost surely under the limit: the adjoined coordinate is the chart code of the curve, the curve is good, and the
  -- law family defines a time change of Brownian motion
  have hgraph : ∀ᵐ e ∂(μ : Measure ((C(ℝ, ℂ) × PathLawFamily) × C(ℂ, ℂ))), e.2 = Fa e.1.1 := by
    have hmeas : MeasurableSet ((fun e : (C(ℝ, ℂ) × PathLawFamily) × C(ℂ, ℂ) =>
        (e.2, Fa e.1.1)) ⁻¹' diagonal (C(ℂ, ℂ))) :=
      isClosed_diagonal.measurableSet.preimage
        (measurable_snd.prodMk (hFa.comp (measurable_fst.comp measurable_fst)))
    exact (ae_map_iff hgr.aemeasurable hmeas).2 (ae_of_all _ fun x => rfl)
  have hfst : (μ : Measure ((C(ℝ, ℂ) × PathLawFamily) × C(ℂ, ℂ))).map Prod.fst = ν₀ := by
    show (ν₀.map gr).map Prod.fst = ν₀
    rw [Measure.map_map measurable_fst hgr]
    exact Measure.map_id
  have hdtc : ∀ᵐ e ∂(μ : Measure ((C(ℝ, ℂ) × PathLawFamily) × C(ℂ, ℂ))),
      DefinesTimeChangedBM e.1.2 := by
    have h' : ∀ᵐ x ∂((μ : Measure ((C(ℝ, ℂ) × PathLawFamily) × C(ℂ, ℂ))).map Prod.fst),
        DefinesTimeChangedBM x.2 := by
      rw [hfst]
      exact hdef
    exact ae_of_ae_map measurable_fst.aemeasurable h'
  have hgl : ∀ᵐ e ∂(μ : Measure ((C(ℝ, ℂ) × PathLawFamily) × C(ℂ, ℂ))), interiorWindowGood a u b e.1.1 := by
    have h' : ∀ᵐ η ∂(S.P.map η'), interiorWindowGood a u b η :=
      (ae_map_iff hη'.aemeasurable (measurableSet_interiorWindowGood a u b)).2 hgood
    have h'' : ∀ᵐ x ∂ν₀, interiorWindowGood a u b x.1 := by
      refine ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable ?_
      rw [hmarg]
      exact h'
    rw [← hfst] at h''
    exact ae_of_ae_map measurable_fst.aemeasurable h''
  refine ExtendedMapping.tendsto_measure_le_of_badness (lam := fun _ => S.P) (I := I) hI (μs := μs)
    (fun n => rfl) hweak (h := h) hh
    (G := fun n ω => |∫ t, g t ∂((interiorIntervalObs a u b (ε n) (η' ω) (S.mult (ε n) ω)).exitLawAtPoint (ε n) r
            (S.mε (ε n)) (Finset.Ioc ⌊a / ε n⌋ ⌈b / ε n⌉) 0 : Measure ℝ≥0∞) -
        ∫ t, g t ∂((interpWalkLaw S η' (ε n) ω (η' ω u) : Measure (ContinuousPath ℂ)).map
          (interiorPathGridExit (Real.toNNReal (S.mε (ε n)))⁻¹
            (gapDomain (interiorSubdiskGap a u b r hr hr1 (η' ω))))  : Measure ℝ≥0∞)|) ?_ hδ
  filter_upwards [hgraph, hdtc, hgl] with e he hK hgle
  intro k x hk hsm hIx
  -- the coordinates converge
  have hη : Tendsto (fun l => η' (x l)) atTop (𝓝 e.1.1) :=
    ((continuous_fst.comp continuous_fst).tendsto e).comp hIx
  have hKs : Tendsto (fun l => interpWalkLaw S η' (ε (k l)) (x l)) atTop (𝓝 e.1.2) :=
    ((continuous_snd.comp continuous_fst).tendsto e).comp hIx
  have hΦ : Tendsto (fun l => openWindowDiscCode a u b (η' (x l))) atTop (𝓝 (openWindowDiscCode a u b e.1.1)) := by
    have h1 : Tendsto (fun l => I (k l) (x l)) atTop (𝓝 e) := hIx
    have h2 : Tendsto (fun l => (I (k l) (x l)).2) atTop (𝓝 e.2) := (continuous_snd.tendsto e).comp h1
    rw [he] at h2
    exact h2
  -- eventually the environments are good
  obtain ⟨L, hL⟩ := eventually_atTop.1 (hsm (1 / 2) (by norm_num))
  have hPL : ∀ l, L ≤ l → InteriorGoodAt S η' ε a u b r (k l) (x l) := fun l hl => by
    by_contra hnP
    have h1 : LPd (k l) (x l) + (if InteriorGoodAt S η' ε a u b r (k l) (x l) then 0 else 1) ≤ 1 / 2 :=
      hL l hl
    rw [ite_eq_right hnP] at h1
    linarith [hLPd0 (k l) (x l)]
  -- the Lévy–Prokhorov distances tend to `0`
  have hLP : Tendsto (fun l => LPd (k l) (x l)) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun c hc => Eventually.of_forall fun l => hc.trans_le (hLPd0 _ _), fun c hc => ?_⟩
    filter_upwards [hsm (c / 2) (by linarith)] with l hl
    have hl' : LPd (k l) (x l) + (if InteriorGoodAt S η' ε a u b r (k l) (x l) then 0 else 1) ≤ c / 2 := hl
    linarith [hind0 (k l) (x l)]
  -- shift past `L`
  have hL0 : Tendsto (fun l : ℕ => l + L) atTop atTop := tendsto_add_atTop_nat L
  have hks : Tendsto k atTop atTop := hk
  have hdiff := tendsto_abs_sub_interiorExitLaw_of_admissible (S := S) (η' := η') hε0 a u b r hau hub hr hr1 g
    (k := fun l => k (l + L)) (x := fun l => x (l + L)) (fun l => hPL _ (Nat.le_add_left L l))
    (hmε.comp (hks.comp hL0)) hgle (hη.comp hL0) (hΦ.comp hL0) (hKs.comp hL0) (hLP.comp hL0) hK
  exact (tendsto_add_atTop_iff_nat L).1 hdiff

end MatedCRT
