import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawDefs
import LatticeProb.Prob.CellConfigurations.DyadicCappedSquare
import LatticeProb.LQG.Metric.Field.Measurable
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-!
# Route-independent helpers for the law clause of Lemma A.4

Three auxiliary facts for the proof of the law clause of Gwynne–Miller–Sheffield (arXiv:1705.11161, Lemma A.4).

## Main definitions

* `ZeroConeLaw.chainMassAt`, `ZeroConeLaw.rootGenAt`, `ZeroConeLaw.cellAt`: the masses of the chain of squares of a
  dyadic system at a point `w`, the generation of the largest square of the chain of mass at most `m`, and the lower
  left corner and side of that square.

## Main statements

* `ZeroConeLaw.measure_eq_of_map_restrictTo_ballOpen_eq`: a finite law on fields is determined by its restrictions
  to the balls about the origin.
* `ZeroConeLaw.ae_massScale_pos`: the mass radius is almost surely positive at an independent point with a Lebesgue
  density, for fields in the good set whose area measure has total mass more than `1`.
* `ZeroConeLaw.measurable_cellAt`, `ZeroConeLaw.countable_range_cellAt`,
  `ZeroConeLaw.isCappedSquare_cornerSquare_cellAt`: the cell at `w` is jointly measurable, takes countably many
  values for a fixed measure and system, and is the capped square `Ŝ_m(w)` at off-grid points.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace MatedCRT.ZeroConeLaw

open MatedCRTHarmonic MatedCRTHarmonic.MatedCRT
open ZeroConeRoot (DyCoord)
open LatticeProb.DyadicOffset (gridFloor dyadicSquares IsCompatible IsOffGrid squareAt cornerSquare)
open LatticeProb.CappedSquare (IsCappedSquare)

/-! ### Laws of fields and restrictions to balls -/

section Restrict

/-- A test function on `ℂ` with support in an open set `U` is the inclusion of a test function on `U`. -/
theorem exists_monoCLM_eq {U : TopologicalSpace.Opens ℂ} (φ : LQGMetric.TestC)
    (hφ : tsupport (φ : ℂ → ℝ) ⊆ U) :
    ∃ ψ : LQGMetric.TestOn U,
      TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := U) (Ω₂ := ⊤) ψ = φ := by
  refine ⟨⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩, TestFunction.ext fun x => ?_⟩
  rw [TestFunction.monoCLM_apply]
  simp only [le_refl, le_top, and_self, ↓reduceIte]
  rfl

theorem restrictTo_apply_of_monoCLM_eq {U : TopologicalSpace.Opens ℂ} (g : Field) {φ : LQGMetric.TestC}
    {ψ : LQGMetric.TestOn U} (hψ : TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := U) (Ω₂ := ⊤) ψ = φ) :
    LQGMetric.restrictTo U g ψ = g φ := by
  rw [← hψ]
  rfl

/-- The supports of finitely many test functions lie in a common ball about the origin. -/
theorem exists_forall_tsupport_subset_ball (I : Finset LQGMetric.TestC) :
    ∃ n : ℕ, ∀ φ ∈ I, tsupport (φ : ℂ → ℝ) ⊆ Metric.ball (0 : ℂ) n := by
  have hone : ∀ φ : LQGMetric.TestC, ∃ n : ℕ, tsupport (φ : ℂ → ℝ) ⊆ Metric.ball (0 : ℂ) n := by
    intro φ
    obtain ⟨r, hr⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_ball 0
    obtain ⟨n, hn⟩ := exists_nat_ge r
    exact ⟨n, hr.trans (Metric.ball_subset_ball hn)⟩
  choose N hN using hone
  exact ⟨I.sup N, fun φ hφ =>
    (hN φ).trans (Metric.ball_subset_ball (by exact_mod_cast Finset.le_sup (f := N) hφ))⟩

/-- **A finite law on fields is determined by its restrictions to the balls about the origin.** This is the
standard fact that the finite-dimensional distributions determine a law, for the cylinder σ-algebra of
distributions (`IsProjectiveLimit.unique`): finitely many test functions are supported in a common ball
`ballOpen n`, and their pairings are then a measurable function of the restriction to `ballOpen n`. -/
theorem measure_eq_of_map_restrictTo_ballOpen_eq {μ ν : Measure Field} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℕ, μ.map (LQGMetric.restrictTo (ballOpen (n : ℝ))) =
      ν.map (LQGMetric.restrictTo (ballOpen (n : ℝ)))) :
    μ = ν := by
  have hev : Measurable fun (g : Field) (φ : LQGMetric.TestC) => g φ := fun _ hs => ⟨_, hs, rfl⟩
  -- the finite-dimensional laws of the pairings agree
  have hfd : ∀ I : Finset LQGMetric.TestC, μ.map (fun g : Field => I.restrict fun φ => g φ) =
      ν.map (fun g : Field => I.restrict fun φ => g φ) := by
    intro I
    obtain ⟨n, hn⟩ := exists_forall_tsupport_subset_ball I
    choose ψ hψ using fun φ : I => exists_monoCLM_eq (U := ballOpen (n : ℝ)) φ.1 (hn φ.1 φ.2)
    have hF : Measurable fun d : LQGMetric.DistOn (ballOpen (n : ℝ)) => fun φ : I => d (ψ φ) :=
      measurable_pi_iff.2 fun φ => LQGMetric.measurable_distOn_apply (ψ φ)
    have he : (fun g : Field => I.restrict fun φ => g φ) =
        (fun d : LQGMetric.DistOn (ballOpen (n : ℝ)) => fun φ : I => d (ψ φ)) ∘
          LQGMetric.restrictTo (ballOpen (n : ℝ)) := by
      funext g φ
      exact (restrictTo_apply_of_monoCLM_eq g (hψ φ)).symm
    rw [he, ← Measure.map_map hF (LQGMetric.measurable_restrictTo _),
      ← Measure.map_map hF (LQGMetric.measurable_restrictTo _), h n]
  -- hence the laws of the pairing process agree
  have h1 := isProjectiveLimit_map (P := μ) (X := fun (φ : LQGMetric.TestC) (g : Field) => g φ)
    hev.aemeasurable
  have h2 := isProjectiveLimit_map (P := ν) (X := fun (φ : LQGMetric.TestC) (g : Field) => g φ)
    hev.aemeasurable
  have h2' : IsProjectiveLimit (ν.map fun (g : Field) (φ : LQGMetric.TestC) => g φ)
      (fun I : Finset LQGMetric.TestC => μ.map fun g : Field => I.restrict fun φ => g φ) :=
    fun I => (h2 I).trans (hfd I).symm
  have hmap := h1.unique h2'
  -- and the pairings generate the σ-algebra of fields
  ext A hA
  obtain ⟨B, hB, rfl⟩ := hA
  rw [← Measure.map_apply hev hB, ← Measure.map_apply hev hB, hmap]

end Restrict

/-! ### Positivity of the mass radius -/

section MassRadius

/-- On the good set the area map is finite on compacts. -/
theorem areaMap_lt_top_of_mem_goodSet {γ : ℝ} {h : Field} (hh : h ∈ ConeAreaCovariance.goodSet γ) :
    ∀ K : Set ℂ, IsCompact K → ConeAreaCovariance.areaMap γ h K < ⊤ := by
  obtain ⟨hsr, μ', hμ'⟩ := hh
  rw [ConeAreaCovariance.areaMap_of_mem ⟨hsr, μ', hμ'⟩,
    MatedCRTHarmonic.LQGCoord.lqgArea_eq_of_hasAreaLimitS hμ']
  exact hμ'.1

/-- A measure on `ℂ` which is finite on compacts has at most countably many atoms (a σ-finite measure has at most
countably many atoms, `Measure.countable_meas_pos_of_disjoint_iUnion`). -/
theorem countable_setOf_measure_singleton_pos {M : Measure ℂ} (hM : ∀ K : Set ℂ, IsCompact K → M K < ⊤) :
    {z : ℂ | 0 < M {z}}.Countable := by
  have : IsFiniteMeasureOnCompacts M := ⟨hM⟩
  exact Measure.countable_meas_pos_of_disjoint_iUnion (As := fun z : ℂ => ({z} : Set ℂ))
    (fun _ => measurableSet_singleton _) fun _ _ hxy => Set.disjoint_singleton.2 hxy

/-- The mass radius `r_1(z)` is positive for a measure which is finite on compacts, has no atom at `z` and has total
mass more than `1`. -/
theorem massRadius_pos_of_one_lt {M : Measure ℂ} (hM : ∀ K : Set ℂ, IsCompact K → M K < ⊤) {z : ℂ}
    (h0 : M {z} = 0) (h1 : (1 : ℝ≥0∞) < M univ) : 0 < ZeroConeRoot.massRadius M 1 z := by
  -- some ball has mass more than `1`
  have hne : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal 1 < M (Metric.ball z r) := by
    have hmono : Monotone fun n : ℕ => Metric.ball z (n : ℝ) := fun a b hab =>
      Metric.ball_subset_ball (by exact_mod_cast hab)
    have hU := hmono.measure_iUnion (μ := M)
    rw [Metric.iUnion_ball_nat] at hU
    rw [hU] at h1
    obtain ⟨k, hk⟩ := lt_iSup_iff.1 h1
    refine ⟨(k : ℝ) + 1, by positivity, ?_⟩
    rw [ENNReal.ofReal_one]
    exact hk.trans_le (measure_mono (Metric.ball_subset_ball (by linarith)))
  -- small balls have mass less than `1`
  have hanti : Antitone fun n : ℕ => Metric.ball z (1 / ((n : ℝ) + 1)) := fun a b hab =>
    Metric.ball_subset_ball (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hab 1))
  have hinter : ⋂ n : ℕ, Metric.ball z (1 / ((n : ℝ) + 1)) = {z} := by
    ext x
    simp only [mem_iInter, Metric.mem_ball, mem_singleton_iff]
    constructor
    · intro hx
      by_contra hxz
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 hxz)
      exact absurd (hx n) (not_lt.2 hn.le)
    · rintro rfl n
      rw [dist_self]
      positivity
  have hfin : ∃ n : ℕ, M (Metric.ball z (1 / ((n : ℝ) + 1))) ≠ ⊤ :=
    ⟨0, ((measure_mono Metric.ball_subset_closedBall).trans_lt (hM _ (isCompact_closedBall z _))).ne⟩
  have ht := tendsto_measure_iInter_atTop (μ := M)
    (fun n => measurableSet_ball.nullMeasurableSet) hanti hfin
  rw [hinter, h0] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 one_pos))).exists
  refine lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) (le_csInf hne fun r hr => ?_)
  by_contra hlt
  exact absurd (hr.2.trans_le (measure_mono (Metric.ball_subset_ball (not_le.1 hlt).le))) (not_lt.2 hn.le)

/-- **The mass radius is almost surely positive at an independent point with a Lebesgue density**, for fields in
the good set whose area measure has total mass more than `1`. The area measure is finite on compacts, so it has at
most countably many atoms (a σ-finite measure has at most countably many atoms); this countable set is Lebesgue-null,
hence null for the law of the point, and off it the mass radius is positive (Fubini). -/
theorem ae_massScale_pos {γ : ℝ} {μ : Measure Field} [SFinite μ] {ν : Measure ℂ} [SFinite ν]
    (hν : ν ≪ volume) (hgood : ∀ᵐ h ∂μ, h ∈ ConeAreaCovariance.goodSet γ)
    (hmass : ∀ᵐ h ∂μ, (1 : ℝ≥0∞) < ConeAreaCovariance.areaMap γ h Set.univ) :
    ∀ᵐ p ∂(μ.prod ν), 0 < massScale γ p.1 p.2 := by
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const (measurable_massScale γ))).2 ?_
  filter_upwards [hgood, hmass] with h hh h1
  have hloc := areaMap_lt_top_of_mem_goodSet hh
  have hnull : ν {z : ℂ | 0 < ConeAreaCovariance.areaMap γ h {z}} = 0 :=
    hν ((countable_setOf_measure_singleton_pos hloc).measure_zero volume)
  refine ae_iff.2 (measure_mono_null (fun z hz => ?_) hnull)
  have hz' : ¬ 0 < massScale γ h z := hz
  show 0 < ConeAreaCovariance.areaMap γ h {z}
  by_contra hz0
  exact hz' (massRadius_pos_of_one_lt hloc (nonpos_iff_eq_zero.1 (not_lt.1 hz0)) h1)

end MassRadius

/-! ### The capped-square cell at a point -/

section Cell

/-- The largest index of a measurable family of sets indexed by `ℤ` containing a point (`0` if there is none, or
no largest one) is measurable in the point. -/
theorem measurable_sSup_setOf_mem {α : Type*} [MeasurableSpace α] {A : ℤ → Set α}
    (hA : ∀ j, MeasurableSet (A j)) : Measurable fun a => sSup {j : ℤ | a ∈ A j} := by
  have himp : ∀ (j : ℤ) (P : Prop), MeasurableSet {a : α | a ∈ A j → P} := by
    intro j P
    by_cases hP : P
    · convert MeasurableSet.univ using 1
      ext a
      simp [hP]
    · convert (hA j).compl using 1
      ext a
      simp [hP]
  have hgood : MeasurableSet {a : α | (∃ j, a ∈ A j) ∧ ∃ N : ℤ, ∀ j, a ∈ A j → j ≤ N} := by
    have : {a : α | (∃ j, a ∈ A j) ∧ ∃ N : ℤ, ∀ j, a ∈ A j → j ≤ N} =
        (⋃ j, A j) ∩ ⋃ N : ℤ, ⋂ j, {a | a ∈ A j → j ≤ N} := by
      ext a
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter]
    rw [this]
    exact (MeasurableSet.iUnion hA).inter
      (MeasurableSet.iUnion fun N => MeasurableSet.iInter fun j => himp j _)
  refine measurable_to_countable' fun i => ?_
  have hpre : (fun a => sSup {j : ℤ | a ∈ A j}) ⁻¹' {i} =
      (A i ∩ ⋂ j, {a | a ∈ A j → j ≤ i}) ∪
        ({a | (∃ j, a ∈ A j) ∧ ∃ N : ℤ, ∀ j, a ∈ A j → j ≤ N}ᶜ ∩ {_a | i = 0}) := by
    ext a
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_iInter, mem_ofPred_eq,
      mem_compl_iff]
    constructor
    · intro hp
      by_cases hg : (∃ j, a ∈ A j) ∧ ∃ N : ℤ, ∀ j, a ∈ A j → j ≤ N
      · left
        obtain ⟨⟨j₀, hj₀⟩, N, hN⟩ := hg
        have hne : ({j | a ∈ A j} : Set ℤ).Nonempty := ⟨j₀, hj₀⟩
        have hbdd : BddAbove ({j | a ∈ A j} : Set ℤ) := ⟨N, fun j hj => hN j hj⟩
        rw [← hp]
        exact ⟨Int.csSup_mem hne hbdd, fun j hj => le_csSup hbdd hj⟩
      · right
        refine ⟨hg, ?_⟩
        rw [← hp]
        refine ZeroConeRoot.int_sSup_eq_zero fun hs => hg ⟨?_, ?_⟩
        · obtain ⟨j, hj⟩ := hs.1
          exact ⟨j, hj⟩
        · obtain ⟨N, hN⟩ := hs.2
          exact ⟨N, fun j hj => hN hj⟩
    · rintro (⟨hi, hmax⟩ | ⟨hg, rfl⟩)
      · exact le_antisymm (csSup_le ⟨i, hi⟩ fun j hj => hmax j hj)
          (le_csSup ⟨i, fun j hj => hmax j hj⟩ hi)
      · refine ZeroConeRoot.int_sSup_eq_zero fun hs => hg ⟨?_, ?_⟩
        · obtain ⟨j, hj⟩ := hs.1
          exact ⟨j, hj⟩
        · obtain ⟨N, hN⟩ := hs.2
          exact ⟨N, fun j hj => hN hj⟩
  rw [hpre]
  exact ((hA i).inter (MeasurableSet.iInter fun j => himp j _)).union
    (hgood.compl.inter (MeasurableSet.const _))

/-- The mass of the square of generation `j` of the chain of the dyadic system `q` at `w`. -/
def chainMassAt (ν : Measure ℂ) (q : DyCoord) (j : ℤ) (w : ℂ) : ℝ≥0∞ :=
  ZeroConeRoot.sqMass ν (gridFloor q.1 q.2.1 j w.re) (gridFloor q.1 q.2.2 j w.im) ((2 : ℝ) ^ (q.1 + (j : ℝ)))

theorem measurable_chainMassAt (j : ℤ) :
    Measurable fun x : Measure ℂ × DyCoord × ℂ => chainMassAt x.1 x.2.1 j x.2.2 := by
  have hs : Measurable fun x : Measure ℂ × DyCoord × ℂ => x.2.1.1 := measurable_snd.fst.fst
  have ho₁ : Measurable fun x : Measure ℂ × DyCoord × ℂ => x.2.1.2.1 := measurable_snd.fst.snd.fst
  have ho₂ : Measurable fun x : Measure ℂ × DyCoord × ℂ => x.2.1.2.2 := measurable_snd.fst.snd.snd
  have hre : Measurable fun x : Measure ℂ × DyCoord × ℂ => x.2.2.re :=
    Complex.measurable_re.comp measurable_snd.snd
  have him : Measurable fun x : Measure ℂ × DyCoord × ℂ => x.2.2.im :=
    Complex.measurable_im.comp measurable_snd.snd
  exact ZeroConeRoot.measurable_sqMass.comp (measurable_fst.prodMk
    ((ZeroConeRoot.measurable_gridFloor j hs ho₁ hre).prodMk
      ((ZeroConeRoot.measurable_gridFloor j hs ho₂ him).prodMk (measurable_const.pow (hs.add_const _)))))

/-- The generation of the capped square at `w`: the largest `j` with `chainMassAt ν q j w ≤ m` (`0` if none). -/
def rootGenAt (ν : Measure ℂ) (q : DyCoord) (m : ℝ≥0∞) (w : ℂ) : ℤ := sSup {j : ℤ | chainMassAt ν q j w ≤ m}

theorem measurable_rootGenAt (m : ℝ≥0∞) :
    Measurable fun x : Measure ℂ × DyCoord × ℂ => rootGenAt x.1 x.2.1 m x.2.2 :=
  measurable_sSup_setOf_mem (A := fun j => {x : Measure ℂ × DyCoord × ℂ | chainMassAt x.1 x.2.1 j x.2.2 ≤ m})
    fun j => measurableSet_le (measurable_chainMassAt j) measurable_const

/-- **The capped-square cell at `w`**: lower left corner and side of the square of generation `rootGenAt` at `w`. -/
def cellAt (ν : Measure ℂ) (q : DyCoord) (m : ℝ≥0∞) (w : ℂ) : ℝ × ℝ × ℝ :=
  (gridFloor q.1 q.2.1 (rootGenAt ν q m w) w.re, gridFloor q.1 q.2.2 (rootGenAt ν q m w) w.im,
    (2 : ℝ) ^ (q.1 + (rootGenAt ν q m w : ℝ)))

/-- L3 (i). Joint measurability of the cell in the measure, the system and the point. -/
theorem measurable_cellAt (m : ℝ≥0∞) : Measurable fun x : Measure ℂ × DyCoord × ℂ => cellAt x.1 x.2.1 m x.2.2 := by
  have hs : Measurable fun y : DyCoord × ℂ => y.1.1 := measurable_fst.fst
  have ho₁ : Measurable fun y : DyCoord × ℂ => y.1.2.1 := measurable_fst.snd.fst
  have ho₂ : Measurable fun y : DyCoord × ℂ => y.1.2.2 := measurable_fst.snd.snd
  have hre : Measurable fun y : DyCoord × ℂ => y.2.re := Complex.measurable_re.comp measurable_snd
  have him : Measurable fun y : DyCoord × ℂ => y.2.im := Complex.measurable_im.comp measurable_snd
  have hG : Measurable fun r : ℤ × (DyCoord × ℂ) =>
      ((gridFloor r.2.1.1 r.2.1.2.1 r.1 r.2.2.re, gridFloor r.2.1.1 r.2.1.2.2 r.1 r.2.2.im,
        (2 : ℝ) ^ (r.2.1.1 + (r.1 : ℝ))) : ℝ × ℝ × ℝ) := by
    refine measurable_from_prod_countable_right fun j => ?_
    exact (ZeroConeRoot.measurable_gridFloor j hs ho₁ hre).prodMk
      ((ZeroConeRoot.measurable_gridFloor j hs ho₂ him).prodMk (measurable_const.pow (hs.add_const (j : ℝ))))
  exact hG.comp (f := fun x : Measure ℂ × DyCoord × ℂ => (rootGenAt x.1 x.2.1 m x.2.2, x.2))
    ((measurable_rootGenAt m).prodMk measurable_snd)

/-- L3 (ii). For a fixed measure and system, the cells form a countable family: the cell of generation `j` has its
corner on the grid of generation `j`, a translate of `2^(s + j) ℤ` in each coordinate. -/
theorem countable_range_cellAt (ν : Measure ℂ) (q : DyCoord) (m : ℝ≥0∞) :
    (Set.range (cellAt ν q m)).Countable := by
  refine (Set.countable_range fun t : ℤ × ℤ × ℤ =>
    ((-((2 : ℝ) ^ q.1 * q.2.1 t.1.toNat) + t.2.1 * (2 : ℝ) ^ (q.1 + (t.1 : ℝ)),
      -((2 : ℝ) ^ q.1 * q.2.2 t.1.toNat) + t.2.2 * (2 : ℝ) ^ (q.1 + (t.1 : ℝ)),
      (2 : ℝ) ^ (q.1 + (t.1 : ℝ))) : ℝ × ℝ × ℝ)).mono ?_
  rintro _ ⟨w, rfl⟩
  obtain ⟨n₁, hn₁⟩ := LatticeProb.DyadicOffset.gridFloor_mem q.1 q.2.1 (rootGenAt ν q m w) w.re
  obtain ⟨n₂, hn₂⟩ := LatticeProb.DyadicOffset.gridFloor_mem q.1 q.2.2 (rootGenAt ν q m w) w.im
  exact ⟨(rootGenAt ν q m w, n₁, n₂), Prod.ext hn₁.symm (Prod.ext hn₂.symm rfl)⟩

/-- L3 (iii). **The cell is the capped square** at an off-grid point where the capped square exists: the capped
square `Ŝ_m(w)` of Gwynne–Miller–Sheffield (arXiv:1705.11161, (A.2)), the largest square of the dyadic system
containing `w` of mass at most `m`, is the square of generation `rootGenAt ν q m w` of the chain at `w`. -/
theorem isCappedSquare_cornerSquare_cellAt {ν : Measure ℂ} (hν : ∀ K : Set ℂ, IsCompact K → ν K < ⊤)
    {q : DyCoord} {m : ℝ≥0∞} {w : ℂ} (hw : IsOffGrid q.1 q.2.1 q.2.2 w) {S : Set ℂ}
    (hS : IsCappedSquare (dyadicSquares q.1 q.2.1 q.2.2) (⇑ν) m w S) :
    S = cornerSquare (cellAt ν q m w).1 (cellAt ν q m w).2.1 (cellAt ν q m w).2.2 := by
  have hcm : ∀ j : ℤ, chainMassAt ν q j w = ν (squareAt q.1 q.2.1 q.2.2 j w) := by
    intro j
    rw [chainMassAt, ZeroConeRoot.sqMass_eq hν, squareAt]
  obtain ⟨j₀, hj₀⟩ := LatticeProb.DyadicOffset.eq_squareAt_of_mem hw hS.mem_family hS.mem
  have hgr : IsGreatest {j : ℤ | chainMassAt ν q j w ≤ m} j₀ := by
    refine ⟨?_, fun j hj => ?_⟩
    · show chainMassAt ν q j₀ w ≤ m
      rw [hcm, ← hj₀]
      exact hS.mass_le
    · have hj' : ν (squareAt q.1 q.2.1 q.2.2 j w) ≤ m := by
        rw [← hcm]
        exact hj
      have hsub := hS.subset (LatticeProb.DyadicOffset.squareAt_mem_dyadicSquares j w)
        (LatticeProb.DyadicOffset.mem_squareAt j w) hj'
      rw [hj₀] at hsub
      have hside := ZeroConeRoot.side_le_of_cornerSquare_subset (by positivity) hsub
      have hexp := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 hside
      have hjr : (j : ℝ) ≤ j₀ := by linarith
      exact_mod_cast hjr
  have hroot : rootGenAt ν q m w = j₀ := hgr.csSup_eq
  rw [hj₀]
  show squareAt q.1 q.2.1 q.2.2 j₀ w = squareAt q.1 q.2.1 q.2.2 (rootGenAt ν q m w) w
  rw [hroot]

end Cell

end MatedCRT.ZeroConeLaw
