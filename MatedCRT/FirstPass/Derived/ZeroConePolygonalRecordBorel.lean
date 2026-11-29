import MatedCRT.FirstPass.Derived.ZeroConePolygonalBorelSites
import MatedCRT.FirstPass.Derived.ZeroConePolygonalRecord

/-!
# The classes of the patch records are Borel sets of data

The Borel measurability of the polygonal cell configuration of a unit-mesh datum `w = (η, m)`, in
the topology on cell configurations of Gwynne–Miller–Sheffield (arXiv:1807.07515v3, (1.14)–(1.15),
p. 15), approximates the configuration by representatives of countably many classes of finite
records (`record n w`). This file proves that every class `{w | record n w = c}` is a Borel set,
for the compact-open Borel `σ`-algebra on the curves and the product of the discrete `σ`-algebras
on the edge counts. The route is Borel throughout: no analytic sets are used. This measurability
argument is ours: it is not part of the printed proofs.

Off the valid data the record is `none`, and the valid data form a Borel set
(`measurableSet_unitMeshValid`). On the valid data every coordinate of a patch record is a finite
set, and membership of a fixed element in it is equivalent to a countable Boolean combination of the
Borel tests of `ZeroConePolygonalBorelSites`:

* a label is recorded iff its polygonal cell meets the closed ball of radius `R`: some site `p` has
  `K_j` meeting its tile and either `j` owns the tile and the tile meets the ball, or the shared
  piece of the tile (its facets and the spokes from `p` to the ends of the facets) meets the ball
  (`mem_labelSet_iff`); a spoke `[p, v]` to an end `v` of the facet with `q` meets the ball iff for
  two further sites `q₁, q₂` some point `v` on the three facets with `q, q₁, q₂` and some
  `θ ∈ [0, 1]` have `‖(1 - θ) p + θ v‖ ≤ R` (`SpokeMeets`);
* a site time is recorded iff some recorded label meets its tile; a pair of site times iff their
  sites have a nondegenerate facet; a facet end name `(t, t₁, t₂)` iff the point equidistant from
  the three sites is on the facet and passes the bisector test;
* the remaining coordinates are equalities of named points, conductances and dyadic bins.

## Main statement

* `measurableSet_record_eq`: `∀ n c, MeasurableSet {w | record n w = c}`.
-/

set_option autoImplicit false

open MeasureTheory Set Metric Filter Topology

noncomputable section

namespace MatedCRT.ZeroConePolygonal

open ReflectedGMS

local notation "Datum" => C(ℝ, ℂ) × (ℤ → ℤ → ℕ)

/-! ### Named points -/

theorem measurable_triCircumcenter :
    Measurable fun x : Plane × Plane × Plane => triCircumcenter x.1 x.2.1 x.2.2 := by
  have hD : Measurable fun x : Plane × Plane × Plane => cross (x.2.1 - x.1) (x.2.2 - x.1) := by
    unfold cross
    exact Continuous.measurable (by fun_prop)
  have h0 : Measurable fun x : Plane × Plane × Plane => triCircumcenter x.1 x.2.1 x.2.2 0 := by
    simp only [triCircumcenter_apply_zero]
    exact (Continuous.measurable (by fun_prop)).div hD
  have h1 : Measurable fun x : Plane × Plane × Plane => triCircumcenter x.1 x.2.1 x.2.2 1 := by
    simp only [triCircumcenter_apply_one]
    exact (Continuous.measurable (by fun_prop)).div hD
  refine (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp (Measurable.of_eval fun i => ?_)
  fin_cases i
  · exact h0
  · exact h1

theorem measurable_namedPoint (a : VName) : Measurable fun w : Datum => namedPoint w a := by
  rcases a with t | a
  · exact measurable_curvePlane_apply t
  · have hf : Measurable fun w : Datum =>
        (curvePlane w a.1, curvePlane w a.2.1, curvePlane w a.2.2) :=
      (measurable_curvePlane_apply _).prodMk
        ((measurable_curvePlane_apply _).prodMk (measurable_curvePlane_apply _))
    have hc := measurable_triCircumcenter.comp hf
    simp only [namedPoint_inr]
    exact hc

theorem measurable_mem_siteTimes (t : ℚ) : Measurable fun w : Datum => t ∈ siteTimes w :=
  measurable_exists_siteIndex (P := fun _ j n k => t = dyadicTime j n k)
    fun _ _ _ => measurable_const

theorem measurable_scaleFun_curvePlane (t : ℝ) :
    Measurable fun w : Datum => scaleFun (unitCell w) w.2 (curvePlane w t) :=
  measurable_scaleFun.comp (f := fun w : Datum => (w, curvePlane w t))
    (measurable_id.prodMk (measurable_curvePlane_apply t))

/-! ### The cells meeting a ball -/

/-- **A spoke meets a ball**: some point `v` on the facets of `p` with `q`, `q₁` and `q₂`, within
`M` of the origin for an integer `M`, and some `θ ∈ [0, 1]` have `‖(1 - θ) p + θ v‖ ≤ R`. -/
def SpokeMeets (V : Set Plane) (p q q₁ q₂ : Plane) (R : ℝ) : Prop :=
  ∃ M : ℕ, ∃ x ∈ closedBall (0 : Plane) M ×ˢ Icc (0 : ℝ) 1,
    (∀ i : Fin 3, x.1 ∈ facet V p (![q, q₁, q₂] i)) ∧ ‖(1 - x.2) • p + x.2 • x.1‖ - R ≤ 0

/-- **The test for a recorded label**: the polygonal cell of `j` meets the closed ball of radius
`R` about the origin. -/
def CellMeetsTest (R : ℕ) (j : ℤ) (w : Datum) : Prop :=
  ∃ p ∈ (polygonalInputOf w).V, j ∈ (polygonalInputOf w).labels p ∧
    (((polygonalInputOf w).IsOwner p j ∧
        (facet (polygonalInputOf w).V p p ∩ closedBall 0 R).Nonempty) ∨
      (¬ (polygonalInputOf w).IsOwner p j ∧ ∃ q ∈ (polygonalInputOf w).V,
        IsFanPair (polygonalInputOf w).V p q ∧
          ((facet (polygonalInputOf w).V p q ∩ closedBall 0 R).Nonempty ∨
            ∃ q₁ ∈ (polygonalInputOf w).V, ∃ q₂ ∈ (polygonalInputOf w).V, q₁ ≠ p ∧ q₂ ≠ p ∧
              q₁ ≠ q₂ ∧ SpokeMeets (polygonalInputOf w).V p q q₁ q₂ R)))

theorem measurable_spokeMeets {p q q₁ q₂ : Datum → Plane} (hp : Measurable p) (hq : Measurable q)
    (hq₁ : Measurable q₁) (hq₂ : Measurable q₂) (R : ℝ) :
    Measurable fun w => SpokeMeets (polygonalInputOf w).V (p w) (q w) (q₁ w) (q₂ w) R := by
  have hqi : ∀ i : Fin 3, Measurable fun w => ![q w, q₁ w, q₂ w] i := by
    intro i
    fin_cases i
    · simpa using hq
    · simpa using hq₁
    · simpa using hq₂
  refine Measurable.exists fun M => ?_
  exact measurable_exists_mem_facets (ι := Fin 3)
    (K := closedBall (0 : Plane) M ×ˢ Icc (0 : ℝ) 1) ((isCompact_closedBall _ _).prod isCompact_Icc)
    (F := fun _ _ x => x.1) (fun _ _ => continuous_fst) (fun _ _ => measurable_const)
    (p := fun _ => p) (q := fun i w => ![q w, q₁ w, q₂ w] i) (fun _ => hp) hqi
    (g := fun w x => ‖(1 - x.2) • p w + x.2 • x.1‖ - R)
    (fun w => (by fun_prop : Continuous fun x : Plane × ℝ => ‖(1 - x.2) • p w + x.2 • x.1‖ - R))
    (fun x => (((hp.const_smul (1 - x.2)).add_const (x.2 • x.1)).norm).sub_const R)

theorem measurable_cellMeetsTest (R : ℕ) (j : ℤ) : Measurable fun w => CellMeetsTest R j w := by
  unfold CellMeetsTest
  refine measurable_exists_mem_sites fun t => ?_
  have hp := measurable_curvePlane_apply t
  refine (measurable_mem_labels hp j).and (((measurable_isOwner hp j).and
    (measurable_facet_inter_closedBall_nonempty hp hp measurable_const _)).or
      ((measurable_isOwner hp j).not.and ?_))
  refine measurable_exists_mem_sites fun t' => ?_
  have hq := measurable_curvePlane_apply t'
  refine (measurable_isFanPair hp hq).and
    ((measurable_facet_inter_closedBall_nonempty hp hq measurable_const _).or ?_)
  refine measurable_exists_mem_sites fun t₁ => ?_
  refine measurable_exists_mem_sites fun t₂ => ?_
  have h₁ := measurable_curvePlane_apply t₁
  have h₂ := measurable_curvePlane_apply t₂
  exact (measurable_ne_fun h₁ hp).and ((measurable_ne_fun h₂ hp).and
    ((measurable_ne_fun h₁ h₂).and (measurable_spokeMeets hp hq h₁ h₂ _)))

/-- For two sites with a facet, a spoke to an end of the facet meets a ball iff the spoke test
holds for two further sites. -/
theorem exists_spoke_inter_closedBall_iff {V : Set Plane} {r : Plane → ℝ} (hV : IsSiteSystem V r)
    {p q : Plane} (hp : p ∈ V) (hq : q ∈ V) (R : ℝ) :
    (∃ v ∈ (facet V p q).extremePoints ℝ, (segment ℝ p v ∩ closedBall 0 R).Nonempty) ↔
      ∃ q₁ ∈ V, ∃ q₂ ∈ V, q₁ ≠ p ∧ q₂ ≠ p ∧ q₁ ≠ q₂ ∧ SpokeMeets V p q q₁ q₂ R := by
  constructor
  · rintro ⟨v, hv, y, hys, hyB⟩
    obtain ⟨hvf, q₁, hq₁, q₂, hq₂, h₁, h₂, h₁₂, hv₁, hv₂⟩ :=
      (mem_extremePoints_facet_iff hV hp hq).1 hv
    rw [segment_eq_image] at hys
    obtain ⟨θ, hθ, rfl⟩ := hys
    obtain ⟨M, hM⟩ := exists_nat_ge ‖v‖
    refine ⟨q₁, hq₁, q₂, hq₂, h₁, h₂, h₁₂, M, (v, θ), ⟨mem_closedBall_zero_iff.2 hM, hθ⟩, ?_, ?_⟩
    · intro i
      fin_cases i
      · simpa using hvf
      · simpa using hv₁
      · simpa using hv₂
    · exact sub_nonpos.2 (mem_closedBall_zero_iff.1 hyB)
  · rintro ⟨q₁, hq₁, q₂, hq₂, h₁, h₂, h₁₂, M, ⟨v, θ⟩, ⟨-, hθ⟩, hF, hg⟩
    have hvf : v ∈ facet V p q := by simpa using hF 0
    have hv₁ : v ∈ facet V p q₁ := by simpa using hF 1
    have hv₂ : v ∈ facet V p q₂ := by simpa using hF 2
    refine ⟨v, (mem_extremePoints_facet_iff hV hp hq).2
      ⟨hvf, q₁, hq₁, q₂, hq₂, h₁, h₂, h₁₂, hv₁, hv₂⟩, (1 - θ) • p + θ • v, ?_, ?_⟩
    · rw [segment_eq_image]
      exact ⟨θ, hθ, rfl⟩
    · exact mem_closedBall_zero_iff.2 (sub_nonpos.1 hg)

/-- **A label is recorded iff the cell test holds** (on the valid data). -/
theorem mem_labelSet_iff {w : Datum} (h : UnitMeshValid w) (R : ℕ) (j : ℤ) :
    j ∈ labelSet w R ↔ CellMeetsTest R j w := by
  have hI := isValid_polygonalInputOf h
  have hV := hI.site
  have hpiece : ∀ p ∈ (polygonalInputOf w).V,
      ((polygonalInputOf w).piece p j ∩ closedBall 0 R).Nonempty ↔
        (((polygonalInputOf w).IsOwner p j ∧
            (facet (polygonalInputOf w).V p p ∩ closedBall 0 R).Nonempty) ∨
          (¬ (polygonalInputOf w).IsOwner p j ∧ ∃ q ∈ (polygonalInputOf w).V,
            IsFanPair (polygonalInputOf w).V p q ∧
              ((facet (polygonalInputOf w).V p q ∩ closedBall 0 R).Nonempty ∨
                ∃ q₁ ∈ (polygonalInputOf w).V, ∃ q₂ ∈ (polygonalInputOf w).V, q₁ ≠ p ∧ q₂ ≠ p ∧
                  q₁ ≠ q₂ ∧ SpokeMeets (polygonalInputOf w).V p q q₁ q₂ R))) := by
    intro p hp
    by_cases ho : (polygonalInputOf w).owner p = j
    · have hown : (polygonalInputOf w).IsOwner p j := ho ▸ hI.isOwner_owner p
      rw [PolygonalInput.piece_of_owner ho, facet, inter_self]
      exact ⟨fun hne => Or.inl ⟨hown, hne⟩, by
        rintro (⟨-, hne⟩ | ⟨hno, -⟩)
        · exact hne
        · exact absurd hown hno⟩
    · have hno : ¬ (polygonalInputOf w).IsOwner p j := fun hown => ho (hI.owner_eq hown)
      rw [PolygonalInput.piece_of_ne ho, hV.shared_eq_iUnion_edges hp]
      constructor
      · rintro ⟨y, hy, hyB⟩
        obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 hy
        refine Or.inr ⟨hno, q, hq.2.1, hq, ?_⟩
        rcases hyq with hyq | hyq
        · exact Or.inl ⟨y, hyq, hyB⟩
        · obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.1 hyq
          exact Or.inr ((exists_spoke_inter_closedBall_iff hV hp hq.2.1 R).1 ⟨v, hv, y, hyv, hyB⟩)
      · rintro (⟨hown, -⟩ | ⟨-, q, -, hq, hmeet⟩)
        · exact absurd hown hno
        · rcases hmeet with ⟨y, hyq, hyB⟩ | hspoke
          · exact ⟨y, mem_iUnion₂.2 ⟨q, hq, Or.inl hyq⟩, hyB⟩
          · obtain ⟨v, hv, y, hyv, hyB⟩ :=
              (exists_spoke_inter_closedBall_iff hV hp hq.2.1 R).2 hspoke
            exact ⟨y, mem_iUnion₂.2 ⟨q, hq, Or.inr (mem_iUnion₂.2 ⟨v, hv, hyv⟩)⟩, hyB⟩
  constructor
  · rintro ⟨y, hy, hyB⟩
    obtain ⟨p, ⟨hpV, hpj⟩, hyp⟩ := mem_iUnion₂.1 hy
    exact ⟨p, hpV, hpj, (hpiece p hpV).1 ⟨y, hyp, hyB⟩⟩
  · rintro ⟨p, hpV, hpj, hmeet⟩
    obtain ⟨y, hyp, hyB⟩ := (hpiece p hpV).2 hmeet
    exact ⟨y, mem_iUnion₂.2 ⟨p, ⟨hpV, hpj⟩, hyp⟩, hyB⟩

/-! ### The recorded times and names -/

/-- The test for a recorded site time: some recorded label meets its tile. -/
def TileTest (R : ℕ) (t : ℚ) (w : Datum) : Prop :=
  t ∈ siteTimes w ∧ ∃ j : ℤ, CellMeetsTest R j w ∧ j ∈ (polygonalInputOf w).labels (curvePlane w t)

/-- The test for a recorded pair of site times: their sites have a nondegenerate facet. -/
def FanTest (R : ℕ) (t t' : ℚ) (w : Datum) : Prop :=
  TileTest R t w ∧ t' ∈ siteTimes w ∧
    IsFanPair (polygonalInputOf w).V (curvePlane w t) (curvePlane w t')

/-- The test for a facet end name `(t, t₁, t₂)`: the sites `η(t₁), η(t₂)` are near `η(t)` and the
point equidistant from the three sites is on the facet of `η(t)` and `η(t')` and passes the
bisector test. -/
def EndTest (t t' : ℚ) (a : VName) (w : Datum) : Prop :=
  ∃ t₁ t₂ : ℚ, t₁ ∈ siteTimes w ∧ t₂ ∈ siteTimes w ∧ a = .inr (t, t₁, t₂) ∧
    curvePlane w t₁ ∈ closedBall (curvePlane w t)
      (2 * (scaleFun (unitCell w) w.2 (curvePlane w t) / 99 + 1)) ∧
    curvePlane w t₂ ∈ closedBall (curvePlane w t)
      (2 * (scaleFun (unitCell w) w.2 (curvePlane w t) / 99 + 1)) ∧
    namedPoint w a ∈ facet (polygonalInputOf w).V (curvePlane w t) (curvePlane w t') ∧
      IsBisectorVertex (polygonalInputOf w).V (curvePlane w t) (namedPoint w a)

/-- The test for a recorded name. -/
def NamesTest (R : ℕ) (a : VName) (w : Datum) : Prop :=
  (∃ t : ℚ, TileTest R t w ∧ Sum.inl t = a) ∨ ∃ t t' : ℚ, FanTest R t t' w ∧ EndTest t t' a w

theorem measurable_tileTest (R : ℕ) (t : ℚ) : Measurable fun w => TileTest R t w :=
  (measurable_mem_siteTimes t).and (Measurable.exists fun j => (measurable_cellMeetsTest R j).and
    (measurable_mem_labels (measurable_curvePlane_apply t) j))

theorem measurable_fanTest (R : ℕ) (t t' : ℚ) : Measurable fun w => FanTest R t t' w :=
  (measurable_tileTest R t).and ((measurable_mem_siteTimes t').and
    (measurable_isFanPair (measurable_curvePlane_apply t) (measurable_curvePlane_apply t')))

theorem measurable_endTest (t t' : ℚ) (a : VName) : Measurable fun w => EndTest t t' a w := by
  have hp := measurable_curvePlane_apply t
  have hρ : Measurable fun w : Datum => 2 * (scaleFun (unitCell w) w.2 (curvePlane w t) / 99 + 1) :=
    (((measurable_scaleFun_curvePlane t).div_const 99).add_const 1).const_mul 2
  refine Measurable.exists fun t₁ => Measurable.exists fun t₂ => ?_
  have h₁ := measurable_curvePlane_apply t₁
  have h₂ := measurable_curvePlane_apply t₂
  exact (measurable_mem_siteTimes t₁).and ((measurable_mem_siteTimes t₂).and (measurable_const.and
    ((measurableSet_setOfPred.1 (measurableSet_le (h₁.dist hp) hρ)).and
      ((measurableSet_setOfPred.1 (measurableSet_le (h₂.dist hp) hρ)).and
        ((measurable_mem_facet (measurable_namedPoint a) hp (measurable_curvePlane_apply t')).and
          (measurable_isBisectorVertex hp (measurable_namedPoint a)))))))

theorem measurable_namesTest (R : ℕ) (a : VName) : Measurable fun w => NamesTest R a w :=
  (Measurable.exists fun t => (measurable_tileTest R t).and measurable_const).or
    (Measurable.exists fun t => Measurable.exists fun t' =>
      (measurable_fanTest R t t').and (measurable_endTest t t' a))

theorem mem_tileTimes_iff {w : Datum} (h : UnitMeshValid w) (R : ℕ) (t : ℚ) :
    t ∈ tileTimes w R ↔ TileTest R t w :=
  ⟨fun ⟨ht, j, hj, hjt⟩ => ⟨ht, j, (mem_labelSet_iff h R j).1 hj, hjt⟩,
    fun ⟨ht, j, hj, hjt⟩ => ⟨ht, j, (mem_labelSet_iff h R j).2 hj, hjt⟩⟩

theorem mem_fanTimes_iff {w : Datum} (h : UnitMeshValid w) (R : ℕ) (t t' : ℚ) :
    (t, t') ∈ fanTimes w R ↔ FanTest R t t' w :=
  ⟨fun ⟨ht, ht', hf⟩ => ⟨(mem_tileTimes_iff h R t).1 ht, ht', hf⟩,
    fun ⟨ht, ht', hf⟩ => ⟨(mem_tileTimes_iff h R t).2 ht, ht', hf⟩⟩

theorem mem_endNames_iff {w : Datum} (h : UnitMeshValid w) {t t' : ℚ} (ht : t ∈ siteTimes w)
    (ht' : t' ∈ siteTimes w) (a : VName) : a ∈ endNames w t t' ↔ EndTest t t' a w := by
  have hext := fun v => mem_extremePoints_facet_iff (v := v) (isValid_polygonalInputOf h).site
    (mem_sites_iff.2 ⟨t, ht, rfl⟩) (mem_sites_iff.2 ⟨t', ht', rfl⟩)
  constructor
  · rintro ⟨t₁, h₁, t₂, h₂, ha, hb₁, hb₂, hx⟩
    exact ⟨t₁, t₂, h₁, h₂, ha, hb₁, hb₂, (hext _).1 hx⟩
  · rintro ⟨t₁, t₂, h₁, h₂, ha, hb₁, hb₂, hx⟩
    exact ⟨t₁, h₁, t₂, h₂, ha, hb₁, hb₂, (hext _).2 hx⟩

theorem mem_recordNames_iff {w : Datum} (h : UnitMeshValid w) (R : ℕ) (a : VName) :
    a ∈ recordNames w R ↔ NamesTest R a w := by
  unfold recordNames
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
  constructor
  · rintro (⟨t, ht, rfl⟩ | ⟨⟨t, t'⟩, htt, ha⟩)
    · exact Or.inl ⟨t, (mem_tileTimes_iff h R t).1 ((mem_finsetOf (h.finite_tileTimes R)).1 ht), rfl⟩
    · have htt' := (mem_finsetOf (h.finite_fanTimes R)).1 htt
      refine Or.inr ⟨t, t', (mem_fanTimes_iff h R t t').1 htt', ?_⟩
      exact (mem_endNames_iff h htt'.1.1 htt'.2.1 a).1
        ((mem_finsetOf (h.finite_endNames t t')).1 ha)
  · rintro (⟨t, ht, rfl⟩ | ⟨t, t', htt, ha⟩)
    · exact Or.inl ⟨t, (mem_finsetOf (h.finite_tileTimes R)).2 ((mem_tileTimes_iff h R t).2 ht), rfl⟩
    · have htt' := (mem_fanTimes_iff h R t t').2 htt
      refine Or.inr ⟨(t, t'), (mem_finsetOf (h.finite_fanTimes R)).2 htt', ?_⟩
      exact (mem_finsetOf (h.finite_endNames t t')).2
        ((mem_endNames_iff h htt'.1.1 htt'.2.1 a).2 ha)

/-! ### The patch records -/

/-- A finite set depending on the datum equals a given finite set on a Borel set of valid data, when
membership of each element is a Borel test on the valid data. -/
theorem measurableSet_valid_finset_eq {α : Type*} [Countable α] {A : Datum → Finset α}
    {T : α → Datum → Prop} (hT : ∀ x, Measurable (T x))
    (hA : ∀ w, UnitMeshValid w → ∀ x, x ∈ A w ↔ T x w) (B : Finset α) :
    MeasurableSet {w | UnitMeshValid w ∧ A w = B} := by
  have e : {w | UnitMeshValid w ∧ A w = B} = {w | UnitMeshValid w ∧ ∀ x, T x w ↔ x ∈ B} := by
    ext w
    constructor
    · rintro ⟨hv, rfl⟩
      exact ⟨hv, fun x => (hA w hv x).symm⟩
    · rintro ⟨hv, hB⟩
      exact ⟨hv, Finset.ext fun x => (hA w hv x).trans (hB x)⟩
  rw [e]
  exact measurableSet_setOfPred.2 ((measurableSet_setOfPred.1 measurableSet_unitMeshValid).and
    (Measurable.forall fun x => (hT x).iff measurable_const))

theorem patchRecord_eq_iff {r r' : PatchRecord} :
    r = r' ↔ r.labels = r'.labels ∧ r.tiles = r'.tiles ∧ r.fans = r'.fans ∧ r.names = r'.names ∧
      r.same = r'.same ∧ r.cond = r'.cond ∧ r.bins = r'.bins := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    cases r
    cases r'
    cases h1
    cases h2
    cases h3
    cases h4
    cases h5
    cases h6
    cases h7
    rfl

/-- **The patch record classes are Borel on the valid data.** -/
theorem measurableSet_valid_patchRecord_eq (n R : ℕ) (r : PatchRecord) :
    MeasurableSet {w | UnitMeshValid w ∧ patchRecord n R w = r} := by
  have hfinL : ∀ w : Datum, UnitMeshValid w → (labelSet w R).Finite := fun w h =>
    (isValid_polygonalInputOf h).finite_cells_meeting 0 R
  have hc : ∀ i j : ℤ, Measurable fun w : Datum => w.2 i j := fun i j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)
  -- the seven coordinates
  have m1 := measurableSet_valid_finset_eq (A := fun w => (patchRecord n R w).labels)
    (T := fun j w => CellMeetsTest R j w) (fun j => measurable_cellMeetsTest R j)
    (fun w h j => (mem_finsetOf (hfinL w h)).trans (mem_labelSet_iff h R j)) r.labels
  have m2 := measurableSet_valid_finset_eq (A := fun w => (patchRecord n R w).tiles)
    (T := fun x w => TileTest R x.1 w ∧
      (∀ i, i ∈ (polygonalInputOf w).labels (curvePlane w x.1) ↔ i ∈ x.2.1) ∧
        (polygonalInputOf w).IsOwner (curvePlane w x.1) x.2.2)
    (fun x => (measurable_tileTest R x.1).and ((Measurable.forall fun i =>
      (measurable_mem_labels (measurable_curvePlane_apply _) i).iff measurable_const).and
        (measurable_isOwner (measurable_curvePlane_apply _) _)))
    (fun w h x => by
      have hI := isValid_polygonalInputOf h
      obtain ⟨t, L, o⟩ := x
      show (t, L, o) ∈ (finsetOf (tileTimes w R)).image _ ↔ _
      rw [Finset.mem_image]
      constructor
      · rintro ⟨t', ht', he⟩
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact ⟨(mem_tileTimes_iff h R _).1 ((mem_finsetOf (h.finite_tileTimes R)).1 ht'),
          fun i => (mem_finsetOf (hI.finite_labels _)).symm, hI.isOwner_owner _⟩
      · rintro ⟨ht, hL, ho⟩
        refine ⟨t, (mem_finsetOf (h.finite_tileTimes R)).2 ((mem_tileTimes_iff h R t).2 ht), ?_⟩
        simp only [Prod.mk.injEq, true_and]
        exact ⟨Finset.ext fun i => (mem_finsetOf (hI.finite_labels _)).trans (hL i), hI.owner_eq ho⟩)
    r.tiles
  have m3 := measurableSet_valid_finset_eq (A := fun w => (patchRecord n R w).fans)
    (T := fun x w => FanTest R x.1 x.2.1 w ∧ ∀ a, EndTest x.1 x.2.1 a w ↔ a ∈ x.2.2)
    (fun x => (measurable_fanTest R x.1 x.2.1).and (Measurable.forall fun a =>
      (measurable_endTest x.1 x.2.1 a).iff measurable_const))
    (fun w h x => by
      obtain ⟨t, t', E⟩ := x
      simp only [patchRecord, Finset.mem_image]
      constructor
      · rintro ⟨⟨s, s'⟩, hss, he⟩
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        have hss' := (mem_finsetOf (h.finite_fanTimes R)).1 hss
        exact ⟨(mem_fanTimes_iff h R _ _).1 hss', fun a =>
          ((mem_endNames_iff h hss'.1.1 hss'.2.1 a).symm).trans
            (mem_finsetOf (h.finite_endNames _ _)).symm⟩
      · rintro ⟨htt, hE⟩
        have htt' := (mem_fanTimes_iff h R t t').2 htt
        refine ⟨(t, t'), (mem_finsetOf (h.finite_fanTimes R)).2 htt', ?_⟩
        simp only [Prod.mk.injEq, true_and]
        exact Finset.ext fun a => (mem_finsetOf (h.finite_endNames t t')).trans
          ((mem_endNames_iff h htt'.1.1 htt'.2.1 a).trans (hE a)))
    r.fans
  have m4 := measurableSet_valid_finset_eq (A := fun w => (patchRecord n R w).names)
    (T := fun a w => NamesTest R a w) (fun a => measurable_namesTest R a)
    (fun w h a => mem_recordNames_iff h R a) r.names
  have m5 := measurableSet_valid_finset_eq (A := fun w => (patchRecord n R w).same)
    (T := fun x w => NamesTest R x.1 w ∧ NamesTest R x.2 w ∧ namedPoint w x.1 = namedPoint w x.2)
    (fun x => (measurable_namesTest R x.1).and ((measurable_namesTest R x.2).and
      (measurableSet_setOfPred.1 (measurableSet_eq_fun (measurable_namedPoint x.1)
        (measurable_namedPoint x.2)))))
    (fun w h x => by
      show x ∈ (recordNames w R ×ˢ recordNames w R).filter _ ↔ _
      rw [Finset.mem_filter, Finset.mem_product, mem_recordNames_iff h, mem_recordNames_iff h,
        and_assoc])
    r.same
  have m6 := measurableSet_valid_finset_eq (A := fun w => (patchRecord n R w).cond)
    (T := fun x w => CellMeetsTest R x.1 w ∧ CellMeetsTest R x.2.1 w ∧ w.2 x.1 x.2.1 = x.2.2)
    (fun x => (measurable_cellMeetsTest R x.1).and ((measurable_cellMeetsTest R x.2.1).and
      ((hc x.1 x.2.1).eq_const x.2.2)))
    (fun w h x => by
      obtain ⟨i, j, k⟩ := x
      show (i, j, k) ∈ (finsetOf (labelSet w R) ×ˢ finsetOf (labelSet w R)).image _ ↔ _
      rw [Finset.mem_image]
      constructor
      · rintro ⟨⟨i', j'⟩, hij, he⟩
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        rw [Finset.mem_product] at hij
        exact ⟨(mem_labelSet_iff h R _).1 ((mem_finsetOf (hfinL w h)).1 hij.1),
          (mem_labelSet_iff h R _).1 ((mem_finsetOf (hfinL w h)).1 hij.2), rfl⟩
      · rintro ⟨hi, hj, hk⟩
        refine ⟨(i, j), Finset.mem_product.2 ⟨(mem_finsetOf (hfinL w h)).2 ((mem_labelSet_iff h R i).2 hi),
          (mem_finsetOf (hfinL w h)).2 ((mem_labelSet_iff h R j).2 hj)⟩, ?_⟩
        simp only [Prod.mk.injEq, true_and]
        exact hk)
    r.cond
  have hcoord : ∀ (a : VName) (k : Fin 2), Measurable fun w : Datum => namedPoint w a k :=
    fun a k => (Continuous.measurable (by fun_prop : Continuous fun y : Plane => y k)).comp
      (measurable_namedPoint a)
  have m7 := measurableSet_valid_finset_eq (A := fun w => (patchRecord n R w).bins)
    (T := fun x w => NamesTest R x.1 w ∧ ⌊(2 : ℝ) ^ n * namedPoint w x.1 0⌋ = x.2.1 ∧
      ⌊(2 : ℝ) ^ n * namedPoint w x.1 1⌋ = x.2.2)
    (fun x => (measurable_namesTest R x.1).and
      ((((hcoord x.1 0).const_mul _).floor.eq_const _).and
        (((hcoord x.1 1).const_mul _).floor.eq_const _)))
    (fun w h x => by
      obtain ⟨a, b, c⟩ := x
      show (a, b, c) ∈ (recordNames w R).image _ ↔ _
      rw [Finset.mem_image]
      constructor
      · rintro ⟨a', ha', he⟩
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact ⟨(mem_recordNames_iff h R _).1 ha', rfl, rfl⟩
      · rintro ⟨ha, hb₀, hb₁⟩
        refine ⟨a, (mem_recordNames_iff h R a).2 ha, ?_⟩
        simp only [Prod.mk.injEq, true_and]
        exact ⟨hb₀, hb₁⟩)
    r.bins
  have e : {w | UnitMeshValid w ∧ patchRecord n R w = r} =
      {w | UnitMeshValid w ∧ (patchRecord n R w).labels = r.labels} ∩
      {w | UnitMeshValid w ∧ (patchRecord n R w).tiles = r.tiles} ∩
      {w | UnitMeshValid w ∧ (patchRecord n R w).fans = r.fans} ∩
      {w | UnitMeshValid w ∧ (patchRecord n R w).names = r.names} ∩
      {w | UnitMeshValid w ∧ (patchRecord n R w).same = r.same} ∩
      {w | UnitMeshValid w ∧ (patchRecord n R w).cond = r.cond} ∩
      {w | UnitMeshValid w ∧ (patchRecord n R w).bins = r.bins} := by
    ext w
    simp only [mem_inter_iff, mem_ofPred_eq, patchRecord_eq_iff (r := patchRecord n R w)]
    constructor
    · rintro ⟨hv, h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨⟨⟨⟨⟨⟨⟨hv, h1⟩, hv, h2⟩, hv, h3⟩, hv, h4⟩, hv, h5⟩, hv, h6⟩, hv, h7⟩
    · rintro ⟨⟨⟨⟨⟨⟨⟨hv, h1⟩, -, h2⟩, -, h3⟩, -, h4⟩, -, h5⟩, -, h6⟩, -, h7⟩
      exact ⟨hv, h1, h2, h3, h4, h5, h6, h7⟩
  rw [e]
  exact m1.inter m2 |>.inter m3 |>.inter m4 |>.inter m5 |>.inter m6 |>.inter m7

/-- **The classes of the records are Borel sets of data**: for every stage `n` and every value `c`,
`{w | record n w = c}` is a measurable set. -/
theorem measurableSet_record_eq (n : ℕ) (c : Option (Fin n → PatchRecord)) :
    MeasurableSet {w : Datum | record n w = c} := by
  rcases c with _ | f
  · have e : {w : Datum | record n w = none} = {w | UnitMeshValid w}ᶜ := by
      ext w
      simp only [mem_ofPred_eq, mem_compl_iff]
      exact record_eq_none_iff
    rw [e]
    exact measurableSet_unitMeshValid.compl
  · have e : {w : Datum | record n w = some f} = {w | UnitMeshValid w} ∩
        ⋂ R : Fin n, {w | UnitMeshValid w ∧ patchRecord n ((R : ℕ) + 1) w = f R} := by
      ext w
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
      constructor
      · intro h
        have hv : UnitMeshValid w := by
          by_contra hv
          rw [record_of_not_valid hv] at h
          cases h
        rw [record_of_valid hv] at h
        exact ⟨hv, fun R => ⟨hv, congrFun (Option.some.inj h) R⟩⟩
      · rintro ⟨hv, h⟩
        rw [record_of_valid hv]
        exact congrArg some (funext fun R => (h R).2)
    rw [e]
    exact measurableSet_unitMeshValid.inter
      (MeasurableSet.iInter fun R => measurableSet_valid_patchRecord_eq n _ (f R))

end MatedCRT.ZeroConePolygonal
