import MatedCRT.FirstPass.Derived.ZeroConePolygonalBorelValid
import MatedCRT.FirstPass.Derived.ZeroConePolygonalFan

/-!
# Borel tests on the sites, the Voronoi tiles, the incident labels and the owners

The Borel measurability of the polygonal cell configuration of a unit-mesh datum `w = (η, m)`, in the
topology on cell configurations of Gwynne–Miller–Sheffield (arXiv:1807.07515v3, (1.14)–(1.15),
p. 15), goes through countably many Borel tests on the data recorded from a patch: the sites, the
Voronoi tiles, the labels of the old cells meeting a tile and the owner of a tile. This file proves
that these tests are Borel functions of the datum, for the compact-open Borel `σ`-algebra on the
curves and the product of the discrete `σ`-algebras on the edge counts. This measurability argument
is ours: it is not part of the printed proofs.

* The sites are the points `η(j - 1 + k 2^{-n})`, `k ≤ 2ⁿ`, at the dyadic level `n` of the old cell
  `K_j`, which is a Borel function of the datum (`measurable_dyadicLevel`). A quantifier over the
  sites is therefore a countable quantifier over `(j, n, k)` (`measurable_forall_mem_sites`,
  `measurable_exists_mem_sites`, `measurable_mem_sites`).
* Membership of a point in a tile `Q_p`, or in a facet `Q_p ∩ Q_q`, compares its distances to `p`,
  `q` and to every site (`measurable_mem_facet`).
* An existential statement over a compact parameter set, about points in facets, is tested on a
  countable dense set of parameters with a slack `1/(n + 1)` in the comparisons, which is
  compensated by the `1`-Lipschitz dependence of the distances and recovered in the limit by
  compactness (`measurable_exists_mem_of_approx`, `measurable_exists_mem_facets`). This gives the
  incident labels (`K_j` meets `Q_p` iff some time of `[j - 1, j]` is mapped into `Q_p`,
  `measurable_mem_labels`), the meeting of a facet with a ball and the nontriviality of a facet
  (`measurable_isFanPair`).
* The vertices of a tile are the points on two facets with further distinct sites
  (`mem_tileVertices_iff_isBisectorVertex`, `measurable_isBisectorVertex`).
* The weights `e_j` are Borel (`measurable_weight`), hence so is the owner of a tile, the incident
  label of least `(e_j, j)` (`measurableSet_valid_owner_eq`).
-/

set_option autoImplicit false

open MeasureTheory Set Metric Filter Topology

noncomputable section

namespace MatedCRT.ZeroConePolygonal

open ReflectedGMS

local notation "Datum" => C(ℝ, ℂ) × (ℤ → ℤ → ℕ)

/-! ### The sites -/

/-- The dyadic level of the old cell `K_j` of a datum. -/
def siteLevel (w : Datum) (j : ℤ) : ℕ := dyadicLevel (curvePlane w) (scaleFun (unitCell w) w.2) j

theorem measurable_siteLevel (j : ℤ) : Measurable fun w : Datum => siteLevel w j :=
  measurable_dyadicLevel j

/-- The sites of a datum are the points of the curve at the dyadic times of the selected levels. -/
theorem mem_sites_iff_siteLevel {w : Datum} {y : Plane} :
    y ∈ (polygonalInputOf w).V ↔
      ∃ j : ℤ, ∃ k ≤ 2 ^ siteLevel w j, curvePlane w (dyadicPoint j (siteLevel w j) k) = y := by
  simp only [polygonalInputOf, dyadicSites, cellSites, mem_iUnion, mem_image, mem_ofPred_eq,
    siteLevel]

theorem measurable_exists_siteIndex {P : Datum → ℤ → ℕ → ℕ → Prop}
    (hP : ∀ j n k, Measurable fun w => P w j n k) :
    Measurable fun w => ∃ j : ℤ, ∃ k ≤ 2 ^ siteLevel w j, P w j (siteLevel w j) k := by
  have e : (fun w => ∃ j : ℤ, ∃ k ≤ 2 ^ siteLevel w j, P w j (siteLevel w j) k) =
      fun w => ∃ j : ℤ, ∃ n : ℕ, ∃ k : ℕ, siteLevel w j = n ∧ k ≤ 2 ^ n ∧ P w j n k :=
    funext fun _ => propext ⟨fun ⟨j, k, hk, h⟩ => ⟨j, _, k, rfl, hk, h⟩, by
      rintro ⟨j, n, k, rfl, hk, h⟩
      exact ⟨j, k, hk, h⟩⟩
  rw [e]
  exact Measurable.exists fun j => Measurable.exists fun n => Measurable.exists fun k =>
    ((measurable_siteLevel j).eq_const n).and (measurable_const.and (hP j n k))

theorem measurable_forall_siteIndex {P : Datum → ℤ → ℕ → ℕ → Prop}
    (hP : ∀ j n k, Measurable fun w => P w j n k) :
    Measurable fun w => ∀ j : ℤ, ∀ k ≤ 2 ^ siteLevel w j, P w j (siteLevel w j) k := by
  have e : (fun w => ∀ j : ℤ, ∀ k ≤ 2 ^ siteLevel w j, P w j (siteLevel w j) k) =
      fun w => ∀ j : ℤ, ∀ n : ℕ, ∀ k : ℕ, siteLevel w j = n → k ≤ 2 ^ n → P w j n k :=
    funext fun _ => propext ⟨fun h j n k hn hk => by
      subst hn
      exact h j k hk, fun h j k hk => h j _ k rfl hk⟩
  rw [e]
  exact Measurable.forall fun j => Measurable.forall fun n => Measurable.forall fun k =>
    ((measurable_siteLevel j).eq_const n).imp (measurable_const.imp (hP j n k))

/-- **A quantifier over the sites is Borel** when the statement at each point of the curve is. -/
theorem measurable_forall_mem_sites {S : Datum → Plane → Prop}
    (hS : ∀ t : ℝ, Measurable fun w => S w (curvePlane w t)) :
    Measurable fun w => ∀ q ∈ (polygonalInputOf w).V, S w q := by
  have e : (fun w => ∀ q ∈ (polygonalInputOf w).V, S w q) = fun w =>
      ∀ j : ℤ, ∀ k ≤ 2 ^ siteLevel w j, S w (curvePlane w (dyadicPoint j (siteLevel w j) k)) :=
    funext fun _ => propext ⟨fun h j k hk => h _ (mem_sites_iff_siteLevel.2 ⟨j, k, hk, rfl⟩), by
      intro h q hq
      obtain ⟨j, k, hk, rfl⟩ := mem_sites_iff_siteLevel.1 hq
      exact h j k hk⟩
  rw [e]
  exact measurable_forall_siteIndex (P := fun w j n k => S w (curvePlane w (dyadicPoint j n k)))
    fun j n k => hS (dyadicPoint j n k)

theorem measurable_exists_mem_sites {S : Datum → Plane → Prop}
    (hS : ∀ t : ℝ, Measurable fun w => S w (curvePlane w t)) :
    Measurable fun w => ∃ q ∈ (polygonalInputOf w).V, S w q := by
  have e : (fun w => ∃ q ∈ (polygonalInputOf w).V, S w q) = fun w =>
      ∃ j : ℤ, ∃ k ≤ 2 ^ siteLevel w j, S w (curvePlane w (dyadicPoint j (siteLevel w j) k)) :=
    funext fun _ => propext ⟨by
      rintro ⟨q, hq, h⟩
      obtain ⟨j, k, hk, rfl⟩ := mem_sites_iff_siteLevel.1 hq
      exact ⟨j, k, hk, h⟩, fun ⟨j, k, hk, h⟩ => ⟨_, mem_sites_iff_siteLevel.2 ⟨j, k, hk, rfl⟩, h⟩⟩
  rw [e]
  exact measurable_exists_siteIndex (P := fun w j n k => S w (curvePlane w (dyadicPoint j n k)))
    fun j n k => hS (dyadicPoint j n k)

theorem measurable_ne_fun {f g : Datum → Plane} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun w => f w ≠ g w :=
  (measurableSet_setOfPred.1 (measurableSet_eq_fun hf hg)).not

/-- **Membership in the site set is Borel.** -/
theorem measurable_mem_sites {y : Datum → Plane} (hy : Measurable y) :
    Measurable fun w => y w ∈ (polygonalInputOf w).V := by
  have e : (fun w => y w ∈ (polygonalInputOf w).V) =
      fun w => ∃ q ∈ (polygonalInputOf w).V, q = y w :=
    funext fun _ => propext ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, hq, he⟩ => he ▸ hq⟩
  rw [e]
  exact measurable_exists_mem_sites fun t =>
    measurableSet_setOfPred.1 (measurableSet_eq_fun (measurable_curvePlane_apply t) hy)

/-! ### Facets with a slack -/

/-- The facet `Q_p ∩ Q_q` enlarged by the slack `ε` in every comparison with a site. -/
def facetSlack (V : Set Plane) (p q : Plane) (ε : ℝ) : Set Plane :=
  {y | ∀ q' ∈ V, dist y p ≤ dist y q' + ε ∧ dist y q ≤ dist y q' + ε}

theorem mem_facet_iff_mem_facetSlack {V : Set Plane} {p q y : Plane} :
    y ∈ facet V p q ↔ y ∈ facetSlack V p q 0 := by
  constructor
  · intro h q' hq'
    simp only [add_zero]
    exact ⟨h.1 q' hq', h.2 q' hq'⟩
  · intro h
    refine ⟨fun q' hq' => ?_, fun q' hq' => ?_⟩
    · simpa using (h q' hq').1
    · simpa using (h q' hq').2

theorem mem_facetSlack_of_dist_le {V : Set Plane} {p q y z : Plane} {ε : ℝ}
    (hy : y ∈ facet V p q) (hz : dist z y ≤ ε / 2) : z ∈ facetSlack V p q ε := by
  intro q' hq'
  have h1 := dist_triangle z y p
  have h2 := dist_triangle z y q
  have h3 := dist_triangle y z q'
  have h4 : dist y p ≤ dist y q' := hy.1 q' hq'
  have h5 : dist y q ≤ dist y q' := hy.2 q' hq'
  rw [dist_comm y z] at h3
  constructor <;> linarith

theorem mem_facet_of_tendsto {V : Set Plane} {p q x : Plane} {u : ℕ → Plane} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hu : Tendsto u atTop (𝓝 x))
    (h : ∀ k, u k ∈ facetSlack V p q (1 / ((φ k : ℝ) + 1))) : x ∈ facet V p q := by
  have hε : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have key : ∀ c q' : Plane, (∀ k, dist (u k) c ≤ dist (u k) q' + 1 / ((φ k : ℝ) + 1)) →
      dist x c ≤ dist x q' := by
    intro c q' hc
    have := le_of_tendsto_of_tendsto' (hu.dist tendsto_const_nhds)
      ((hu.dist tendsto_const_nhds).add hε) hc
    simpa using this
  exact ⟨fun q' hq' => key p q' fun k => (h k q' hq').1,
    fun q' hq' => key q q' fun k => (h k q' hq').2⟩

theorem measurable_mem_facetSlack {y p q : Datum → Plane} (hy : Measurable y) (hp : Measurable p)
    (hq : Measurable q) (ε : ℝ) :
    Measurable fun w => y w ∈ facetSlack (polygonalInputOf w).V (p w) (q w) ε :=
  measurable_forall_mem_sites (S := fun w q' => dist (y w) (p w) ≤ dist (y w) q' + ε ∧
      dist (y w) (q w) ≤ dist (y w) q' + ε) fun t =>
    (measurableSet_setOfPred.1 (measurableSet_le (hy.dist hp)
      ((hy.dist (measurable_curvePlane_apply t)).add_const ε))).and
    (measurableSet_setOfPred.1 (measurableSet_le (hy.dist hq)
      ((hy.dist (measurable_curvePlane_apply t)).add_const ε)))

/-- **Membership in a facet (or a tile, `q = p`) is Borel.** -/
theorem measurable_mem_facet {y p q : Datum → Plane} (hy : Measurable y) (hp : Measurable p)
    (hq : Measurable q) :
    Measurable fun w => y w ∈ facet (polygonalInputOf w).V (p w) (q w) := by
  have e : (fun w => y w ∈ facet (polygonalInputOf w).V (p w) (q w)) =
      fun w => y w ∈ facetSlack (polygonalInputOf w).V (p w) (q w) 0 :=
    funext fun _ => propext mem_facet_iff_mem_facetSlack
  rw [e]
  exact measurable_mem_facetSlack hy hp hq 0

/-! ### Existence over a compact parameter set -/

/-- **Existence over a compact set, tested on a countable dense set with a slack**: if the
statement `P w x` implies, for every slack index `n`, the statement `Q n w y` for all `y` near `x`,
and the statements `Q (φ k) w (u k)` along a convergent sequence `u k → x` imply `P w x`, then
`∃ x ∈ K, P w x` is Borel as soon as each `Q n w x` is. -/
theorem measurable_exists_mem_of_approx {α X : Type*} [MeasurableSpace α] [PseudoMetricSpace X]
    [SecondCountableTopology X] {K : Set X} (hK : IsCompact K) {P : α → X → Prop}
    {Q : ℕ → α → X → Prop} (hQ : ∀ n x, Measurable fun w => Q n w x)
    (hPQ : ∀ w x, x ∈ K → P w x → ∀ n, ∀ᶠ y in 𝓝 x, Q n w y)
    (hQP : ∀ w x (u : ℕ → X) (φ : ℕ → ℕ), StrictMono φ → Tendsto u atTop (𝓝 x) →
      (∀ k, Q (φ k) w (u k)) → P w x) :
    Measurable fun w => ∃ x ∈ K, P w x := by
  obtain ⟨D, hDc, hDK, hKD⟩ := TopologicalSpace.exists_countable_dense_subset K
  have e : (fun w => ∃ x ∈ K, P w x) = fun w => ∀ n, ∃ d : D, Q n w d := by
    funext w
    apply propext
    constructor
    · rintro ⟨x, hxK, hPx⟩ n
      obtain ⟨d, hdU, hdD⟩ := mem_closure_iff_nhds.1 (hKD hxK) _ (hPQ w x hxK hPx n)
      exact ⟨⟨d, hdD⟩, hdU⟩
    · intro h
      choose d hd using h
      obtain ⟨x, hxK, φ, hφ, hlim⟩ := hK.tendsto_subseq fun n => hDK (d n).2
      exact ⟨x, hxK, hQP w x (fun k => (d (φ k) : X)) φ hφ hlim fun k => hd (φ k)⟩
  rw [e]
  have _hD : Countable D := hDc.to_subtype
  exact Measurable.forall fun n => Measurable.exists fun d => hQ n d

/-- **Existence of parameters mapped into facets.** For a compact parameter set `K`, maps `F i w`
continuous in the parameter and Borel in the datum, Borel points `p i, q i` and a function `g`
continuous in the parameter and Borel in the datum, the existence of a parameter `x ∈ K` with every
`F i w x` in the facet `Q_{p i} ∩ Q_{q i}` and `g w x ≤ 0` is Borel. -/
theorem measurable_exists_mem_facets {X ι : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [Finite ι] {K : Set X} (hK : IsCompact K) {F : ι → Datum → X → Plane}
    (hFc : ∀ i w, Continuous (F i w)) (hFm : ∀ i x, Measurable fun w => F i w x)
    {p q : ι → Datum → Plane} (hp : ∀ i, Measurable (p i)) (hq : ∀ i, Measurable (q i))
    {g : Datum → X → ℝ} (hgc : ∀ w, Continuous (g w)) (hgm : ∀ x, Measurable fun w => g w x) :
    Measurable fun w => ∃ x ∈ K,
      (∀ i, F i w x ∈ facet (polygonalInputOf w).V (p i w) (q i w)) ∧ g w x ≤ 0 := by
  refine measurable_exists_mem_of_approx hK
    (Q := fun n w x => (∀ i, F i w x ∈ facetSlack (polygonalInputOf w).V (p i w) (q i w)
      (1 / ((n : ℝ) + 1))) ∧ g w x ≤ 1 / ((n : ℝ) + 1)) ?_ ?_ ?_
  · intro n x
    exact (Measurable.forall fun i =>
      measurable_mem_facetSlack (hFm i x) (hp i) (hq i) _).and
      (measurableSet_setOfPred.1 (measurableSet_le (hgm x) measurable_const))
  · rintro w x - ⟨hF, hg⟩ n
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h1 : ∀ᶠ y in 𝓝 x, ∀ i, dist (F i w y) (F i w x) ≤ 1 / ((n : ℝ) + 1) / 2 :=
      eventually_all.2 fun i =>
        (hFc i w).continuousAt.preimage_mem_nhds (Metric.closedBall_mem_nhds _ (half_pos hε))
    have h2 : ∀ᶠ y in 𝓝 x, g w y < 1 / ((n : ℝ) + 1) :=
      (hgc w).continuousAt.preimage_mem_nhds (Iio_mem_nhds (hg.trans_lt hε))
    filter_upwards [h1, h2] with y hy1 hy2
    exact ⟨fun i => mem_facetSlack_of_dist_le (hF i) (hy1 i), hy2.le⟩
  · intro w x u φ hφ hu hQ
    refine ⟨fun i => mem_facet_of_tendsto hφ (((hFc i w).tendsto x).comp hu)
      fun k => (hQ k).1 i, ?_⟩
    exact le_of_tendsto_of_tendsto' (((hgc w).tendsto x).comp hu)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop) fun k => (hQ k).2

/-! ### Incident labels, facets meeting balls, fan pairs -/

/-- **The incident labels of a tile are Borel**: the old cell `K_j` meets the tile `Q_p` iff some
time of `[j - 1, j]` is mapped into `Q_p`. -/
theorem measurable_mem_labels {p : Datum → Plane} (hp : Measurable p) (j : ℤ) :
    Measurable fun w => j ∈ (polygonalInputOf w).labels (p w) := by
  have e : (fun w => j ∈ (polygonalInputOf w).labels (p w)) = fun w =>
      ∃ s ∈ Icc ((j : ℝ) - 1) j,
        (∀ _ : Unit, curvePlane w s ∈ facet (polygonalInputOf w).V (p w) (p w)) ∧ (0 : ℝ) ≤ 0 := by
    funext w
    apply propext
    constructor
    · rintro ⟨y, hyK, hyt⟩
      obtain ⟨s, hs, rfl⟩ := mem_unitCell_iff.1 hyK
      exact ⟨s, hs, fun _ => ⟨hyt, hyt⟩, le_rfl⟩
    · rintro ⟨s, hs, hF, -⟩
      exact ⟨curvePlane w s, mem_unitCell_iff.2 ⟨s, hs, rfl⟩, (hF ()).1⟩
  rw [e]
  exact measurable_exists_mem_facets (ι := Unit) (K := Icc ((j : ℝ) - 1) j) isCompact_Icc
    (F := fun _ w s => curvePlane w s) (fun _ w => continuous_curvePlane w)
    (fun _ s => measurable_curvePlane_apply s) (p := fun _ => p) (q := fun _ => p) (fun _ => hp)
    (fun _ => hp) (g := fun _ _ => 0) (fun _ => continuous_const) (fun _ => measurable_const)

/-- Meeting a closed ball is Borel for a facet (or a tile, `q = p`). -/
theorem measurable_facet_inter_closedBall_nonempty {p q c : Datum → Plane} (hp : Measurable p)
    (hq : Measurable q) (hc : Measurable c) (R : ℝ) :
    Measurable fun w => (facet (polygonalInputOf w).V (p w) (q w) ∩ closedBall (c w) R).Nonempty := by
  have e : (fun w => (facet (polygonalInputOf w).V (p w) (q w) ∩ closedBall (c w) R).Nonempty) =
      fun w => ∃ u ∈ closedBall (0 : Plane) R,
        (∀ _ : Unit, c w + u ∈ facet (polygonalInputOf w).V (p w) (q w)) ∧ (0 : ℝ) ≤ 0 := by
    funext w
    apply propext
    constructor
    · rintro ⟨y, hy, hyc⟩
      refine ⟨y - c w, ?_, fun _ => by simpa using hy, le_rfl⟩
      rw [mem_closedBall_zero_iff, ← mem_closedBall_iff_norm]
      exact hyc
    · rintro ⟨u, hu, hF, -⟩
      refine ⟨c w + u, hF (), ?_⟩
      rw [mem_closedBall_iff_norm, add_sub_cancel_left]
      exact mem_closedBall_zero_iff.1 hu
  rw [e]
  exact measurable_exists_mem_facets (ι := Unit) (isCompact_closedBall (0 : Plane) R)
    (F := fun _ w u => c w + u) (fun _ _ => continuous_const.add continuous_id)
    (fun _ u => hc.add_const u) (p := fun _ => p) (q := fun _ => q) (fun _ => hp) (fun _ => hq)
    (g := fun _ _ => 0) (fun _ => continuous_const) (fun _ => measurable_const)

/-- **The nontriviality of a facet is Borel**: a facet has two distinct points iff, for some
integers `m, M`, it has two points within `M` of `p` at distance at least `1/(m + 1)`. -/
theorem measurable_facet_nontrivial {p q : Datum → Plane} (hp : Measurable p) (hq : Measurable q) :
    Measurable fun w => (facet (polygonalInputOf w).V (p w) (q w)).Nontrivial := by
  have e : (fun w => (facet (polygonalInputOf w).V (p w) (q w)).Nontrivial) = fun w =>
      ∃ m : ℕ, ∃ M : ℕ, ∃ u ∈ closedBall (0 : Plane) M ×ˢ closedBall (0 : Plane) M,
        (∀ i : Bool, p w + (bif i then u.2 else u.1) ∈ facet (polygonalInputOf w).V (p w) (q w)) ∧
          1 / ((m : ℝ) + 1) - dist u.1 u.2 ≤ 0 := by
    funext w
    apply propext
    constructor
    · rintro ⟨x, hx, y, hy, hxy⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (dist_pos.2 hxy)
      obtain ⟨M, hM⟩ := exists_nat_ge (max (dist x (p w)) (dist y (p w)))
      refine ⟨m, M, (x - p w, y - p w), ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, ← dist_eq_norm]
        exact (le_max_left _ _).trans hM
      · rw [mem_closedBall_zero_iff, ← dist_eq_norm]
        exact (le_max_right _ _).trans hM
      · intro i
        cases i
        · simpa using hx
        · simpa using hy
      · simp only [dist_sub_right]
        linarith
    · rintro ⟨m, M, u, -, hF, hd⟩
      refine ⟨p w + u.1, by simpa using hF false, p w + u.2, by simpa using hF true, ?_⟩
      intro h
      have h1 : dist u.1 u.2 = 0 := by rw [← dist_add_left (p w), h, dist_self]
      have h2 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
  have key : ∀ m M : ℕ, Measurable fun w : Datum =>
      ∃ u ∈ closedBall (0 : Plane) M ×ˢ closedBall (0 : Plane) M,
        (∀ i : Bool, p w + (bif i then u.2 else u.1) ∈ facet (polygonalInputOf w).V (p w) (q w)) ∧
          1 / ((m : ℝ) + 1) - dist u.1 u.2 ≤ 0 := by
    intro m M
    have hFc : ∀ (i : Bool) (w : Datum), Continuous fun u : Plane × Plane =>
        p w + bif i then u.2 else u.1 := by
      intro i w
      cases i
      · exact continuous_const.add continuous_fst
      · exact continuous_const.add continuous_snd
    exact measurable_exists_mem_facets (ι := Bool)
      (K := closedBall (0 : Plane) M ×ˢ closedBall (0 : Plane) M)
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
      (F := fun i w u => p w + bif i then u.2 else u.1) hFc
      (fun _ _ => hp.add_const _) (p := fun _ => p) (q := fun _ => q) (fun _ => hp) (fun _ => hq)
      (g := fun _ u => 1 / ((m : ℝ) + 1) - dist u.1 u.2)
      (fun _ => continuous_const.sub (continuous_fst.dist continuous_snd)) (fun _ => measurable_const)
  rw [e]
  exact Measurable.exists fun m => Measurable.exists fun M => key m M

/-- **Being a pair of sites with a nondegenerate facet is Borel.** -/
theorem measurable_isFanPair {p q : Datum → Plane} (hp : Measurable p) (hq : Measurable q) :
    Measurable fun w => IsFanPair (polygonalInputOf w).V (p w) (q w) :=
  (measurable_mem_sites hp).and ((measurable_mem_sites hq).and
    ((measurable_ne_fun hp hq).and (measurable_facet_nontrivial hp hq)))

/-! ### Vertices as intersections of bisector lines -/

/-- **The bisector test for a vertex** of the tile of `p`: `v` lies on the facets of `p` with two
further distinct sites. -/
def IsBisectorVertex (V : Set Plane) (p v : Plane) : Prop :=
  ∃ q₁ ∈ V, ∃ q₂ ∈ V, q₁ ≠ p ∧ q₂ ≠ p ∧ q₁ ≠ q₂ ∧ v ∈ facet V p q₁ ∧ v ∈ facet V p q₂

/-- **The vertices of a tile are the points on two of its facets.** -/
theorem mem_tileVertices_iff_isBisectorVertex {V : Set Plane} {r : Plane → ℝ}
    (hV : IsSiteSystem V r) {p v : Plane} (hp : p ∈ V) :
    v ∈ tileVertices V p ↔ IsBisectorVertex V p v := by
  constructor
  · intro hv
    obtain ⟨q₁, hq₁, q₂, hq₂, hcr, hb₁, hb₂⟩ := hV.exists_pair_of_mem_tileVertices hv
    have hvt := tileVertices_subset_tile V p hv
    have h₁ : q₁ ≠ p := fun h => hcr (by rw [h]; simp [cross])
    have h₂ : q₂ ≠ p := fun h => hcr (by rw [h]; simp [cross])
    have h₁₂ : q₁ ≠ q₂ := fun h => hcr (by rw [h]; simp only [cross]; ring)
    exact ⟨q₁, hq₁.1, q₂, hq₂.1, h₁, h₂, h₁₂,
      (mem_facet_iff hp hq₁.1).2 ⟨hvt, bisector_eq_zero_iff.1 hb₁⟩,
      (mem_facet_iff hp hq₂.1).2 ⟨hvt, bisector_eq_zero_iff.1 hb₂⟩⟩
  · rintro ⟨q₁, hq₁, q₂, hq₂, h₁, h₂, h₁₂, hv₁, hv₂⟩
    exact mem_tileVertices_of_mem_facet_inter hp hq₁ hq₂ h₁ h₂ h₁₂ hv₁ hv₂

/-- The extreme points of a facet are its points passing the bisector test. -/
theorem mem_extremePoints_facet_iff {V : Set Plane} {r : Plane → ℝ} (hV : IsSiteSystem V r)
    {p q v : Plane} (hp : p ∈ V) (hq : q ∈ V) :
    v ∈ (facet V p q).extremePoints ℝ ↔ v ∈ facet V p q ∧ IsBisectorVertex V p v := by
  rw [extremePoints_facet hp hq, mem_inter_iff, mem_tileVertices_iff_isBisectorVertex hV hp]

/-- **The bisector test is Borel.** -/
theorem measurable_isBisectorVertex {p v : Datum → Plane} (hp : Measurable p) (hv : Measurable v) :
    Measurable fun w => IsBisectorVertex (polygonalInputOf w).V (p w) (v w) :=
  measurable_exists_mem_sites (S := fun w q₁ => ∃ q₂ ∈ (polygonalInputOf w).V, q₁ ≠ p w ∧
      q₂ ≠ p w ∧ q₁ ≠ q₂ ∧ v w ∈ facet (polygonalInputOf w).V (p w) q₁ ∧
        v w ∈ facet (polygonalInputOf w).V (p w) q₂) fun t₁ =>
    measurable_exists_mem_sites (S := fun w q₂ => curvePlane w t₁ ≠ p w ∧ q₂ ≠ p w ∧
        curvePlane w t₁ ≠ q₂ ∧ v w ∈ facet (polygonalInputOf w).V (p w) (curvePlane w t₁) ∧
          v w ∈ facet (polygonalInputOf w).V (p w) q₂) fun t₂ =>
      (measurable_ne_fun (measurable_curvePlane_apply t₁) hp).and
        ((measurable_ne_fun (measurable_curvePlane_apply t₂) hp).and
          ((measurable_ne_fun (measurable_curvePlane_apply t₁) (measurable_curvePlane_apply t₂)).and
            ((measurable_mem_facet hv hp (measurable_curvePlane_apply t₁)).and
              (measurable_mem_facet hv hp (measurable_curvePlane_apply t₂)))))

/-! ### The weights and the owners -/

/-- The sum `∑_{i : m_ij > 0} (m_ij + m_ij⁻¹)` of the weight `e_j` is a Borel function of the
counts: it is a finite sum over the labels `|i| ≤ N` for the least bound `N` of the positive counts,
and `0` when there is no such bound. -/
theorem measurable_finsum_counts (j : ℤ) :
    Measurable fun w : Datum =>
      ∑ᶠ i ∈ {i : ℤ | 0 < w.2 i j}, ((w.2 i j : ℝ) + ((w.2 i j : ℝ))⁻¹) := by
  have hc : ∀ i : ℤ, Measurable fun w : Datum => w.2 i j := fun i =>
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)
  have hpos : ∀ i : ℤ, Measurable fun w : Datum => 0 < w.2 i j := fun i =>
    (measurable_from_nat (f := fun k : ℕ => 0 < k)).comp (hc i)
  have hfm : ∀ i : ℤ, Measurable fun w : Datum => (w.2 i j : ℝ) + ((w.2 i j : ℝ))⁻¹ := fun i =>
    (measurable_from_nat (f := fun k : ℕ => (k : ℝ) + (k : ℝ)⁻¹)).comp (hc i)
  have hBm : ∀ N : ℕ, MeasurableSet {w : Datum | ∀ i : ℤ, 0 < w.2 i j → -(N : ℤ) ≤ i ∧ i ≤ N} :=
    fun N => (Measurable.forall fun i => (hpos i).imp measurable_const).setOf
  -- the summand vanishes off the positive counts
  have hsupp : ∀ (w : Datum) (i : ℤ), (w.2 i j : ℝ) + ((w.2 i j : ℝ))⁻¹ ≠ 0 → 0 < w.2 i j := by
    intro w i hi
    by_contra h0
    have h00 : w.2 i j = 0 := by omega
    exact hi (by simp [h00])
  refine measurable_of_tendsto_metrizable (f := fun (N : ℕ) =>
      {w : Datum | ∀ i : ℤ, 0 < w.2 i j → -(N : ℤ) ≤ i ∧ i ≤ N}.indicator
        fun w => ∑ i ∈ Finset.Icc (-(N : ℤ)) N, ((w.2 i j : ℝ) + ((w.2 i j : ℝ))⁻¹))
    (fun N => (Finset.measurable_sum _ fun i _ => hfm i).indicator (hBm N)) ?_
  rw [tendsto_pi_nhds]
  intro w
  by_cases hfin : ∃ N : ℕ, ∀ i : ℤ, 0 < w.2 i j → -(N : ℤ) ≤ i ∧ i ≤ N
  · obtain ⟨N₀, hN₀⟩ := hfin
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hNw : ∀ i : ℤ, 0 < w.2 i j → -(N : ℤ) ≤ i ∧ i ≤ N := fun i hi => by
      have := hN₀ i hi
      omega
    rw [Set.indicator_of_mem (show w ∈ {w : Datum | ∀ i : ℤ, 0 < w.2 i j → -(N : ℤ) ≤ i ∧ i ≤ N}
      from hNw)]
    have h1 : Function.support (fun i => (w.2 i j : ℝ) + ((w.2 i j : ℝ))⁻¹) ⊆ {i : ℤ | 0 < w.2 i j} :=
      fun i hi => hsupp w i hi
    have h2 : Function.support (fun i => (w.2 i j : ℝ) + ((w.2 i j : ℝ))⁻¹) ⊆
        ↑(Finset.Icc (-(N : ℤ)) N) := fun i hi => by
      rw [Finset.coe_Icc]
      exact hNw i (hsupp w i hi)
    have key : ∑ᶠ i ∈ {i : ℤ | 0 < w.2 i j}, ((w.2 i j : ℝ) + ((w.2 i j : ℝ))⁻¹) =
        ∑ i ∈ Finset.Icc (-(N : ℤ)) N, ((w.2 i j : ℝ) + ((w.2 i j : ℝ))⁻¹) := by
      rw [finsum_mem_def, Set.indicator_eq_self.2 h1, finsum_eq_sum_of_support_subset _ h2]
    exact key
  · have hzero : ∀ N : ℕ, Set.indicator {w : Datum | ∀ i : ℤ, 0 < w.2 i j → -(N : ℤ) ≤ i ∧ i ≤ N}
        (fun w => ∑ i ∈ Finset.Icc (-(N : ℤ)) N, ((w.2 i j : ℝ) + ((w.2 i j : ℝ))⁻¹)) w = 0 :=
      fun N => Set.indicator_of_notMem
        (fun h : w ∈ {w : Datum | ∀ i : ℤ, 0 < w.2 i j → -(N : ℤ) ≤ i ∧ i ≤ N} => hfin ⟨N, h⟩) _
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun N => (?_ : _ = (0 : ℝ)).trans
      (hzero N).symm)
    refine finsum_mem_eq_zero_of_infinite ?_
    intro hfin'
    apply hfin
    have hsub : {i : ℤ | 0 < w.2 i j} ⊆ {i : ℤ | 0 < w.2 i j} ∩
        Function.support fun i => ((w.2 i j : ℝ) + ((w.2 i j : ℝ))⁻¹) := fun i hi =>
      ⟨hi, by
        have h0 : (0 : ℝ) < w.2 i j := by exact_mod_cast hi
        exact (add_pos h0 (inv_pos.2 h0)).ne'⟩
    obtain ⟨N, hN⟩ := ((hfin'.subset hsub).image Int.natAbs).bddAbove
    refine ⟨N, fun i hi => ?_⟩
    have := hN (mem_image_of_mem Int.natAbs hi)
    omega

/-- **The weight `e_j` is a Borel function of the datum.** -/
theorem measurable_weight (j : ℤ) :
    Measurable fun w : Datum => weight (unitCell w) w.2 j :=
  (((measurable_diam_unitCell j).pow_const 2).div
    (measurable_volume_unitCell j).ennreal_toReal).mul (measurable_finsum_counts j)

/-- **Being the owner of a tile is Borel.** -/
theorem measurable_isOwner {p : Datum → Plane} (hp : Measurable p) (j : ℤ) :
    Measurable fun w => (polygonalInputOf w).IsOwner (p w) j := by
  have hlex : ∀ i : ℤ, Measurable fun w : Datum =>
      toLex ((polygonalInputOf w).e j, j) ≤ toLex ((polygonalInputOf w).e i, i) := by
    intro i
    have e : (fun w : Datum => toLex ((polygonalInputOf w).e j, j) ≤ toLex ((polygonalInputOf w).e i, i)) =
        fun w => weight (unitCell w) w.2 j < weight (unitCell w) w.2 i ∨
          weight (unitCell w) w.2 j = weight (unitCell w) w.2 i ∧ j ≤ i :=
      funext fun _ => propext Prod.Lex.toLex_le_toLex
    rw [e]
    exact (measurableSet_setOfPred.1 (measurableSet_lt (measurable_weight j) (measurable_weight i))).or
      ((measurableSet_setOfPred.1 (measurableSet_eq_fun (measurable_weight j)
        (measurable_weight i))).and measurable_const)
  exact (measurable_mem_labels hp j).and
    (Measurable.forall fun i => (measurable_mem_labels hp i).imp (hlex i))

/-- **The owner of a tile is Borel on the valid data**: the set of valid data for which the tile of
`p` is owned by `j` is Borel. -/
theorem measurableSet_valid_owner_eq {p : Datum → Plane} (hp : Measurable p) (j : ℤ) :
    MeasurableSet {w | UnitMeshValid w ∧ (polygonalInputOf w).owner (p w) = j} := by
  have e : {w | UnitMeshValid w ∧ (polygonalInputOf w).owner (p w) = j} =
      {w | UnitMeshValid w ∧ (polygonalInputOf w).IsOwner (p w) j} := by
    ext w
    constructor
    · rintro ⟨hv, h⟩
      exact ⟨hv, h ▸ (isValid_polygonalInputOf hv).isOwner_owner (p w)⟩
    · rintro ⟨hv, h⟩
      exact ⟨hv, (isValid_polygonalInputOf hv).owner_eq h⟩
  rw [e]
  exact measurableSet_setOfPred.2
    ((measurableSet_setOfPred.1 measurableSet_unitMeshValid).and (measurable_isOwner hp j))

end MatedCRT.ZeroConePolygonal
