import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawCertBase
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawLocal
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawHelpers
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawPartition

/-!
# The capped-square cell at the origin and its uniform point are local with high probability

For the law clause of Gwynne–Miller–Sheffield (arXiv:1705.11161, Lemma A.4): the capped square at the origin, the
uniform point of it and the mass rooting there, seen in a ball, are functions of the field on a larger ball with high
probability. Here the capped square is the one of the area measure of the field, in the chain of squares of a
dyadic system, and the uniform point is given by coordinates `U ∈ [0, 1)²` in the square.

## Main definitions

* `ZeroConeLaw.sampleObs`: the mass rooting at the uniform point of the capped-square cell at the origin,
  restricted to `B_r(0)`.
* `ZeroConeLaw.sampleObsLoc`, `ZeroConeLaw.sampleObsSet`: its local version, computed from the restriction of the
  field to `B_{k+3}(0)` through the local area decoder, and the event on which the local version is the true one.

## Main statements

* `ZeroConeLaw.measurable_sampleObs`, `ZeroConeLaw.measurable_sampleObsLoc`,
  `ZeroConeLaw.measurableSet_sampleObsSet`: measurability.
* `ZeroConeLaw.cellAt_restrict_eq`: if the largest square of the chain of mass at most `m` for the restriction of a
  locally finite measure to `W` lies in `W`, it is the largest square of the chain for the measure.
* `ZeroConeLaw.sampleObs_eq_sampleObsLoc`: on the event, the observable is the local observable of the restriction.
* `ZeroConeLaw.eventually_mem_sampleObsSet`: at a point of the good set where the capped square exists and the mass
  radius at the uniform point is positive, the event holds for all large `k`.
* `ZeroConeLaw.tendsto_tvDist_map_sampleObs`: if the laws of the restrictions to every ball converge in total
  variation, so do the laws of the observable under the product with the uniform dyadic system and the uniform
  point.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace MatedCRT.ZeroConeLaw

open MatedCRTHarmonic MatedCRTHarmonic.MatedCRT
open ZeroConeRoot (DyCoord)
open LatticeProb.DyadicOffset (gridFloor dyadicSquares IsCompatible IsOffGrid squareAt cornerSquare mem_cornerSquare)
open LatticeProb.CappedSquare (IsCappedSquare)

/-! ### The observable and its local version -/

/-- **The mass rooting at the uniform point of the capped-square cell at the origin**, restricted to `B_r(0)`: the
cell of the area measure of the field in the chain of the dyadic system `x.2.1` at the origin, the point of the cell
with coordinates `x.2.2`, and the field rerooted there and rescaled by the mass radius. -/
def sampleObs (γ r : ℝ) (m : ℝ≥0∞) (x : Field × DyCoord × (ℝ × ℝ)) : LQGMetric.DistOn (ballOpen r) :=
  LQGMetric.restrictTo (ballOpen r)
    (massRoot γ x.1 (cellPoint (cellAt (ConeAreaCovariance.areaMap γ x.1) x.2.1 m 0) x.2.2))

/-- The space of a distribution on `B_{k+3}(0)`, a dyadic system and a point of the unit square. -/
abbrev SampleSpace (k : ℕ) : Type :=
  LQGMetric.DistOn (ballOpen ((k : ℝ) + 3)) × DyCoord × (ℝ × ℝ)

/-- The local version of the uniform point of the capped-square cell at the origin: the cell is computed from the
local area decoder of the distribution on `B_{k+3}(0)`. -/
def samplePt (γ : ℝ) (k : ℕ) (m : ℝ≥0∞) (y : SampleSpace k) : ℂ :=
  cellPoint (cellAt (localArea γ k y.1) y.2.1 m 0) y.2.2

/-- The local mass radius at the local uniform point. -/
def sampleRad (γ : ℝ) (k : ℕ) (m : ℝ≥0∞) (y : SampleSpace k) : ℝ :=
  ZeroConeRoot.massRadius (localArea γ k y.1) 1 (samplePt γ k m y)

/-- **The local version of the observable**: the change of coordinates of the extension of the distribution to the
plane, at the local uniform point and the local mass radius, restricted to `B_r(0)`. -/
def sampleObsLoc (γ r : ℝ) (m : ℝ≥0∞) (k : ℕ) (y : SampleSpace k) : LQGMetric.DistOn (ballOpen r) :=
  LQGMetric.restrictTo (ballOpen r)
    (lqgSimilarityAction γ (sampleRad γ k m y, samplePt γ k m y) (ballExtend k y.1))

/-- **The event on which the local observable is the observable**: the largest square of the chain of mass at most `m`
for the local area exists and lies in `B_{k+1}(0)` (as a square with `|a| + |b| + 2 ℓ < k + 1`), and the local mass
radius at the local point is positive with the pulled-back disc `B_{(r+1) ρ}` about the point inside `B_{k+1}(0)`. -/
def sampleObsSet (γ r : ℝ) (m : ℝ≥0∞) (k : ℕ) : Set (SampleSpace k) :=
  {y | (∃ j : ℤ, chainMassAt (localArea γ k y.1) y.2.1 j 0 ≤ m ∧
      |gridFloor y.2.1.1 y.2.1.2.1 j 0| + |gridFloor y.2.1.1 y.2.1.2.2 j 0| +
        2 * (2 : ℝ) ^ (y.2.1.1 + (j : ℝ)) < (k : ℝ) + 1 ∧
      ∀ j' : ℤ, chainMassAt (localArea γ k y.1) y.2.1 j' 0 ≤ m → j' ≤ j) ∧
    0 < sampleRad γ k m y ∧
    ‖samplePt γ k m y‖ + (r + 1) * sampleRad γ k m y < (k : ℝ) + 1}

/-! ### Measurability -/

/-- The local area, the dyadic system and the origin are measurable in the distribution. -/
theorem measurable_sampleData (γ : ℝ) (k : ℕ) :
    Measurable fun y : SampleSpace k => ((localArea γ k y.1, y.2.1, (0 : ℂ)) : Measure ℂ × DyCoord × ℂ) := by
  have h1 : Measurable fun y : SampleSpace k => localArea γ k y.1 :=
    (measurable_localArea γ k).comp measurable_fst
  have h2 : Measurable fun y : SampleSpace k => y.2.1 := measurable_snd.fst
  exact h1.prodMk (h2.prodMk measurable_const)

/-- The local cell at the origin is measurable. -/
theorem measurable_sampleCell (γ : ℝ) (k : ℕ) (m : ℝ≥0∞) :
    Measurable fun y : SampleSpace k => cellAt (localArea γ k y.1) y.2.1 m 0 := by
  have h := (measurable_cellAt m).comp (measurable_sampleData γ k)
  simp only [Function.comp_def] at h
  exact h

/-- The local uniform point is measurable. -/
theorem measurable_samplePt (γ : ℝ) (k : ℕ) (m : ℝ≥0∞) : Measurable (samplePt γ k m) := by
  have h := measurable_cellPoint.comp
    (f := fun y : SampleSpace k => (cellAt (localArea γ k y.1) y.2.1 m 0, y.2.2))
    ((measurable_sampleCell γ k m).prodMk measurable_snd.snd)
  simp only [Function.comp_def] at h
  exact h

/-- The local mass radius is measurable. -/
theorem measurable_sampleRad (γ : ℝ) (k : ℕ) (m : ℝ≥0∞) : Measurable (sampleRad γ k m) := by
  have h := (ZeroConeRoot.measurable_massRadius 1).comp
    (f := fun y : SampleSpace k => (localArea γ k y.1, samplePt γ k m y))
    (((measurable_localArea γ k).comp measurable_fst).prodMk (measurable_samplePt γ k m))
  simp only [Function.comp_def] at h
  exact h

/-- The observable is measurable. -/
theorem measurable_sampleObs (γ r : ℝ) (m : ℝ≥0∞) : Measurable (sampleObs γ r m) := by
  have hc : Measurable fun x : Field × DyCoord × (ℝ × ℝ) =>
      cellAt (ConeAreaCovariance.areaMap γ x.1) x.2.1 m 0 := by
    have h1 : Measurable fun x : Field × DyCoord × (ℝ × ℝ) => ConeAreaCovariance.areaMap γ x.1 :=
      (ConeAreaCovariance.measurable_areaMap γ).comp measurable_fst
    have h2 : Measurable fun x : Field × DyCoord × (ℝ × ℝ) => x.2.1 := measurable_snd.fst
    have h3 : Measurable fun x : Field × DyCoord × (ℝ × ℝ) =>
        ((ConeAreaCovariance.areaMap γ x.1, x.2.1, (0 : ℂ)) : Measure ℂ × DyCoord × ℂ) :=
      h1.prodMk (h2.prodMk measurable_const)
    have h := (measurable_cellAt m).comp h3
    simp only [Function.comp_def] at h
    exact h
  have hp : Measurable fun x : Field × DyCoord × (ℝ × ℝ) =>
      cellPoint (cellAt (ConeAreaCovariance.areaMap γ x.1) x.2.1 m 0) x.2.2 := by
    have h := measurable_cellPoint.comp
      (f := fun x : Field × DyCoord × (ℝ × ℝ) =>
        (cellAt (ConeAreaCovariance.areaMap γ x.1) x.2.1 m 0, x.2.2))
      (hc.prodMk measurable_snd.snd)
    simp only [Function.comp_def] at h
    exact h
  have h := (measurable_massRoot γ).comp
    (f := fun x : Field × DyCoord × (ℝ × ℝ) =>
      (x.1, cellPoint (cellAt (ConeAreaCovariance.areaMap γ x.1) x.2.1 m 0) x.2.2))
    (measurable_fst.prodMk hp)
  have h2 := (LQGMetric.measurable_restrictTo (ballOpen r)).comp h
  simp only [Function.comp_def] at h2
  exact h2

/-- The local observable is measurable. -/
theorem measurable_sampleObsLoc (γ r : ℝ) (m : ℝ≥0∞) (k : ℕ) : Measurable (sampleObsLoc γ r m k) := by
  have h := (measurable_ballFieldRestrict γ k r).comp
    (f := fun y : SampleSpace k => ((sampleRad γ k m y, samplePt γ k m y), y.1))
    (((measurable_sampleRad γ k m).prodMk (measurable_samplePt γ k m)).prodMk measurable_fst)
  simp only [Function.comp_def] at h
  exact h

/-- The event on which the local observable is the observable is measurable. -/
theorem measurableSet_sampleObsSet (γ r : ℝ) (m : ℝ≥0∞) (k : ℕ) : MeasurableSet (sampleObsSet γ r m k) := by
  have hM : ∀ j : ℤ, Measurable fun y : SampleSpace k => chainMassAt (localArea γ k y.1) y.2.1 j 0 := fun j => by
    have h := (measurable_chainMassAt j).comp (measurable_sampleData γ k)
    simp only [Function.comp_def] at h
    exact h
  have hMm : ∀ j : ℤ, Measurable fun y : SampleSpace k => chainMassAt (localArea γ k y.1) y.2.1 j 0 ≤ m :=
    fun j => measurableSet_setOfPred.1 (measurableSet_le (hM j) measurable_const)
  have hs : Measurable fun y : SampleSpace k => y.2.1.1 := measurable_snd.fst.fst
  have ho₁ : Measurable fun y : SampleSpace k => y.2.1.2.1 := measurable_snd.fst.snd.fst
  have ho₂ : Measurable fun y : SampleSpace k => y.2.1.2.2 := measurable_snd.fst.snd.snd
  have hx0 : Measurable fun _ : SampleSpace k => (0 : ℝ) := measurable_const
  have ha : ∀ j : ℤ, Measurable fun y : SampleSpace k => |gridFloor y.2.1.1 y.2.1.2.1 j 0| := fun j =>
    continuous_abs.measurable.comp (ZeroConeRoot.measurable_gridFloor j hs ho₁ hx0)
  have hb : ∀ j : ℤ, Measurable fun y : SampleSpace k => |gridFloor y.2.1.1 y.2.1.2.2 j 0| := fun j =>
    continuous_abs.measurable.comp (ZeroConeRoot.measurable_gridFloor j hs ho₂ hx0)
  have hℓ : ∀ j : ℤ, Measurable fun y : SampleSpace k => 2 * (2 : ℝ) ^ (y.2.1.1 + (j : ℝ)) := fun j =>
    measurable_const.mul (measurable_const.pow (hs.add_const _))
  have hB : ∀ j : ℤ, Measurable fun y : SampleSpace k =>
      |gridFloor y.2.1.1 y.2.1.2.1 j 0| + |gridFloor y.2.1.1 y.2.1.2.2 j 0| +
        2 * (2 : ℝ) ^ (y.2.1.1 + (j : ℝ)) < (k : ℝ) + 1 := fun j =>
    measurableSet_setOfPred.1 (measurableSet_lt (((ha j).add (hb j)).add (hℓ j)) measurable_const)
  have hpos : Measurable fun y : SampleSpace k => 0 < sampleRad γ k m y :=
    measurableSet_setOfPred.1 (measurableSet_lt measurable_const (measurable_sampleRad γ k m))
  have hbd : Measurable fun y : SampleSpace k =>
      ‖samplePt γ k m y‖ + (r + 1) * sampleRad γ k m y < (k : ℝ) + 1 :=
    measurableSet_setOfPred.1 (measurableSet_lt
      ((measurable_samplePt γ k m).norm.add (measurable_const.mul (measurable_sampleRad γ k m)))
      measurable_const)
  unfold sampleObsSet
  refine measurableSet_setOfPred.2 (Measurable.and (Measurable.exists fun j => (hMm j).and ((hB j).and
    (Measurable.forall fun j' => (hMm j').imp measurable_const))) (hpos.and hbd))

/-! ### The largest square of the chain for a restricted measure -/

/-- The restriction of a locally finite measure is locally finite. -/
theorem locFin_restrict {ν : Measure ℂ} (hν : ∀ K : Set ℂ, IsCompact K → ν K < ⊤) (W : Set ℂ) :
    ∀ K : Set ℂ, IsCompact K → ν.restrict W K < ⊤ := fun K hK =>
  (Measure.le_iff'.1 Measure.restrict_le_self K).trans_lt (hν K hK)

/-- For a locally finite measure the mass of the square of generation `j` of the chain at `w` is the measure of
the square. -/
theorem chainMassAt_eq_measure {ν : Measure ℂ} (hν : ∀ K : Set ℂ, IsCompact K → ν K < ⊤) (D : DyCoord) (j : ℤ)
    (w : ℂ) : chainMassAt ν D j w = ν (squareAt D.1 D.2.1 D.2.2 j w) := by
  rw [chainMassAt, ZeroConeRoot.sqMass_eq hν, squareAt]

/-- Restricting the measure lowers the masses of the chain. -/
theorem chainMassAt_restrict_le {ν : Measure ℂ} (hν : ∀ K : Set ℂ, IsCompact K → ν K < ⊤) (W : Set ℂ)
    (D : DyCoord) (j : ℤ) (w : ℂ) : chainMassAt (ν.restrict W) D j w ≤ chainMassAt ν D j w := by
  rw [chainMassAt_eq_measure hν D j w, chainMassAt_eq_measure (locFin_restrict hν W) D j w]
  exact Measure.le_iff'.1 Measure.restrict_le_self _

/-- The masses of the chain of a restriction and of the measure agree on squares inside the set. -/
theorem chainMassAt_restrict_eq {ν : Measure ℂ} (hν : ∀ K : Set ℂ, IsCompact K → ν K < ⊤) {W : Set ℂ}
    (D : DyCoord) (j : ℤ) (w : ℂ) (hsq : squareAt D.1 D.2.1 D.2.2 j w ⊆ W) :
    chainMassAt (ν.restrict W) D j w = chainMassAt ν D j w := by
  rw [chainMassAt_eq_measure hν D j w, chainMassAt_eq_measure (locFin_restrict hν W) D j w,
    Measure.restrict_eq_self _ hsq]

/-- **Key square lemma.** If `J` is the greatest generation of mass at most `m` for the restriction of a locally
finite measure to `W`, and the square of generation `J` lies in `W`, then `J` is the greatest generation of mass at
most `m` for the measure. -/
theorem isGreatest_chain_of_restrict {ν : Measure ℂ} (hν : ∀ K : Set ℂ, IsCompact K → ν K < ⊤) {W : Set ℂ}
    {D : DyCoord} {m : ℝ≥0∞} {w : ℂ} {J : ℤ}
    (hJ : IsGreatest {j : ℤ | chainMassAt (ν.restrict W) D j w ≤ m} J)
    (hsq : squareAt D.1 D.2.1 D.2.2 J w ⊆ W) :
    IsGreatest {j : ℤ | chainMassAt ν D j w ≤ m} J := by
  refine ⟨?_, fun j hj => hJ.2 ?_⟩
  · have h1 : chainMassAt (ν.restrict W) D J w ≤ m := hJ.1
    show chainMassAt ν D J w ≤ m
    rw [← chainMassAt_restrict_eq hν D J w hsq]
    exact h1
  · have hj' : chainMassAt ν D j w ≤ m := hj
    exact (chainMassAt_restrict_le hν W D j w).trans hj'

/-- The generations of the largest square of the chain agree for the measure and its restriction. -/
theorem rootGenAt_restrict_eq {ν : Measure ℂ} (hν : ∀ K : Set ℂ, IsCompact K → ν K < ⊤) {W : Set ℂ}
    {D : DyCoord} {m : ℝ≥0∞} {w : ℂ} {J : ℤ}
    (hJ : IsGreatest {j : ℤ | chainMassAt (ν.restrict W) D j w ≤ m} J)
    (hsq : squareAt D.1 D.2.1 D.2.2 J w ⊆ W) :
    rootGenAt ν D m w = J ∧ rootGenAt (ν.restrict W) D m w = J :=
  ⟨(isGreatest_chain_of_restrict hν hJ hsq).csSup_eq, hJ.csSup_eq⟩

/-- **The capped-square cell of a restriction.** Under the hypotheses of the key square lemma, the cells at `w` of
the measure and of its restriction agree. -/
theorem cellAt_restrict_eq {ν : Measure ℂ} (hν : ∀ K : Set ℂ, IsCompact K → ν K < ⊤) {W : Set ℂ}
    {D : DyCoord} {m : ℝ≥0∞} {w : ℂ} {J : ℤ}
    (hJ : IsGreatest {j : ℤ | chainMassAt (ν.restrict W) D j w ≤ m} J)
    (hsq : squareAt D.1 D.2.1 D.2.2 J w ⊆ W) :
    cellAt (ν.restrict W) D m w = cellAt ν D m w := by
  obtain ⟨h1, h2⟩ := rootGenAt_restrict_eq hν hJ hsq
  simp only [cellAt, h1, h2]

/-! ### Geometry of squares and balls -/

/-- A square with `|a| + |b| + 2 ℓ < R` lies in the open ball of radius `R` about the origin. -/
theorem cornerSquare_subset_ball {a b ℓ R : ℝ} (hℓ : 0 ≤ ℓ) (h : |a| + |b| + 2 * ℓ < R) :
    cornerSquare a b ℓ ⊆ ball (0 : ℂ) R := by
  intro z hz
  obtain ⟨h1, h2, h3, h4⟩ := hz
  rw [mem_ball_zero_iff]
  have hz' := Complex.norm_le_abs_re_add_abs_im z
  have e1 : |z.re| ≤ |a| + ℓ := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self a, neg_abs_le a]
  have e2 : |z.im| ≤ |b| + ℓ := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self b, neg_abs_le b]
  linarith

/-- A ball about `p` of radius `R` lies in the ball about the origin of radius `t` when `‖p‖ + R ≤ t`. -/
theorem ball_subset_ball_zero {p : ℂ} {R t : ℝ} (h : ‖p‖ + R ≤ t) : ball p R ⊆ ball (0 : ℂ) t := by
  intro z hz
  rw [mem_ball_zero_iff]
  rw [mem_ball, dist_eq_norm] at hz
  have := norm_sub_norm_le z p
  linarith

/-- If a square of nonnegative side lies in another square, its side is at most the side of the other. -/
theorem side_le_of_cornerSquare_subset {a b ℓ a' b' ℓ' : ℝ} (hℓ' : 0 ≤ ℓ')
    (h : cornerSquare a' b' ℓ' ⊆ cornerSquare a b ℓ) : ℓ' ≤ ℓ := by
  have h0 : (⟨a', b'⟩ : ℂ) ∈ cornerSquare a' b' ℓ' :=
    mem_cornerSquare.2 (by
      show a' ≤ a' ∧ a' ≤ a' + ℓ' ∧ b' ≤ b' ∧ b' ≤ b' + ℓ'
      exact ⟨le_rfl, by linarith, le_rfl, by linarith⟩)
  have h1 : (⟨a' + ℓ', b'⟩ : ℂ) ∈ cornerSquare a' b' ℓ' :=
    mem_cornerSquare.2 (by
      show a' ≤ a' + ℓ' ∧ a' + ℓ' ≤ a' + ℓ' ∧ b' ≤ b' ∧ b' ≤ b' + ℓ'
      exact ⟨by linarith, le_rfl, le_rfl, by linarith⟩)
  obtain ⟨c1, -, -, -⟩ := h h0
  obtain ⟨-, c2, -, -⟩ := h h1
  have c1' : a ≤ a' := c1
  have c2' : a' + ℓ' ≤ a + ℓ := c2
  linarith

/-- If the square of generation `j'` at `w` lies in the square of generation `j`, then `j' ≤ j`. -/
theorem le_of_squareAt_subset {s : ℝ} {o₁ o₂ : ℕ → ℝ} {w : ℂ} {j j' : ℤ}
    (h : squareAt s o₁ o₂ j' w ⊆ squareAt s o₁ o₂ j w) : j' ≤ j := by
  have hp : (0 : ℝ) ≤ (2 : ℝ) ^ (s + (j' : ℝ)) := by positivity
  have h1 := side_le_of_cornerSquare_subset hp h
  have h2 : s + (j' : ℝ) ≤ s + (j : ℝ) := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 h1
  have h3 : (j' : ℝ) ≤ (j : ℝ) := by linarith
  exact_mod_cast h3

/-- At an off-grid point, the capped square of a locally finite measure is `squareAt J w` for the greatest
generation `J` of mass at most `m`. -/
theorem exists_isGreatest_chainMassAt {ν : Measure ℂ} (hν : ∀ K : Set ℂ, IsCompact K → ν K < ⊤)
    {D : DyCoord} {m : ℝ≥0∞} {w : ℂ} (hw : IsOffGrid D.1 D.2.1 D.2.2 w) {S : Set ℂ}
    (hS : IsCappedSquare (dyadicSquares D.1 D.2.1 D.2.2) ⇑ν m w S) :
    ∃ J : ℤ, S = squareAt D.1 D.2.1 D.2.2 J w ∧ IsGreatest {j : ℤ | chainMassAt ν D j w ≤ m} J := by
  obtain ⟨J, hSJ⟩ := LatticeProb.DyadicOffset.eq_squareAt_of_mem hw hS.mem_family hS.mem
  refine ⟨J, hSJ, ?_, fun j' hj' => ?_⟩
  · show chainMassAt ν D J w ≤ m
    rw [chainMassAt_eq_measure hν D J w, ← hSJ]
    exact hS.mass_le
  · have hj'' : chainMassAt ν D j' w ≤ m := hj'
    rw [chainMassAt_eq_measure hν D j' w] at hj''
    have hsub := hS.subset (LatticeProb.DyadicOffset.squareAt_mem_dyadicSquares j' w)
      (LatticeProb.DyadicOffset.mem_squareAt j' w) hj''
    rw [hSJ] at hsub
    exact le_of_squareAt_subset hsub

/-! ### The event in terms of the restricted area -/

/-- **The event for a measure on `B_R(0)`**: the largest square of the chain of mass at most `m` exists and has
`|a| + |b| + 2 ℓ < R`, and the mass radius at the uniform point of the cell is positive with
`‖p‖ + (r + 1) ρ < R`. -/
def capGoodAt (ν : Measure ℂ) (D : DyCoord) (m : ℝ≥0∞) (U : ℝ × ℝ) (r R : ℝ) : Prop :=
  (∃ j : ℤ, chainMassAt ν D j 0 ≤ m ∧
      |gridFloor D.1 D.2.1 j 0| + |gridFloor D.1 D.2.2 j 0| + 2 * (2 : ℝ) ^ (D.1 + (j : ℝ)) < R ∧
      ∀ j' : ℤ, chainMassAt ν D j' 0 ≤ m → j' ≤ j) ∧
    0 < ZeroConeRoot.massRadius ν 1 (cellPoint (cellAt ν D m 0) U) ∧
    ‖cellPoint (cellAt ν D m 0) U‖ + (r + 1) * ZeroConeRoot.massRadius ν 1 (cellPoint (cellAt ν D m 0) U) < R

/-- The event `sampleObsSet`, on the restriction of a field of the good set to `B_{k+3}(0)`, is the event `capGoodAt`
for the area measure restricted to `B_{k+1}(0)`. -/
theorem mem_sampleObsSet_iff {γ : ℝ} (hγ : γ ≠ 0) {g : Field} (hg : g ∈ ConeAreaCovariance.goodSet γ) (r : ℝ)
    (m : ℝ≥0∞) (k : ℕ) (D : DyCoord) (U : ℝ × ℝ) :
    (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) g, D, U) ∈ sampleObsSet γ r m k ↔
      capGoodAt ((ConeAreaCovariance.areaMap γ g).restrict (ball (0 : ℂ) ((k : ℝ) + 1))) D m U r
        ((k : ℝ) + 1) := by
  rw [← localArea_restrictTo hγ (k := k) hg]
  exact Iff.rfl

/-- On the event, the cell of the restricted measure is the cell of the measure. -/
theorem capGoodAt_cell_eq {ν : Measure ℂ} (hν : ∀ K : Set ℂ, IsCompact K → ν K < ⊤) {D : DyCoord} {m : ℝ≥0∞}
    {U : ℝ × ℝ} {r R : ℝ} (h : capGoodAt (ν.restrict (ball (0 : ℂ) R)) D m U r R) :
    cellAt (ν.restrict (ball (0 : ℂ) R)) D m 0 = cellAt ν D m 0 := by
  obtain ⟨⟨J, hJm, hJb, hJmax⟩, -, -⟩ := h
  exact cellAt_restrict_eq hν ⟨hJm, fun j hj => hJmax j hj⟩ (cornerSquare_subset_ball (by positivity) hJb)

/-- The mass radius of the restricted measure at a point is the mass radius of the measure, when the pulled-back
disc lies in the ball. -/
theorem massRadius_eq_of_ball {ν : Measure ℂ} {p : ℂ} {r R : ℝ} (hr : 0 ≤ r)
    (hpos : 0 < ZeroConeRoot.massRadius (ν.restrict (ball (0 : ℂ) R)) 1 p)
    (hlt : ‖p‖ + (r + 1) * ZeroConeRoot.massRadius (ν.restrict (ball (0 : ℂ) R)) 1 p < R) :
    ZeroConeRoot.massRadius ν 1 p = ZeroConeRoot.massRadius (ν.restrict (ball (0 : ℂ) R)) 1 p ∧
      ‖p‖ + r * ZeroConeRoot.massRadius (ν.restrict (ball (0 : ℂ) R)) 1 p ≤ R := by
  have h1 : 0 ≤ r * ZeroConeRoot.massRadius (ν.restrict (ball (0 : ℂ) R)) 1 p := mul_nonneg hr hpos.le
  have h2 : (r + 1) * ZeroConeRoot.massRadius (ν.restrict (ball (0 : ℂ) R)) 1 p =
      r * ZeroConeRoot.massRadius (ν.restrict (ball (0 : ℂ) R)) 1 p +
        ZeroConeRoot.massRadius (ν.restrict (ball (0 : ℂ) R)) 1 p := by ring
  have hc : ZeroConeRoot.massRadius (ν.restrict (ball (0 : ℂ) R)) 1 p < R - ‖p‖ := by linarith
  have hball : ball p (R - ‖p‖) ⊆ ball (0 : ℂ) R := ball_subset_ball_zero (by linarith)
  exact ⟨massRadius_eq_massRadius_restrict hball hpos hc, by linarith⟩

/-- The mass rooting at a point with a positive mass radius is the change of coordinates of the extension of the
restriction, restricted to the disc. -/
theorem restrictTo_massRoot_eq_local {γ r : ℝ} {k : ℕ} {g : Field} {p : ℂ} {c : ℝ} (hc : 0 < c)
    (hz : ‖p‖ + r * c ≤ (k : ℝ) + 1) (hms : massScale γ g p = c) :
    LQGMetric.restrictTo (ballOpen r) (massRoot γ g p) =
      LQGMetric.restrictTo (ballOpen r)
        (lqgSimilarityAction γ (c, p) (ballExtend k (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) g))) := by
  have hpos : 0 < massScale γ g p := by rw [hms]; exact hc
  rw [massRoot_of_pos hpos, hms, lqgSimilarityAction_of_pos γ (t := (c, p)) hc]
  exact (restrictTo_similarity_ballExtend γ k r g hc hz).symm

/-- **The observable is the local observable on the event.** -/
theorem sampleObs_eq_sampleObsLoc {γ : ℝ} (hγ : γ ≠ 0) {r : ℝ} (hr : 0 ≤ r) {m : ℝ≥0∞} {k : ℕ} {g : Field}
    (hg : g ∈ ConeAreaCovariance.goodSet γ) (D : DyCoord) (U : ℝ × ℝ)
    (hS : (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) g, D, U) ∈ sampleObsSet γ r m k) :
    sampleObs γ r m (g, D, U) =
      sampleObsLoc γ r m k (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) g, D, U) := by
  have hν := areaMap_lt_top_of_mem_goodSet hg
  have hS' := (mem_sampleObsSet_iff hγ hg r m k D U).1 hS
  have hcell := capGoodAt_cell_eq hν hS'
  obtain ⟨-, hpos, hlt⟩ := hS'
  rw [hcell] at hpos hlt
  obtain ⟨hrad, hz⟩ := massRadius_eq_of_ball hr hpos hlt
  have hpt : samplePt γ k m (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) g, D, U) =
      cellPoint (cellAt (ConeAreaCovariance.areaMap γ g) D m 0) U := by
    show cellPoint (cellAt (localArea γ k (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) g)) D m 0) U = _
    rw [localArea_restrictTo hγ hg, hcell]
  have hrd : sampleRad γ k m (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) g, D, U) =
      ZeroConeRoot.massRadius ((ConeAreaCovariance.areaMap γ g).restrict (ball (0 : ℂ) ((k : ℝ) + 1))) 1
        (cellPoint (cellAt (ConeAreaCovariance.areaMap γ g) D m 0) U) := by
    show ZeroConeRoot.massRadius (localArea γ k (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) g)) 1
      (samplePt γ k m (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) g, D, U)) = _
    rw [localArea_restrictTo hγ hg, hpt]
  have hms : massScale γ g (cellPoint (cellAt (ConeAreaCovariance.areaMap γ g) D m 0) U) =
      ZeroConeRoot.massRadius ((ConeAreaCovariance.areaMap γ g).restrict (ball (0 : ℂ) ((k : ℝ) + 1))) 1
        (cellPoint (cellAt (ConeAreaCovariance.areaMap γ g) D m 0) U) := hrad
  have key := restrictTo_massRoot_eq_local (γ := γ) (r := r) (k := k) hpos hz hms
  unfold sampleObsLoc
  rw [hrd, hpt]
  exact key

/-! ### The event holds for large `k` -/

/-- A fixed real number is eventually below `k + 1`. -/
theorem eventually_lt_succ (X : ℝ) : ∀ᶠ k : ℕ in atTop, X < (k : ℝ) + 1 :=
  ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop X).mono fun k hk => by linarith

/-- **The event for the restricted areas holds for all large `k`**, for a locally finite measure with a capped
square at the origin and a positive mass radius at the uniform point of its cell. -/
theorem eventually_capGoodAt {ν : Measure ℂ} (hν : ∀ K : Set ℂ, IsCompact K → ν K < ⊤) {D : DyCoord}
    (h₁ : IsCompatible D.2.1) (h₂ : IsCompatible D.2.2) (hoff : IsOffGrid D.1 D.2.1 D.2.2 0) {m : ℝ≥0∞}
    {S : Set ℂ} (hS : IsCappedSquare (dyadicSquares D.1 D.2.1 D.2.2) ⇑ν m 0 S) {r : ℝ}
    (U : ℝ × ℝ) (hpos : 0 < ZeroConeRoot.massRadius ν 1 (cellPoint (cellAt ν D m 0) U)) :
    ∀ᶠ k : ℕ in atTop, capGoodAt (ν.restrict (ball (0 : ℂ) ((k : ℝ) + 1))) D m U r ((k : ℝ) + 1) := by
  obtain ⟨J, -, hJ⟩ := exists_isGreatest_chainMassAt hν hoff hS
  have hJm : chainMassAt ν D J 0 ≤ m := hJ.1
  have hJ1 : m < chainMassAt ν D (J + 1) 0 := by
    by_contra hle
    have h1 := hJ.2 (show J + 1 ∈ {j : ℤ | chainMassAt ν D j 0 ≤ m} from not_lt.1 hle)
    omega
  obtain ⟨p, hp⟩ : ∃ p, p = cellPoint (cellAt ν D m 0) U := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = ZeroConeRoot.massRadius ν 1 p := ⟨_, rfl⟩
  rw [← hp, ← hc] at hpos
  filter_upwards [eventually_lt_succ (|gridFloor D.1 D.2.1 J 0| + |gridFloor D.1 D.2.2 J 0| +
      2 * (2 : ℝ) ^ (D.1 + (J : ℝ))),
    eventually_lt_succ (|gridFloor D.1 D.2.1 (J + 1) 0| + |gridFloor D.1 D.2.2 (J + 1) 0| +
      2 * (2 : ℝ) ^ (D.1 + ((J + 1 : ℤ) : ℝ))),
    eventually_lt_succ (‖p‖ + c + 1), eventually_lt_succ (‖p‖ + (r + 1) * c)] with k hk0 hk1 hk2 hk3
  have hsq0 : squareAt D.1 D.2.1 D.2.2 J 0 ⊆ ball (0 : ℂ) ((k : ℝ) + 1) :=
    cornerSquare_subset_ball (by positivity) hk0
  have hsq1 : squareAt D.1 D.2.1 D.2.2 (J + 1) 0 ⊆ ball (0 : ℂ) ((k : ℝ) + 1) :=
    cornerSquare_subset_ball (by positivity) hk1
  have hJ' : IsGreatest {j : ℤ | chainMassAt (ν.restrict (ball (0 : ℂ) ((k : ℝ) + 1))) D j 0 ≤ m} J := by
    refine ⟨(chainMassAt_restrict_le hν _ D J 0).trans hJm, fun j' hj' => ?_⟩
    have hj'' : chainMassAt (ν.restrict (ball (0 : ℂ) ((k : ℝ) + 1))) D j' 0 ≤ m := hj'
    by_contra hlt
    have hle : J + 1 ≤ j' := by omega
    have hmono : squareAt D.1 D.2.1 D.2.2 (J + 1) 0 ⊆ squareAt D.1 D.2.1 D.2.2 j' 0 :=
      LatticeProb.DyadicOffset.squareAt_mono h₁ h₂ hoff hle
    have h2 : chainMassAt (ν.restrict (ball (0 : ℂ) ((k : ℝ) + 1))) D (J + 1) 0 ≤
        chainMassAt (ν.restrict (ball (0 : ℂ) ((k : ℝ) + 1))) D j' 0 := by
      rw [chainMassAt_eq_measure (locFin_restrict hν (ball (0 : ℂ) ((k : ℝ) + 1))) D (J + 1) 0,
        chainMassAt_eq_measure (locFin_restrict hν (ball (0 : ℂ) ((k : ℝ) + 1))) D j' 0]
      exact measure_mono hmono
    rw [chainMassAt_restrict_eq hν D (J + 1) 0 hsq1] at h2
    exact lt_irrefl _ (hJ1.trans_le (h2.trans hj''))
  have hcell : cellAt (ν.restrict (ball (0 : ℂ) ((k : ℝ) + 1))) D m 0 = cellAt ν D m 0 :=
    cellAt_restrict_eq hν hJ' hsq0
  have hball : ball p (c + 1) ⊆ ball (0 : ℂ) ((k : ℝ) + 1) := ball_subset_ball_zero (by linarith)
  have hrad : ZeroConeRoot.massRadius (ν.restrict (ball (0 : ℂ) ((k : ℝ) + 1))) 1 p = c := by
    rw [hc]
    exact MatedCRT.massRadius_restrict_eq hball (by rw [← hc]; linarith)
  refine ⟨⟨J, hJ'.1, hk0, fun j' hj' => hJ'.2 hj'⟩, ?_, ?_⟩
  · rw [hcell, ← hp, hrad]
    exact hpos
  · rw [hcell, ← hp, hrad]
    exact hk3

/-- **The event holds for all large `k`** at a field of the good set, a compatible off-grid dyadic system with a
capped square at the origin, and a point of the unit square at which the mass radius of the cell point is
positive. -/
theorem eventually_mem_sampleObsSet {γ : ℝ} (hγ : γ ≠ 0) {r : ℝ} (_hr : 0 ≤ r) {m : ℝ≥0∞} {g : Field}
    (hg : g ∈ ConeAreaCovariance.goodSet γ) {D : DyCoord} (h₁ : IsCompatible D.2.1) (h₂ : IsCompatible D.2.2)
    (hoff : IsOffGrid D.1 D.2.1 D.2.2 0)
    (hcap : ∃ S, IsCappedSquare (dyadicSquares D.1 D.2.1 D.2.2) ⇑(ConeAreaCovariance.areaMap γ g) m 0 S)
    (U : ℝ × ℝ) (hpos : 0 < massScale γ g (cellPoint (cellAt (ConeAreaCovariance.areaMap γ g) D m 0) U)) :
    ∀ᶠ k : ℕ in atTop, (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) g, D, U) ∈ sampleObsSet γ r m k := by
  have hν := areaMap_lt_top_of_mem_goodSet hg
  obtain ⟨S, hS⟩ := hcap
  filter_upwards [eventually_capGoodAt hν h₁ h₂ hoff hS (r := r) U hpos] with k hk
  exact (mem_sampleObsSet_iff hγ hg r m k D U).2 hk

/-! ### Total variation of the observable -/

/-- Almost surely under a product with a fixed law, the field lies in the good set when it does almost surely. -/
theorem ae_prod_fst_mem_goodSet {γ : ℝ} {μ : Measure Field} [IsProbabilityMeasure μ]
    (h : ∀ᵐ g ∂μ, g ∈ ConeAreaCovariance.goodSet γ) :
    ∀ᵐ x ∂μ.prod (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw),
      x.1 ∈ ConeAreaCovariance.goodSet γ :=
  Measure.quasiMeasurePreserving_fst.ae h

/-- **Total variation of the laws of the observable.** If the laws of the restrictions of the fields to every ball
`B_{k+3}(0)` converge in total variation, and almost surely under the limit law the capped square at the origin
exists and the mass radius at the uniform point of its cell is positive, then the laws of the mass rooting at the
uniform point of the capped-square cell at the origin, restricted to `B_r(0)`, converge in total variation, under the
product with the uniform dyadic system and the uniform point of the unit square. -/
theorem tendsto_tvDist_map_sampleObs {γ : ℝ} (hγ : γ ≠ 0) {r : ℝ} (hr : 0 ≤ r) {m : ℝ≥0∞} {ι : Type*}
    {l : Filter ι} {μ : ι → Measure Field} [∀ i, IsProbabilityMeasure (μ i)] {«μ∞» : Measure Field}
    [IsProbabilityMeasure «μ∞»]
    (hgood : ∀ i, ∀ᵐ g ∂μ i, g ∈ ConeAreaCovariance.goodSet γ)
    (hgoodlim : ∀ᵐ g ∂«μ∞», g ∈ ConeAreaCovariance.goodSet γ)
    (hcap : ∀ᵐ x ∂«μ∞».prod (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw),
      IsCompatible x.2.1.2.1 ∧ IsCompatible x.2.1.2.2 ∧ IsOffGrid x.2.1.1 x.2.1.2.1 x.2.1.2.2 0 ∧
      (∃ S, IsCappedSquare (dyadicSquares x.2.1.1 x.2.1.2.1 x.2.1.2.2)
        ⇑(ConeAreaCovariance.areaMap γ x.1) m 0 S) ∧
      0 < massScale γ x.1 (cellPoint (cellAt (ConeAreaCovariance.areaMap γ x.1) x.2.1 m 0) x.2.2))
    (hT : ∀ k : ℕ, Tendsto (fun i => QuantumZipper.TV.tvDist
      ((μ i).map (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3))))
      («μ∞».map (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3))))) l (𝓝 0)) :
    Tendsto (fun i => QuantumZipper.TV.tvDist
        (((μ i).prod (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)).map (sampleObs γ r m))
        ((«μ∞».prod (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)).map (sampleObs γ r m)))
      l (𝓝 0) := by
  have hGae : ∀ i, ∀ᵐ x ∂(μ i).prod (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw),
      x.1 ∈ ConeAreaCovariance.goodSet γ := fun i => ae_prod_fst_mem_goodSet (hgood i)
  have hGae' := ae_prod_fst_mem_goodSet (μ := «μ∞») hgoodlim
  have hG : MeasurableSet {x : Field × DyCoord × (ℝ × ℝ) | x.1 ∈ ConeAreaCovariance.goodSet γ} :=
    measurable_fst (ConeAreaCovariance.measurableSet_goodSet γ)
  have hmap : ∀ (ν : Measure Field) [IsProbabilityMeasure ν] (k : ℕ),
      (ν.prod (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)).map
        (fun x : Field × DyCoord × (ℝ × ℝ) => (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) x.1, x.2)) =
      (ν.map (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)))).prod
        (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw) := by
    intro ν _ k
    have h := Measure.map_prod_map ν (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw)
      (LQGMetric.measurable_restrictTo (ballOpen ((k : ℝ) + 3))) (measurable_id : Measurable (id : DyCoord × (ℝ × ℝ) → _))
    rw [Measure.map_id] at h
    exact h.symm
  refine tendsto_tvDist_map_of_local_seq
    (μ := fun i => (μ i).prod (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw))
    («μ∞» := «μ∞».prod (ZeroConeRoot.uniformDyadicLaw.prod ZeroConeRoot.unifSquareLaw))
    (G := {x : Field × DyCoord × (ℝ × ℝ) | x.1 ∈ ConeAreaCovariance.goodSet γ})
    (E := fun k : ℕ => SampleSpace k)
    (π := fun k x => (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3)) x.1, x.2))
    (φ := fun k => sampleObsLoc γ r m k) (S := fun k => sampleObsSet γ r m k)
    (measurable_sampleObs γ r m) hG (fun i => ae_iff.1 (hGae i)) (ae_iff.1 hGae')
    (fun k => ((LQGMetric.measurable_restrictTo _).comp measurable_fst).prodMk measurable_snd)
    (fun k => measurable_sampleObsLoc γ r m k) (fun k => measurableSet_sampleObsSet γ r m k) ?_ ?_ ?_
  · intro k x hx hS
    exact sampleObs_eq_sampleObsLoc (k := k) (g := x.1) hγ hr hx x.2.1 x.2.2 hS
  · filter_upwards [hcap, hGae'] with x hx hxg
    exact eventually_mem_sampleObsSet (g := x.1) (D := x.2.1) hγ hr hxg hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 x.2.2
      hx.2.2.2.2
  · intro k
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hT k) (fun _ => zero_le) fun i => ?_
    rw [hmap (μ i) k, hmap «μ∞» k]
    exact QuantumZipper.TV.tvDist_prod_right_le

end MatedCRT.ZeroConeLaw
