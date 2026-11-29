import MatedCRT.FirstPass.Derived.ZeroConePolygonalPhaseClock

/-!
# A measurable radius for the agreement of two quantum clocks

For a proper curve `e` parametrized by the mass of `μ` through `φ` and by the mass of the tilted measure `e^g μ`
through `φ'` (`ClockDatum`, `IsTiltParam`), `ClockDatum.eventually_window_eq` gives, for every window half-length `L`,
a radius `R` beyond which the first visit times of the two clocks differ by the offset of the time tail and the two
curves recentred at the root agree on `[-L, L]`. The radius there is existential. This file makes it an explicit
function of the pair `(μ, e)`:

* `ClockDatum.window_eq_of_radius`: the conclusion of `eventually_window_eq` holds for every radius `R_f` at least
  the time `R₀` after which `e` no longer visits the support of `g`, with `φ (T + L - d₊) ≤ R_f` and
  `-φ (-T - L - d₋) ≤ R_f`, where `T = max (φ'⁻¹ R₀) (-φ'⁻¹ (-R₀))`;
* `exists_measurable_windowRadius`: the radius can be chosen as a measurable function of `(μ, e)`, by writing
  the above conditions through the signed mass clocks of `μ` and `e^g μ` at integer times, which are measurable.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology

noncomputable section

namespace MatedCRT.ZeroConePolygonal

open MatedCRTHarmonic.MatedCRT (firstHit)
open LatticeProb.LQG (massClock massClock_eq_symm_of_massParam)

section Deterministic

variable {g : ℂ → ℝ} {μ : Measure ℂ} {e : C(ℝ, ℂ)} {φ φ' : ℝ ≃o ℝ}

/-- **The tilted time change beyond an explicit time.** If `e` does not visit the support of `g` at the times of
modulus at least `R`, then `φ' t = φ (t - d_±)` for `±t` at least `max (φ'⁻¹ R) (-φ'⁻¹ (-R))`. -/
theorem ClockDatum.tilt_param_eq_of_radius (H : ClockDatum g μ e φ) (hφ' : IsTiltParam g μ e φ') {R : ℝ}
    (hR0 : 0 < R) (hR : ∀ t : ℝ, R ≤ |t| → g (e t) = 0) :
    (∀ t : ℝ, max (φ'.symm R) (-φ'.symm (-R)) ≤ t → φ' t = φ (t - clockOffset g μ e true)) ∧
      ∀ t : ℝ, t ≤ -max (φ'.symm R) (-φ'.symm (-R)) → φ' t = φ (t - clockOffset g μ e false) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have h1 : φ'.symm R ≤ t := (le_max_left _ _).trans ht
    have hu : R ≤ φ' t := by
      calc R = φ' (φ'.symm R) := (φ'.apply_symm_apply R).symm
        _ ≤ φ' t := φ'.monotone h1
    have h2 := H.symm_tilt_eq_true hφ' hR0 hR hu
    rw [φ'.symm_apply_apply] at h2
    have h3 : φ.symm (φ' t) = t - clockOffset g μ e true := by linarith
    calc φ' t = φ (φ.symm (φ' t)) := (φ.apply_symm_apply _).symm
      _ = φ (t - clockOffset g μ e true) := by rw [h3]
  · have h1 : t ≤ φ'.symm (-R) := by
      have := le_max_right (φ'.symm R) (-φ'.symm (-R))
      linarith
    have hu : φ' t ≤ -R := by
      calc φ' t ≤ φ' (φ'.symm (-R)) := φ'.monotone h1
        _ = -R := φ'.apply_symm_apply _
    have h2 := H.symm_tilt_eq_false hφ' hR0 hR hu
    rw [φ'.symm_apply_apply] at h2
    have h3 : φ.symm (φ' t) = t - clockOffset g μ e false := by linarith
    calc φ' t = φ (φ.symm (φ' t)) := (φ.apply_symm_apply _).symm
      _ = φ (t - clockOffset g μ e false) := by rw [h3]

/-- **Agreement of the two clocks beyond an explicit radius.** Let `R₀ > 0` be such that `e` does not visit the
support of `g` at the times of modulus at least `R₀`, and `T = max (φ'⁻¹ R₀) (-φ'⁻¹ (-R₀))`. For every `R_f` with
`R₀ ≤ R_f`, `φ (T + L - d₊) ≤ R_f` and `-φ (-T - L - d₋) ≤ R_f`, a point `z` first visited by `e` at a time
`≥ R_f` (resp. `≤ -R_f`) is first visited by the tilted curve at the old time shifted by `d₊` (resp. `d₋`), and the
two curves agree on `[-L, L]` around their first visits of `z`. -/
theorem ClockDatum.window_eq_of_radius (H : ClockDatum g μ e φ) (hφ' : IsTiltParam g μ e φ') (L : ℝ) {R₀ : ℝ}
    (hR0 : 0 < R₀) (hR : ∀ t : ℝ, R₀ ≤ |t| → g (e t) = 0) {Rf : ℝ} (h0 : R₀ ≤ Rf)
    (hp : φ (max (φ'.symm R₀) (-φ'.symm (-R₀)) + L - clockOffset g μ e true) ≤ Rf)
    (hm : -φ (-max (φ'.symm R₀) (-φ'.symm (-R₀)) - L - clockOffset g μ e false) ≤ Rf) (z : ℂ) :
    (Rf ≤ firstHit e z →
      firstHit (timeChange e φ') z = firstHit (timeChange e φ) z + clockOffset g μ e true ∧
        ∀ t ∈ Icc (-L) L, timeChange e φ' (firstHit (timeChange e φ') z + t) =
          timeChange e φ (firstHit (timeChange e φ) z + t)) ∧
    (firstHit e z ≤ -Rf →
      firstHit (timeChange e φ') z = firstHit (timeChange e φ) z + clockOffset g μ e false ∧
        ∀ t ∈ Icc (-L) L, timeChange e φ' (firstHit (timeChange e φ') z + t) =
          timeChange e φ (firstHit (timeChange e φ) z + t)) := by
  obtain ⟨hTp, hTm⟩ := H.tilt_param_eq_of_radius hφ' hR0 hR
  set T := max (φ'.symm R₀) (-φ'.symm (-R₀)) with hT
  have hz : z ∈ range e := H.surjective z
  rw [firstHit_timeChange H.proper φ' hz, firstHit_timeChange H.proper φ hz]
  set τ := firstHit e z
  constructor
  · intro hτR
    have h1 : R₀ ≤ τ := h0.trans hτR
    have h3 : T + L - clockOffset g μ e true ≤ φ.symm τ := φ.le_symm_apply.2 (hp.trans hτR)
    have hsym := H.symm_tilt_eq_true hφ' hR0 hR h1
    refine ⟨hsym, fun t ht => ?_⟩
    simp only [timeChange_apply]
    rw [hsym, hTp (φ.symm τ + clockOffset g μ e true + t) (by linarith [ht.1, ht.2])]
    congr 2
    ring
  · intro hτR
    have h1 : τ ≤ -R₀ := hτR.trans (neg_le_neg h0)
    have h2 : τ ≤ φ (-T - L - clockOffset g μ e false) := by linarith
    have h3 : φ.symm τ ≤ -T - L - clockOffset g μ e false := φ.symm_apply_le.2 h2
    have hsym := H.symm_tilt_eq_false hφ' hR0 hR h1
    refine ⟨hsym, fun t ht => ?_⟩
    simp only [timeChange_apply]
    rw [hsym, hTm (φ.symm τ + clockOffset g μ e false + t) (by linarith [ht.1, ht.2])]
    congr 2
    ring

end Deterministic

section Measurable

/-- The signed mass clock at the time `u`, computed with the finite-on-compacts part of the measure. -/
def clockAt (p : Measure ℂ × C(ℝ, ℂ)) (u : ℝ) : ℝ :=
  massClock (LatticeProb.finiteOnCompactsPart p.1) p.2 u

/-- The signed mass clock of the tilted measure at the time `u`, computed with the finite-on-compacts part. -/
def tiltClockAt (g : ℂ → ℝ) (p : Measure ℂ × C(ℝ, ℂ)) (u : ℝ) : ℝ :=
  massClock (LatticeProb.finiteOnCompactsPart (tiltArea g p.1)) p.2 u

theorem measurable_clockAt (u : ℝ) : Measurable fun p : Measure ℂ × C(ℝ, ℂ) => clockAt p u := by
  have hμ' : Measurable fun p : Measure ℂ × C(ℝ, ℂ) => LatticeProb.finiteOnCompactsPart p.1 :=
    LatticeProb.measurable_finiteOnCompactsPart_comp measurable_fst
  have hLm : ∀ t : ℝ, Measurable fun p : Measure ℂ × C(ℝ, ℂ) => p.2 t := fun t =>
    (continuous_eval_const t).measurable.comp measurable_snd
  exact LatticeProb.LQG.measurable_massClock hμ' (fun _ => inferInstance) (L := fun p => ⇑p.2)
    (fun p => p.2.continuous) hLm u

theorem measurable_tiltClockAt {g : ℂ → ℝ} (hg : Measurable g) (u : ℝ) :
    Measurable fun p : Measure ℂ × C(ℝ, ℂ) => tiltClockAt g p u := by
  have hμ : Measurable fun p : Measure ℂ × C(ℝ, ℂ) => LatticeProb.finiteOnCompactsPart (tiltArea g p.1) :=
    LatticeProb.measurable_finiteOnCompactsPart_comp ((measurable_tiltArea hg).comp measurable_fst)
  have hLm : ∀ t : ℝ, Measurable fun p : Measure ℂ × C(ℝ, ℂ) => p.2 t := fun t =>
    (continuous_eval_const t).measurable.comp measurable_snd
  exact LatticeProb.LQG.measurable_massClock hμ (fun _ => inferInstance) (L := fun p => ⇑p.2)
    (fun p => p.2.continuous) hLm u

/-- The curve stays outside the closed unit disk at the rational times of modulus at least `n`, and `n ≥ 1`. -/
abbrev VisitOK (n : ℕ) (e : C(ℝ, ℂ)) : Prop :=
  1 ≤ n ∧ ∀ q : ℚ, (n : ℝ) ≤ |(q : ℝ)| → 1 ≤ ‖e (q : ℝ)‖

theorem measurableSet_visitOK (n : ℕ) :
    MeasurableSet {p : Measure ℂ × C(ℝ, ℂ) | VisitOK n p.2} := by
  classical
  have h : {p : Measure ℂ × C(ℝ, ℂ) | VisitOK n p.2} =
      {_p : Measure ℂ × C(ℝ, ℂ) | 1 ≤ n} ∩
        ⋂ q : ℚ, {p : Measure ℂ × C(ℝ, ℂ) | (n : ℝ) ≤ |(q : ℝ)| → 1 ≤ ‖p.2 (q : ℝ)‖} := by
    ext p
    simp [VisitOK]
  rw [h]
  refine (MeasurableSet.const _).inter (MeasurableSet.iInter fun q => ?_)
  by_cases hq : (n : ℝ) ≤ |(q : ℝ)|
  · have : {p : Measure ℂ × C(ℝ, ℂ) | (n : ℝ) ≤ |(q : ℝ)| → 1 ≤ ‖p.2 (q : ℝ)‖} =
        {p : Measure ℂ × C(ℝ, ℂ) | 1 ≤ ‖p.2 (q : ℝ)‖} := by
      ext p
      simp [hq]
    rw [this]
    exact measurableSet_le measurable_const
      (measurable_norm.comp ((continuous_eval_const (q : ℝ)).measurable.comp measurable_snd))
  · have : {p : Measure ℂ × C(ℝ, ℂ) | (n : ℝ) ≤ |(q : ℝ)| → 1 ≤ ‖p.2 (q : ℝ)‖} = univ := by
      ext p
      simp [hq]
    rw [this]
    exact MeasurableSet.univ

/-- If `‖e‖ ≥ 1` at the rational times of modulus at least `n ≥ 1`, then it is so at all real times of modulus at
least `n`. -/
theorem one_le_norm_of_visitOK {n : ℕ} {e : C(ℝ, ℂ)} (h : VisitOK n e) {t : ℝ} (ht : (n : ℝ) ≤ |t|) :
    1 ≤ ‖e t‖ := by
  obtain ⟨hn, hq⟩ := h
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  by_contra hlt
  rw [not_le] at hlt
  have hopen : IsOpen {s : ℝ | ‖e s‖ < 1} := isOpen_lt (continuous_norm.comp e.continuous) continuous_const
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen t hlt
  rcases le_or_gt 0 t with ht0 | ht0
  · have htn : (n : ℝ) ≤ t := by rwa [abs_of_nonneg ht0] at ht
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < t + δ / 2 by linarith)
    have := hq q (by rw [abs_of_nonneg (by linarith)]; linarith)
    have hmem : (q : ℝ) ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    have := hball hmem
    simp only [mem_ofPred_eq] at this
    linarith [hq q (by rw [abs_of_nonneg (by linarith)]; linarith)]
  · have htn : (n : ℝ) ≤ -t := by rwa [abs_of_neg ht0] at ht
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t - δ / 2 < t by linarith)
    have hmem : (q : ℝ) ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    have := hball hmem
    simp only [mem_ofPred_eq] at this
    linarith [hq q (by rw [abs_of_neg (by linarith)]; linarith)]

/-- The index condition: the pair `(n, m)` (`n` the visit radius, `m` the final radius) satisfies the three
requirements, in terms of the signed mass clocks at the integer times `n`, `m`, `-n`, `-m`. -/
abbrev RadiusOK (g : ℂ → ℝ) (d : Bool → Measure ℂ × C(ℝ, ℂ) → ℝ) (L : ℝ) (p : Measure ℂ × C(ℝ, ℂ)) (n m : ℕ) : Prop :=
  VisitOK n p.2 ∧ n ≤ m ∧
    max (tiltClockAt g p n) (-tiltClockAt g p (-(n : ℝ))) + L - d true p ≤ clockAt p m ∧
    clockAt p (-(m : ℝ)) ≤ -max (tiltClockAt g p n) (-tiltClockAt g p (-(n : ℝ))) - L - d false p

theorem measurableSet_radiusOK {g : ℂ → ℝ} (hg : Measurable g) {d : Bool → Measure ℂ × C(ℝ, ℂ) → ℝ}
    (hd : ∀ b, Measurable (d b)) (L : ℝ) (n m : ℕ) :
    MeasurableSet {p | RadiusOK g d L p n m} := by
  classical
  have h : {p | RadiusOK g d L p n m} = {p : Measure ℂ × C(ℝ, ℂ) | VisitOK n p.2} ∩ ({_p | n ≤ m} ∩
      ({p | max (tiltClockAt g p n) (-tiltClockAt g p (-(n : ℝ))) + L - d true p ≤ clockAt p m} ∩
        {p | clockAt p (-(m : ℝ)) ≤ -max (tiltClockAt g p n) (-tiltClockAt g p (-(n : ℝ))) - L - d false p})) := by
    ext p
    simp [RadiusOK, and_assoc]
  rw [h]
  have hT : Measurable fun p : Measure ℂ × C(ℝ, ℂ) =>
      max (tiltClockAt g p n) (-tiltClockAt g p (-(n : ℝ))) :=
    (measurable_tiltClockAt hg n).max (measurable_tiltClockAt hg _).neg
  refine (measurableSet_visitOK n).inter ((MeasurableSet.const _).inter ?_)
  refine MeasurableSet.inter ?_ ?_
  · exact measurableSet_le ((hT.add_const L).sub (hd true)) (measurable_clockAt m)
  · exact measurableSet_le (measurable_clockAt _) ((hT.neg.sub_const L).sub (hd false))

/-- **A measurable radius for the agreement of the two clocks.** For a measurable `g` vanishing outside the open
unit disk and a window half-length `L`, there is a measurable function `R` of the pair `(μ, e)` such that for every
clock datum `(μ, e, φ)` with tilted parametrization `φ'`, a point `z` first visited by `e` at a time `≥ R (μ, e)`
(resp. `≤ -R (μ, e)`) is first visited by the tilted curve at the first visit time of the old curve shifted by the
offset `d₊` (resp. `d₋`), and the two curves recentred at `z` agree on `[-L, L]`. -/
theorem exists_measurable_windowRadius {g : ℂ → ℝ} (hg : Measurable g) (hg1 : ∀ z : ℂ, 1 ≤ ‖z‖ → g z = 0)
    (L : ℝ) :
    ∃ R : Measure ℂ × C(ℝ, ℂ) → ℝ, Measurable R ∧ (∀ p, 0 ≤ R p) ∧
      ∀ (μ : Measure ℂ) (e : C(ℝ, ℂ)) (φ φ' : ℝ ≃o ℝ), ClockDatum g μ e φ → IsTiltParam g μ e φ' →
        ∀ z : ℂ,
          (R (μ, e) ≤ firstHit e z →
            firstHit (timeChange e φ') z = firstHit (timeChange e φ) z + clockOffset g μ e true ∧
              ∀ t ∈ Icc (-L) L, timeChange e φ' (firstHit (timeChange e φ') z + t) =
                timeChange e φ (firstHit (timeChange e φ) z + t)) ∧
          (firstHit e z ≤ -R (μ, e) →
            firstHit (timeChange e φ') z = firstHit (timeChange e φ) z + clockOffset g μ e false ∧
              ∀ t ∈ Icc (-L) L, timeChange e φ' (firstHit (timeChange e φ') z + t) =
                timeChange e φ (firstHit (timeChange e φ) z + t)) := by
  classical
  obtain ⟨d, hdm, hd⟩ := exists_measurable_clockOffset hg
  set Q : Measure ℂ × C(ℝ, ℂ) → ℕ → Prop := fun p k =>
    RadiusOK g d L p (Nat.unpair k).1 (Nat.unpair k).2 ∨ ∀ j, ¬ RadiusOK g d L p (Nat.unpair j).1 (Nat.unpair j).2
    with hQ
  have hex : ∀ p, ∃ k, Q p k := fun p => by
    by_cases h : ∃ j, RadiusOK g d L p (Nat.unpair j).1 (Nat.unpair j).2
    · obtain ⟨j, hj⟩ := h
      exact ⟨j, Or.inl hj⟩
    · exact ⟨0, Or.inr fun j hj => h ⟨j, hj⟩⟩
  have hQm : ∀ k, MeasurableSet {p | Q p k} := fun k => by
    have : {p | Q p k} = {p | RadiusOK g d L p (Nat.unpair k).1 (Nat.unpair k).2} ∪
        ⋂ j, {p | ¬ RadiusOK g d L p (Nat.unpair j).1 (Nat.unpair j).2} := by
      ext p
      simp [hQ]
    rw [this]
    exact (measurableSet_radiusOK hg hdm L _ _).union
      (MeasurableSet.iInter fun j => (measurableSet_radiusOK hg hdm L _ _).compl)
  have hfind : Measurable fun p => Nat.find (hex p) := measurable_find hex hQm
  refine ⟨fun p => (((Nat.unpair (Nat.find (hex p))).2 : ℕ) : ℝ), ?_, fun p => Nat.cast_nonneg _, ?_⟩
  · exact (measurable_from_nat (f := fun m : ℕ => (m : ℝ))).comp
      ((measurable_from_nat (f := fun k : ℕ => (Nat.unpair k).2)).comp hfind)
  · intro μ e φ φ' H hφ' z
    have hfin := H.finiteOnCompacts
    have hfin' := H.isFiniteMeasureOnCompacts_tiltArea
    have hclock : ∀ u, clockAt (μ, e) u = φ.symm u := fun u => by
      unfold clockAt
      simp only [LatticeProb.finiteOnCompactsPart_eq_self]
      exact massClock_eq_symm_of_massParam μ e (fun u => e (φ u)) φ H.phi_zero (fun _ => rfl) H.area u
    have hclock' : ∀ u, tiltClockAt g (μ, e) u = φ'.symm u := fun u => by
      unfold tiltClockAt
      simp only [LatticeProb.finiteOnCompactsPart_eq_self]
      exact massClock_eq_symm_of_massParam (tiltArea g μ) e (fun u => e (φ' u)) φ' hφ'.1 (fun _ => rfl)
        hφ'.2 u
    -- a good pair exists
    obtain ⟨R₁, hR1pos, hR1⟩ := exists_radius_of_proper H.proper (isCompact_closedBall (0 : ℂ) 1)
    set n : ℕ := ⌈R₁⌉₊ with hn
    have hnR : R₁ ≤ n := Nat.le_ceil R₁
    have hn1 : 1 ≤ n := by
      have : (0 : ℝ) < n := lt_of_lt_of_le hR1pos hnR
      exact_mod_cast this
    have hvis : VisitOK n e :=
      ⟨hn1, fun q hq => by
        have := hR1 (q : ℝ) (hnR.trans hq)
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at this
        exact this.le⟩
    set T : ℝ := max (φ'.symm n) (-φ'.symm (-(n : ℝ))) with hT
    have hex2 : ∃ m : ℕ, RadiusOK g d L (μ, e) n m := by
      refine ⟨max n ⌈max (φ (T + L - clockOffset g μ e true))
        (-φ (-T - L - clockOffset g μ e false))⌉₊, hvis, le_max_left _ _, ?_, ?_⟩
      · have hm : φ (T + L - clockOffset g μ e true) ≤
            ((max n ⌈max (φ (T + L - clockOffset g μ e true))
              (-φ (-T - L - clockOffset g μ e false))⌉₊ : ℕ) : ℝ) := by
          have h1 := le_max_left (φ (T + L - clockOffset g μ e true)) (-φ (-T - L - clockOffset g μ e false))
          have h2 := Nat.le_ceil (max (φ (T + L - clockOffset g μ e true))
            (-φ (-T - L - clockOffset g μ e false)))
          have h3 : ((⌈max (φ (T + L - clockOffset g μ e true))
              (-φ (-T - L - clockOffset g μ e false))⌉₊ : ℕ) : ℝ) ≤
              ((max n ⌈max (φ (T + L - clockOffset g μ e true))
              (-φ (-T - L - clockOffset g μ e false))⌉₊ : ℕ) : ℝ) := by
            exact_mod_cast le_max_right _ _
          linarith
        rw [hclock, hd true μ e φ H, hclock' n, hclock' (-(n : ℝ))]
        exact φ.le_symm_apply.2 hm
      · have hm : -φ (-T - L - clockOffset g μ e false) ≤
            ((max n ⌈max (φ (T + L - clockOffset g μ e true))
              (-φ (-T - L - clockOffset g μ e false))⌉₊ : ℕ) : ℝ) := by
          have h1 := le_max_right (φ (T + L - clockOffset g μ e true)) (-φ (-T - L - clockOffset g μ e false))
          have h2 := Nat.le_ceil (max (φ (T + L - clockOffset g μ e true))
            (-φ (-T - L - clockOffset g μ e false)))
          have h3 : ((⌈max (φ (T + L - clockOffset g μ e true))
              (-φ (-T - L - clockOffset g μ e false))⌉₊ : ℕ) : ℝ) ≤
              ((max n ⌈max (φ (T + L - clockOffset g μ e true))
              (-φ (-T - L - clockOffset g μ e false))⌉₊ : ℕ) : ℝ) := by
            exact_mod_cast le_max_right _ _
          linarith
        rw [hclock, hd false μ e φ H, hclock' n, hclock' (-(n : ℝ))]
        exact φ.symm_apply_le.2 (by linarith)
    obtain ⟨m₀, hm₀⟩ := hex2
    have hk : ∃ k, RadiusOK g d L (μ, e) (Nat.unpair k).1 (Nat.unpair k).2 :=
      ⟨Nat.pair n m₀, by rwa [Nat.unpair_pair]⟩
    have hspec := Nat.find_spec (hex (μ, e))
    have hgood : RadiusOK g d L (μ, e) (Nat.unpair (Nat.find (hex (μ, e)))).1
        (Nat.unpair (Nat.find (hex (μ, e)))).2 := by
      rcases hspec with h | h
      · exact h
      · obtain ⟨k, hk⟩ := hk
        exact absurd hk (h k)
    set n' := (Nat.unpair (Nat.find (hex (μ, e)))).1
    set m' := (Nat.unpair (Nat.find (hex (μ, e)))).2
    obtain ⟨hv, hnm, hp, hm⟩ := hgood
    have hR0 : (0 : ℝ) < n' := by exact_mod_cast hv.1
    have hRvis : ∀ t : ℝ, (n' : ℝ) ≤ |t| → g (e t) = 0 := fun t ht =>
      hg1 _ (one_le_norm_of_visitOK hv ht)
    rw [hclock, hd true μ e φ H, hclock' n', hclock' (-(n' : ℝ))] at hp
    rw [hclock, hd false μ e φ H, hclock' n', hclock' (-(n' : ℝ))] at hm
    exact H.window_eq_of_radius hφ' L hR0 hRvis (by exact_mod_cast hnm)
      (φ.le_symm_apply.1 hp) (by
        have := φ.symm_apply_le.1 (show φ.symm (-(m' : ℝ)) ≤ _ from hm)
        linarith) z

end Measurable

end MatedCRT.ZeroConePolygonal
