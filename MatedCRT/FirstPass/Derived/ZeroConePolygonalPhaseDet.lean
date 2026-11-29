import MatedCRT.FirstPass.Derived.ZeroConePolygonalPhaseObs
import MatedCRT.FirstPass.Derived.ZeroConePolygonalPhaseClock

/-!
# The deterministic comparison of the two clocks at a root

For a curve `e` with the two time changes `φ` (the mass clock of `μ`) and `φ'` (the one of the tilted measure `e^g μ`),
the curves `q = e ∘ φ` and `q' = e ∘ φ'` are related by `ClockDatum.eventually_window_eq`: for the roots `z` whose
first visit time by `e` is beyond a radius `R` in the time half `b`, the first visit times differ by the offset of the
tail `b`, and the two curves recentred at `z` agree on `[-L, L]`. This file packages the conclusion
(`WindowAgree`), deduces the equality of the recentred curves and of the windows of their normalizations
(`curveWindow_curveNormalize_eq`), and shows that a root of one time half which is neither in the compact image
`e[-R, R]` nor in the other time half has its first visit time beyond `R` (`le_firstHit_of_mem_true`,
`firstHit_le_of_mem_false`).
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology

noncomputable section

namespace MatedCRT.ZeroConePolygonal

open MatedCRTHarmonic.MatedCRT (firstHit)

/-- **The conclusion of `eventually_window_eq` at the radius `R`**: for the roots `z` with `R ≤ firstHit e z` (resp.
`firstHit e z ≤ -R`) the first visit time of the tilted curve is that of the old curve plus the offset of the time
tail, and the two curves recentred at `z` agree on `[-L, L]`. -/
def WindowAgree (g : ℂ → ℝ) (μ : Measure ℂ) (e : C(ℝ, ℂ)) (φ φ' : ℝ ≃o ℝ) (L R : ℝ) : Prop :=
  ∀ z : ℂ,
    (R ≤ firstHit e z →
      firstHit (timeChange e φ') z = firstHit (timeChange e φ) z + clockOffset g μ e true ∧
        ∀ t ∈ Icc (-L) L, timeChange e φ' (firstHit (timeChange e φ') z + t) =
          timeChange e φ (firstHit (timeChange e φ) z + t)) ∧
    (firstHit e z ≤ -R →
      firstHit (timeChange e φ') z = firstHit (timeChange e φ) z + clockOffset g μ e false ∧
        ∀ t ∈ Icc (-L) L, timeChange e φ' (firstHit (timeChange e φ') z + t) =
          timeChange e φ (firstHit (timeChange e φ) z + t))

/-- **The recentred curves agree on the window.** -/
theorem recenterAt_eq_of_windowAgree {g : ℂ → ℝ} {μ : Measure ℂ} {e : C(ℝ, ℂ)} {φ φ' : ℝ ≃o ℝ} {L R : ℝ}
    (h : WindowAgree g μ e φ φ' L R) (b : Bool) {z : ℂ}
    (hz : (b = true → R ≤ firstHit e z) ∧ (b = false → firstHit e z ≤ -R)) :
    firstHit (timeChange e φ') z = firstHit (timeChange e φ) z + clockOffset g μ e b ∧
      ∀ t ∈ Icc (-L) L, recenterAt z (timeChange e φ') t = recenterAt z (timeChange e φ) t := by
  have key : firstHit (timeChange e φ') z = firstHit (timeChange e φ) z + clockOffset g μ e b ∧
      ∀ t ∈ Icc (-L) L, timeChange e φ' (firstHit (timeChange e φ') z + t) =
        timeChange e φ (firstHit (timeChange e φ) z + t) := by
    cases b
    · exact (h z).2 (hz.2 rfl)
    · exact (h z).1 (hz.1 rfl)
  refine ⟨key.1, fun t ht => ?_⟩
  have := key.2 t ht
  simp only [recenterAt, curveSimilarityPullback_apply, curveTimeTranslate_apply]
  rw [add_comm t, add_comm t, this]

/-- **A root of the future half outside the compact image `e[-R, R]` and the past half is visited first after
the time `R`.** -/
theorem le_firstHit_of_mem_true {e : C(ℝ, ℂ)} {R : ℝ} {z : ℂ} (hz : z ∈ e '' Ici 0)
    (hz1 : z ∉ e '' Iic 0) (hz2 : z ∉ e '' Icc (-R) R) : R ≤ firstHit e z := by
  obtain ⟨t₀, ht₀, hzt₀⟩ := hz
  refine le_csInf ⟨t₀, hzt₀⟩ fun t ht => ?_
  have ht0 : 0 ≤ t := by
    by_contra hneg
    exact hz1 ⟨t, le_of_lt (not_le.1 hneg), ht⟩
  by_contra hlt
  exact hz2 ⟨t, ⟨by linarith, (not_le.1 hlt).le⟩, ht⟩

/-- **A root of the past half outside the compact image `e[-R, R]` is visited first before the time `-R`**, for a
proper curve. -/
theorem firstHit_le_of_mem_false {e : C(ℝ, ℂ)} (he : Tendsto e (cocompact ℝ) (cocompact ℂ)) {R : ℝ}
    (hR : 0 ≤ R) {z : ℂ} (hz : z ∈ e '' Iic 0) (hz2 : z ∉ e '' Icc (-R) R) : firstHit e z ≤ -R := by
  obtain ⟨t₀, ht₀, hzt₀⟩ := hz
  obtain ⟨R₀, hR₀pos, hR₀⟩ := exists_radius_of_proper he (isCompact_singleton (x := z))
  have hbdd : BddBelow {t : ℝ | e t = z} := by
    refine ⟨-R₀, fun t ht => ?_⟩
    by_contra hlt
    have hlt' : t < -R₀ := not_le.1 hlt
    have habs : R₀ ≤ |t| := by
      rw [abs_of_neg (by linarith)]
      linarith
    exact hR₀ t habs (Set.mem_singleton_iff.2 ht)
  have ht₀' : t₀ ≤ -R := by
    by_contra hlt
    exact hz2 ⟨t₀, ⟨(not_le.1 hlt).le, le_trans (show t₀ ≤ 0 from ht₀) hR⟩, hzt₀⟩
  exact (csInf_le hbdd hzt₀).trans ht₀'

/-- **The windows of the normalizations of two curves agreeing on `[-L', L']`, `1 ≤ L'`, `L ≤ L'`, agree.** -/
theorem curveWindow_curveNormalize_eq {x x' : C(ℝ, ℂ)} {L L' : ℝ} (hL' : 1 ≤ L') (hLL' : L ≤ L')
    (hx : ∀ t ∈ Icc (-L') L', x t = x' t) :
    curveWindow L (curveNormalize x) = curveWindow L (curveNormalize x') := by
  have hscale : curveScale x = curveScale x' := by
    unfold curveScale
    refine iSup_congr fun p => ?_
    rw [hx p.1 ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩,
      hx p.2 ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩]
  funext t
  simp only [curveWindow, curveNormalize, hscale, ContinuousMap.smul_apply]
  rw [hx t ⟨by linarith [t.2.1], by linarith [t.2.2]⟩]

end MatedCRT.ZeroConePolygonal
