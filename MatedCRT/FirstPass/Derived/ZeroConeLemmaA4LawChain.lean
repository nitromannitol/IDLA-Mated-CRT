import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawCertRoot
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawFubini
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawTV
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawDilation

/-!
# The chain of total variation estimates for the law clause of Lemma A.4

The steps of the proof of the law clause of Gwynne–Miller–Sheffield (arXiv:1705.11161, Lemma A.4, p. 38) for the
approximating field `H = X + A (1 + v)` with base point `w` uniform in the box, as `A → ∞`:

* the field seen from `w`, normalized by the mass at `w`, converges in total variation on every ball to the
  `0`-quantum cone normalized by the mass at the origin (from the convergence of the circle-average rerootings and
  the locality of the mass rooting at the origin);
* the base point `w` and the uniform point `w'` of its capped square give laws within `2 P(capGood fails)`;
* off a small event, the rooting at `w'` is the rooting of the rerooted field at the uniform point of its capped
  square at the origin for the transported dyadic system, which is again uniform and independent.

## Main statements

* `ZeroConeLaw.tvDist_map_le_of_eqOn`, `ZeroConeLaw.eq_of_tvDist_eq_zero`: two facts on total variation.
* `ZeroConeLaw.map_simCoord_eq`: the transport of the dyadic system preserves the product law.
* `ZeroConeLaw.tvDist_cellPoint_simCoord_le`: the rooting at `w'` and the rooting of the rerooted field at the
  point of its capped square at the origin, for the transported system, give laws within the probability of the
  bad event.
* `ZeroConeLaw.tendsto_tvDist_massRoot_boxPoint`: the field normalized by the mass at the base point converges in
  total variation on every ball.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace MatedCRT.ZeroConeLaw

open MatedCRTHarmonic MatedCRTHarmonic.MatedCRT
open ZeroConeRoot (DyCoord uniformDyadicLaw unifSquareLaw)
open ConeAreaCovariance (goodSet areaMap)
open LatticeProb.DyadicOffset (IsCompatible)
open QuantumZipper.TV (tvDist)
open Fubini (measurable_approxField measurable_cellPointRoot)

/-! ### Two facts on total variation -/

/-- **Two maps that agree off an event** have laws within the probability of the event in total variation. -/
theorem tvDist_map_le_of_eqOn {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {Φ Ψ : α → β} (hΦ : Measurable Φ) (hΨ : Measurable Ψ) {E : Set α} (h : ∀ x ∈ E, Φ x = Ψ x) :
    tvDist (μ.map Φ) (μ.map Ψ) ≤ μ Eᶜ := by
  have key : ∀ Φ Ψ : α → β, Measurable Φ → Measurable Ψ → (∀ x ∈ E, Φ x = Ψ x) →
      ∀ s, MeasurableSet s → μ.map Φ s - μ.map Ψ s ≤ μ Eᶜ := by
    intro Φ Ψ hΦ hΨ h s hs
    rw [Measure.map_apply hΦ hs, Measure.map_apply hΨ hs, tsub_le_iff_left]
    calc μ (Φ ⁻¹' s) ≤ μ (Ψ ⁻¹' s ∪ Eᶜ) := measure_mono fun x hx => by
          by_cases hxE : x ∈ E
          · left
            show Ψ x ∈ s
            rw [← h x hxE]
            exact hx
          · exact Or.inr hxE
      _ ≤ μ (Ψ ⁻¹' s) + μ Eᶜ := measure_union_le _ _
  exact iSup_le fun s => iSup_le fun hs => sup_le (key Φ Ψ hΦ hΨ h s hs)
    (key Ψ Φ hΨ hΦ (fun x hx => (h x hx).symm) s hs)

/-- Finite measures at total variation distance `0` are equal. -/
theorem eq_of_tvDist_eq_zero {α : Type*} [MeasurableSpace α] {μ ν : Measure α} (h : tvDist μ ν = 0) :
    μ = ν := by
  ext s hs
  have h1 : μ s - ν s = 0 := nonpos_iff_eq_zero.1 ((QuantumZipper.TV.le_tvDist (μ := μ) (ν := ν) hs).trans_eq h)
  have h2 : ν s - μ s = 0 := nonpos_iff_eq_zero.1 ((QuantumZipper.TV.le_tvDist' (μ := μ) (ν := ν) hs).trans_eq h)
  exact le_antisymm (tsub_eq_zero_iff_le.1 h1) (tsub_eq_zero_iff_le.1 h2)

/-! ### Transport of the dyadic system -/

/-- **The transport of the dyadic system preserves the product law**: for measurable `c` and `w`, replacing the
system `D` by `simCoord (c x) (w x) D` does not change the law of `(x, D, U)`. -/
theorem map_simCoord_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) [SFinite μ]
    {c : α → ℝ} {w : α → ℂ} (hc : Measurable c) (hw : Measurable w) {G : α × DyCoord × (ℝ × ℝ) → β}
    (hG : Measurable G) :
    ((μ.prod uniformDyadicLaw).prod unifSquareLaw).map (fun z => G (z.1.1, simCoord (c z.1.1) (w z.1.1) z.1.2, z.2)) =
      (μ.prod (uniformDyadicLaw.prod unifSquareLaw)).map G := by
  have h1 := measurePreserving_simCoord (μ := μ) hc hw
  have h2 := h1.prod (MeasurePreserving.id unifSquareLaw)
  have h3 := measurePreserving_prodAssoc μ uniformDyadicLaw unifSquareLaw
  have e : (fun z : (α × DyCoord) × (ℝ × ℝ) => G (z.1.1, simCoord (c z.1.1) (w z.1.1) z.1.2, z.2)) =
      (G ∘ MeasurableEquiv.prodAssoc) ∘ Prod.map (fun p : α × DyCoord => (p.1, simCoord (c p.1) (w p.1) p.2)) id := by
    funext z
    rfl
  rw [e, ← Measure.map_map (hG.comp MeasurableEquiv.prodAssoc.measurable) h2.measurable, h2.map_eq,
    ← Measure.map_map hG MeasurableEquiv.prodAssoc.measurable, h3.map_eq]

/-! ### Rooting at the uniform point of the capped square, transported to the origin -/

/-- The rooting at the uniform point of the capped-square cell at the origin. -/
theorem measurable_sampleRoot (γ : ℝ) (m : ℝ≥0∞) :
    Measurable fun x : Field × DyCoord × (ℝ × ℝ) =>
      massRoot γ x.1 (cellPoint (cellAt (areaMap γ x.1) x.2.1 m 0) x.2.2) := by
  have h1 : Measurable fun x : Field × DyCoord × (ℝ × ℝ) => x.1 := measurable_fst
  have hA : Measurable fun x : Field × DyCoord × (ℝ × ℝ) => areaMap γ x.1 :=
    (ConeAreaCovariance.measurable_areaMap γ).comp h1
  have hD : Measurable fun x : Field × DyCoord × (ℝ × ℝ) => x.2.1 := measurable_snd.fst
  have hU : Measurable fun x : Field × DyCoord × (ℝ × ℝ) => x.2.2 := measurable_snd.snd
  have h0 : Measurable fun _ : Field × DyCoord × (ℝ × ℝ) => (0 : ℂ) := measurable_const
  have hc : Measurable fun x : Field × DyCoord × (ℝ × ℝ) => cellAt (areaMap γ x.1) x.2.1 m 0 := by
    have h := (measurable_cellAt m).comp (hA.prodMk (hD.prodMk h0))
    simp only [Function.comp_def] at h
    exact h
  have hp : Measurable fun x : Field × DyCoord × (ℝ × ℝ) => cellPoint (cellAt (areaMap γ x.1) x.2.1 m 0) x.2.2 := by
    have h := measurable_cellPoint.comp (hc.prodMk hU)
    simp only [Function.comp_def] at h
    exact h
  exact measurable_massRoot_comp γ h1 hp

/-- The good event for the transport of the rooting at the uniform point of the capped square. -/
def transportGood (γ : ℝ) (m : ℝ≥0∞) (A : ℝ) (z : ((Field × (ℝ × ℝ) × ℝ) × DyCoord) × (ℝ × ℝ)) : Prop :=
  capGood γ m A z.1 ∧ IsCompatible z.1.2.2.1 ∧ IsCompatible z.1.2.2.2 ∧ approxField A z.1.1 ∈ goodSet γ ∧
    0 < massScale γ (approxField A z.1.1) (boxPoint z.1.1.2.1) ∧
    0 < massScale γ (approxField A z.1.1)
      (cellPoint (cellAt (areaMap γ (approxField A z.1.1)) z.1.2 m (boxPoint z.1.1.2.1)) z.2)

/-- On the good event, the rooting at the uniform point `w'` of the capped square of the base point `w` is the
rooting of the field rerooted at `w` at the uniform point of its capped square at the origin, for the transported
system `c⁻¹ (𝒟 − w)` (`massRoot_cellPoint_eq`). -/
theorem massRoot_cellPoint_eq_of_transportGood {γ : ℝ} (hγ : γ ≠ 0) {m : ℝ≥0∞} {A : ℝ}
    {z : ((Field × (ℝ × ℝ) × ℝ) × DyCoord) × (ℝ × ℝ)} (hz : transportGood γ m A z) :
    massRoot γ (approxField A z.1.1)
        (cellPoint (cellAt (areaMap γ (approxField A z.1.1)) z.1.2 m (boxPoint z.1.1.2.1)) z.2) =
      massRoot γ (massRoot γ (approxField A z.1.1) (boxPoint z.1.1.2.1))
        (cellPoint (cellAt (areaMap γ (massRoot γ (approxField A z.1.1) (boxPoint z.1.1.2.1)))
          (simCoord (massScale γ (approxField A z.1.1) (boxPoint z.1.1.2.1)) (boxPoint z.1.1.2.1) z.1.2) m 0)
          z.2) := by
  obtain ⟨⟨hoff, S, hS, -⟩, h₁, h₂, hg, hc, hpos⟩ := hz
  exact massRoot_cellPoint_eq hγ hg h₁ h₂ hoff hS hc z.2 hpos

/-- **The rooting at `w'` and the transported rooting at the origin** give laws within the probability of the
complement of the good event, in total variation. -/
theorem tvDist_cellPoint_simCoord_le {γ : ℝ} (hγ : γ ≠ 0) (m : ℝ≥0∞) (A r : ℝ)
    (μ : Measure (Field × (ℝ × ℝ) × ℝ)) :
    tvDist
      (((μ.prod uniformDyadicLaw).prod unifSquareLaw).map fun z =>
        LQGMetric.restrictTo (ballOpen r) (massRoot γ (approxField A z.1.1)
          (cellPoint (cellAt (areaMap γ (approxField A z.1.1)) z.1.2 m (boxPoint z.1.1.2.1)) z.2)))
      (((μ.prod uniformDyadicLaw).prod unifSquareLaw).map fun z =>
        LQGMetric.restrictTo (ballOpen r) (massRoot γ (massRoot γ (approxField A z.1.1) (boxPoint z.1.1.2.1))
          (cellPoint (cellAt (areaMap γ (massRoot γ (approxField A z.1.1) (boxPoint z.1.1.2.1)))
            (simCoord (massScale γ (approxField A z.1.1) (boxPoint z.1.1.2.1)) (boxPoint z.1.1.2.1) z.1.2) m 0)
            z.2))) ≤
      ((μ.prod uniformDyadicLaw).prod unifSquareLaw) {z | transportGood γ m A z}ᶜ := by
  have hH : Measurable fun z : ((Field × (ℝ × ℝ) × ℝ) × DyCoord) × (ℝ × ℝ) => approxField A z.1.1 :=
    (measurable_approxField A).comp measurable_fst.fst
  have hw : Measurable fun z : ((Field × (ℝ × ℝ) × ℝ) × DyCoord) × (ℝ × ℝ) => boxPoint z.1.1.2.1 :=
    measurable_boxPoint.comp measurable_fst.fst.snd.fst
  have hΦ := (LQGMetric.measurable_restrictTo (ballOpen r)).comp
    (measurable_massRoot_comp γ hH (measurable_cellPointRoot γ m A))
  have hF := measurable_massRoot_comp γ hH hw
  have hcs : Measurable fun z : ((Field × (ℝ × ℝ) × ℝ) × DyCoord) × (ℝ × ℝ) =>
      massScale γ (approxField A z.1.1) (boxPoint z.1.1.2.1) := by
    have h := (measurable_massScale γ).comp (hH.prodMk hw)
    simp only [Function.comp_def] at h
    exact h
  have hD : Measurable fun z : ((Field × (ℝ × ℝ) × ℝ) × DyCoord) × (ℝ × ℝ) =>
      simCoord (massScale γ (approxField A z.1.1) (boxPoint z.1.1.2.1)) (boxPoint z.1.1.2.1) z.1.2 := by
    have h := (measurable_simCoord_uncurry (α := ((Field × (ℝ × ℝ) × ℝ) × DyCoord) × (ℝ × ℝ)) hcs hw).comp
      (f := fun z : ((Field × (ℝ × ℝ) × ℝ) × DyCoord) × (ℝ × ℝ) => (z, z.1.2)) (measurable_id.prodMk
        measurable_fst.snd)
    simp only [Function.comp_def] at h
    exact h
  have hΨ := (LQGMetric.measurable_restrictTo (ballOpen r)).comp ((measurable_sampleRoot γ m).comp
    (f := fun z : ((Field × (ℝ × ℝ) × ℝ) × DyCoord) × (ℝ × ℝ) =>
      (massRoot γ (approxField A z.1.1) (boxPoint z.1.1.2.1),
        simCoord (massScale γ (approxField A z.1.1) (boxPoint z.1.1.2.1)) (boxPoint z.1.1.2.1) z.1.2, z.2))
    (hF.prodMk (hD.prodMk measurable_snd)))
  simp only [Function.comp_def] at hΦ hΨ
  exact tvDist_map_le_of_eqOn hΦ hΨ fun z hz =>
    congrArg (LQGMetric.restrictTo (ballOpen r)) (massRoot_cellPoint_eq_of_transportGood hγ hz)

/-! ### The field normalized by the mass at the base point -/

/-- The mass rooting at the origin of the field rerooted at `w` by the circle-average embedding is the mass rooting
of the field at `w` (`massRoot_lqgSimilarityField`). -/
theorem massRoot_reroot_zero {γ : ℝ} (hγ : γ ≠ 0) {H : Field} (hH : H ∈ goodSet γ) {w : ℂ}
    (hpos : 0 < massScale γ H w) : massRoot γ (reroot γ H w) 0 = massRoot γ H w := by
  have h := massRoot_lqgSimilarityField hγ hH (embScale_pos γ H w) w 0 (by rwa [mul_zero, zero_add])
  rw [mul_zero, zero_add] at h
  exact h

/-- The rerooting at the base point of the approximating field is measurable. -/
theorem measurable_reroot_approxField (γ A : ℝ) :
    Measurable fun x : Field × (ℝ × ℝ) × ℝ => reroot γ (approxField A x) (boxPoint x.2.1) := by
  have hw : Measurable fun x : Field × (ℝ × ℝ) × ℝ => boxPoint x.2.1 := measurable_boxPoint.comp measurable_snd.fst
  have h := (measurable_reroot γ).comp ((measurable_approxField A).prodMk hw)
  simp only [Function.comp_def] at h
  exact h

/-- The mass rooting at the base point of the approximating field, restricted to `B_r(0)`, is measurable. -/
theorem measurable_restrictTo_massRoot_approxField (γ A r : ℝ) :
    Measurable fun x : Field × (ℝ × ℝ) × ℝ =>
      LQGMetric.restrictTo (ballOpen r) (massRoot γ (approxField A x) (boxPoint x.2.1)) := by
  have hw : Measurable fun x : Field × (ℝ × ℝ) × ℝ => boxPoint x.2.1 := measurable_boxPoint.comp measurable_snd.fst
  exact (LQGMetric.measurable_restrictTo (ballOpen r)).comp
    (measurable_massRoot_comp γ (measurable_approxField A) hw)

/-- The rooting at the base point and the rooting at the origin of the rerooted field give laws within the
probability that the mass radius at the base point vanishes. -/
theorem tvDist_massRoot_reroot_le {γ : ℝ} (hγ : γ ≠ 0) {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω')
    (X₀' : Ω' → Field) (A r : ℝ) (hgoodA : ∀ᵐ x ∂approxLaw P' X₀', approxField A x ∈ goodSet γ) :
    tvDist ((approxLaw P' X₀').map fun x =>
        LQGMetric.restrictTo (ballOpen r) (massRoot γ (approxField A x) (boxPoint x.2.1)))
      (((approxLaw P' X₀').map fun x => reroot γ (approxField A x) (boxPoint x.2.1)).map (rootObs γ r)) ≤
      approxLaw P' X₀' {x | ¬ 0 < massScale γ (approxField A x) (boxPoint x.2.1)} := by
  rw [Measure.map_map (measurable_rootObs γ r) (measurable_reroot_approxField γ A)]
  refine (tvDist_map_le_of_eqOn (E := {x | approxField A x ∈ goodSet γ ∧
      0 < massScale γ (approxField A x) (boxPoint x.2.1)}) (measurable_restrictTo_massRoot_approxField γ A r)
    ((measurable_rootObs γ r).comp (measurable_reroot_approxField γ A)) fun x hx => ?_).trans ?_
  · show _ = LQGMetric.restrictTo (ballOpen r) (massRoot γ (reroot γ (approxField A x) (boxPoint x.2.1)) 0)
    rw [massRoot_reroot_zero hγ hx.1 hx.2]
  · calc approxLaw P' X₀' {x | approxField A x ∈ goodSet γ ∧ 0 < massScale γ (approxField A x) (boxPoint x.2.1)}ᶜ
        ≤ approxLaw P' X₀' ({x | ¬ approxField A x ∈ goodSet γ} ∪
            {x | ¬ 0 < massScale γ (approxField A x) (boxPoint x.2.1)}) := by
          refine measure_mono fun x hx => ?_
          simp only [mem_compl_iff, mem_ofPred_eq, not_and_or] at hx
          exact hx
      _ ≤ approxLaw P' X₀' {x | ¬ approxField A x ∈ goodSet γ} +
            approxLaw P' X₀' {x | ¬ 0 < massScale γ (approxField A x) (boxPoint x.2.1)} := measure_union_le _ _
      _ = _ := by rw [ae_iff.1 hgoodA, zero_add]

/-- **The field normalized by the mass at the base point converges** in total variation on every ball, as
`A → ∞`, to the `0`-quantum cone normalized by the mass at the origin: the rerooted fields converge on every ball
(`tendsto_tvDist_restrict_reroot`), and the rooting at the origin is local with high probability
(`tendsto_tvDist_map_rootObs`). -/
theorem tendsto_tvDist_massRoot_boxPoint (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) {Ω' : Type} [MeasurableSpace Ω']
    (P' : Measure Ω') (X₀' : Ω' → Field) (b b' : ℝ≥0 → Ω' → ℝ) (hP : IsProbabilityMeasure P')
    (hX : LQGMetric.IsWholePlaneGFF X₀' P') (hb : IsBrownianReal b P') (hb' : IsBrownianReal b' P')
    (hXbb : IndepFun X₀' (fun ω => ((fun t => b t ω), (fun t => b' t ω))) P')
    (hbb' : IndepFun (fun ω t => b t ω) (fun ω t => b' t ω) P')
    (hgoodA : ∀ A : ℝ, ∀ᵐ x ∂approxLaw P' X₀', approxField A x ∈ goodSet γ)
    (hposA : Tendsto (fun A : ℝ => approxLaw P' X₀' {x | ¬ 0 < massScale γ (approxField A x) (boxPoint x.2.1)})
      atTop (𝓝 0))
    (hgood0 : ∀ᵐ f ∂P'.map (zeroConeFieldOf γ X₀' b b'), f ∈ goodSet γ)
    (hpos0 : ∀ᵐ f ∂P'.map (zeroConeFieldOf γ X₀' b b'), 0 < massScale γ f 0) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun A : ℝ => tvDist ((approxLaw P' X₀').map fun x =>
        LQGMetric.restrictTo (ballOpen r) (massRoot γ (approxField A x) (boxPoint x.2.1)))
      (((P'.map (zeroConeFieldOf γ X₀' b b')).map fun f => massRoot γ f 0).map
        (LQGMetric.restrictTo (ballOpen r)))) atTop (𝓝 0) := by
  have hγ0 : γ ≠ 0 := hγ.1.ne'
  have : IsProbabilityMeasure P' := hP
  have : IsProbabilityMeasure (wpLaw P' X₀') := isProbabilityMeasure_wpLaw
  have : IsProbabilityMeasure (approxLaw P' X₀') := by
    unfold approxLaw
    infer_instance
  have : IsProbabilityMeasure (P'.map (zeroConeFieldOf γ X₀' b b')) := inferInstance
  have : ∀ A : ℝ, IsProbabilityMeasure
      ((approxLaw P' X₀').map fun x => reroot γ (approxField A x) (boxPoint x.2.1)) :=
    fun A => inferInstance
  have hgoodR : ∀ A : ℝ, ∀ᵐ g ∂(approxLaw P' X₀').map (fun x => reroot γ (approxField A x) (boxPoint x.2.1)),
      g ∈ goodSet γ := by
    intro A
    refine (ae_map_iff (measurable_reroot_approxField γ A).aemeasurable
      (ConeAreaCovariance.measurableSet_goodSet γ)).2 ?_
    filter_upwards [hgoodA A] with x hx
    exact lqgSimilarityField_mem_goodSet hγ0 hx (embScale_pos γ _ _) _
  have hT : ∀ k : ℕ, Tendsto (fun A : ℝ => tvDist
      (((approxLaw P' X₀').map fun x => reroot γ (approxField A x) (boxPoint x.2.1)).map
        (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3))))
      ((P'.map (zeroConeFieldOf γ X₀' b b')).map (LQGMetric.restrictTo (ballOpen ((k : ℝ) + 3))))) atTop (𝓝 0) := by
    intro k
    refine (tendsto_tvDist_restrict_reroot γ hγ P' X₀' b b' hP hX hb hb' hXbb hbb' (r := (k : ℝ) + 3)
      (by positivity)).congr fun A => ?_
    rw [Measure.map_map (LQGMetric.measurable_restrictTo _) (measurable_reroot_approxField γ A)]
    rfl
  have hW := tendsto_tvDist_map_rootObs hγ0 hr hgoodR hgood0 hpos0 hT
  have hm0 : Measurable fun f : Field => massRoot γ f 0 := measurable_massRoot_comp γ measurable_id measurable_const
  have htgt : (P'.map (zeroConeFieldOf γ X₀' b b')).map (rootObs γ r) =
      ((P'.map (zeroConeFieldOf γ X₀' b b')).map fun f => massRoot γ f 0).map (LQGMetric.restrictTo (ballOpen r)) := by
    rw [Measure.map_map (LQGMetric.measurable_restrictTo _) hm0]
    rfl
  rw [htgt] at hW
  have hsum := hposA.add hW
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le) fun A => ?_
  exact QuantumZipper.TV.tvDist_triangle.trans (add_le_add (tvDist_massRoot_reroot_le hγ0 P' X₀' A r (hgoodA A))
    le_rfl)

end MatedCRT.ZeroConeLaw
