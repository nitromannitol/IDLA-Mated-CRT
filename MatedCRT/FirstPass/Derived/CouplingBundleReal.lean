import MatedCRT.FirstPass.Derived.MatingOfTreesCouplingReal
import MatedCRT.FirstPass.Derived.CanonicalOfCouplingBundle

/-!
# The coupling bundle on a standard Borel sample space gives the bundle on `ℝ`

`closed_1_4_and_1_6_canonical_of_couplingBundle` asks, for every `0 < γ < 2`, for one mating-of-trees coupling on the
sample space `ℝ` with its code law, the Jordan frontiers of the windows of its area-parametrized curve, and one pair of
versions of the cone field and of the curve with the stationarity and the independence of the past and future
intrinsic wedges. This file transports that whole bundle from a standard Borel sample space to `ℝ` along a measurable
embedding `f`: the coupling is transported with its variables exposed
(`exists_isMatingOfTreesCoupling_real_embedding`), and each clause of the bundle is a statement about the law of the
variables or an almost sure statement, so it passes through `f` (`MeasurableEmbedding.map_apply`,
`MeasurableEmbedding.ae_map_iff`, which hold for all sets and all predicates).

## Main statements

* `exists_isMatingOfTreesCoupling_real_embedding`: a coupling on a standard Borel space gives one on `ℝ` along a
  measurable embedding, with the transported variables.
* `CouplingBundle ν γ Ω`: the bundle at `γ` on the sample space `Ω`.
* `couplingBundle_real_of_standardBorel`: the bundle on a standard Borel space gives the bundle on `ℝ`.
* `closed_1_4_and_1_6_canonical_of_standardBorelBundle`: Theorems 1.4 and 1.6 at `ProbeMi.canonicalSLEModel ν` from
  one bundle per `γ` on a standard Borel sample space.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open _root_.MatedCRTHarmonic _root_.MatedCRTHarmonic.MatedCRT
open scoped NNReal

open MatedCRT.GMS310Transfer

namespace MatedCRT.FirstPass.Derived

/-- **A coupling on a standard Borel space gives a coupling on `ℝ` along a measurable embedding, with the transported
variables.** The data `V` of the coupling is extended along a measurable embedding `f : Ω → ℝ`; the variables on `ℝ`
are the coordinates of the extension, they agree with the original variables along `f` (the Brownian paths and the
phase only almost surely: they are regular versions), and the coupling holds under `P.map f`. Adapted from
`exists_isMatingOfTreesCoupling_real_of_standardBorel`, whose proof it reuses with the variables exposed. -/
theorem exists_isMatingOfTreesCoupling_real_embedding {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} {γ : ℝ} {X X₀ hIG₀ : Ω → Field} {B B' B₀ B₀' : ℝ≥0 → Ω → ℝ} {U : Ω → ℝ}
    {ηL η η₀ : Ω → C(ℝ, ℂ)} {bm : Ω → Path2}
    (hC : IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm) :
    ∃ f : Ω → ℝ, MeasurableEmbedding f ∧
      ∃ (X' X₀' hIG' : ℝ → Field) (C C' C₀ C₀' : ℝ≥0 → ℝ → ℝ) (U' : ℝ → ℝ)
        (ηL' η' η₀' : ℝ → C(ℝ, ℂ)) (bm' : ℝ → Path2),
        IsMatingOfTreesCoupling γ (P.map f) X' X₀' hIG' C C' C₀ C₀' U' ηL' η' η₀' bm' ∧
        (∀ ω, X' (f ω) = X ω ∧ X₀' (f ω) = X₀ ω ∧ hIG' (f ω) = hIG₀ ω ∧ ηL' (f ω) = ηL ω ∧
          η' (f ω) = η ω ∧ η₀' (f ω) = η₀ ω ∧ bm' (f ω) = bm ω) ∧
        ∀ᵐ ω ∂P, (∀ t, C t (f ω) = B t ω) ∧ (∀ t, C' t (f ω) = B' t ω) ∧ (∀ t, C₀ t (f ω) = B₀ t ω) ∧
          (∀ t, C₀' t (f ω) = B₀' t ω) ∧ U' (f ω) = U ω := by
  obtain ⟨V, hV, hCV, hcoord, hae⟩ := hC.exists_couplingData
  obtain ⟨f, hf⟩ := exists_measurableEmbedding_real (α := Ω)
  have : IsProbabilityMeasure P := hC.isProbabilityMeasure
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  obtain ⟨V', hV', hV'f⟩ := hf.exists_measurable_extend hV fun _ => ⟨V (Classical.arbitrary Ω)⟩
  have hVf : ∀ ω, V' (f ω) = V ω := fun ω => congrFun hV'f ω
  refine ⟨f, hf, fun x => (V' x).X, fun x => (V' x).X₀, fun x => (V' x).hIG, fun t x => (V' x).B t,
    fun t x => (V' x).B' t, fun t x => (V' x).B₀ t, fun t x => (V' x).B₀' t, fun x => (V' x).U,
    fun x => (V' x).ηL, fun x => (V' x).η, fun x => (V' x).η₀, fun x => (V' x).bm,
    isCouplingData_map_of_measurableEmbedding hCV hV hf hV' hVf, fun ω => ?_, ?_⟩
  · simp only [hVf]
    exact hcoord ω
  · filter_upwards [hae] with ω h
    simp only [hVf]
    exact h

/-- **The bundle of the coupling at `γ` on the sample space `Ω`**: a mating-of-trees coupling on `Ω` with the code law
`ν (16 / γ²)`, the Jordan frontiers of the windows of its area-parametrized curve, and one pair of measurable
versions of the cone field and of the curve with the stationarity and the independence of the past and future
intrinsic curve-decorated wedges. -/
abbrev CouplingBundle (ν : ℝ → Measure SLEPathCode) (γ : ℝ) (Ω : Type) [MeasurableSpace Ω] : Prop :=
  ∃ (P : Measure Ω) (X X₀ hIG₀ : Ω → Field) (B B' B₀ B₀' : ℝ≥0 → Ω → ℝ) (U : Ω → ℝ)
    (ηL η η₀ : Ω → C(ℝ, ℂ)) (bm : Ω → Path2),
    IsMatingOfTreesCoupling γ P X X₀ hIG₀ B B' B₀ B₀' U ηL η η₀ bm ∧
    P.map (fun ω => slePathCode (ηL ω)) = ν (16 / γ ^ 2) ∧
    (∀ a u b : ℝ, a < u → u < b → ∀ᵐ ω ∂P, LQGMetric.JordanMap.IsJordanCurve
      (frontier (connectedComponentIn (interior (η ω '' Icc a b)) (η ω u)))) ∧
    ∃ (H : Ω → LQGMetric.DistC) (η' : Ω → C(ℝ, ℂ)), Measurable H ∧
      (∀ᵐ ω ∂P, ∀ φ : LQGMetric.TestC, coneField (X ω)
        (coneRadial γ γ (fun u => B u ω) (fun u => B' u ω)) φ = H ω φ) ∧
      Measurable η' ∧ (∀ᵐ ω ∂P, η' ω = η ω) ∧
      (∀ t : ℝ, ∀ A : Set (LQGMetric.DistC × C(ℝ, ℂ)), MeasurableSet[curveDecoratedSurfaceSigma γ univ] A →
        P ((fun ω => (H ω, η' ω)) ⁻¹' A) = P ((fun ω => lqgAreaTimeRecentre t (H ω, η' ω)) ⁻¹' A)) ∧
      Indep (MeasurableSpace.comap (fun ω => (H ω, η' ω)) (intrinsicCurveDecoratedSurfaceSigma γ (Iic 0)))
        (MeasurableSpace.comap (fun ω => (H ω, η' ω)) (intrinsicCurveDecoratedSurfaceSigma γ (Ici 0))) P

/-- **The bundle on a standard Borel sample space gives the bundle on `ℝ`.** -/
theorem couplingBundle_real_of_standardBorel (ν : ℝ → Measure SLEPathCode) (γ : ℝ) {Ω : Type}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] (h : CouplingBundle ν γ Ω) : CouplingBundle ν γ ℝ := by
  obtain ⟨P, X, X₀, hIG₀, B, B', B₀, B₀', U, ηL, η, η₀, bm, hC, hcode, hJ, H, η', hHm, hHae, hη'm, hη'ae,
    hstat, hindep⟩ := h
  obtain ⟨f, hf, X', X₀', hIG', C, C', C₀, C₀', U', ηL', η₁, η₀', bm', hC', hcoord, hae⟩ :=
    exists_isMatingOfTreesCoupling_real_embedding hC
  have : IsProbabilityMeasure P := hC.isProbabilityMeasure
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  obtain ⟨H₁, hH₁m, hH₁f⟩ := hf.exists_measurable_extend hHm fun _ => ⟨(0 : LQGMetric.DistC)⟩
  obtain ⟨η₂, hη₂m, hη₂f⟩ := hf.exists_measurable_extend hη'm fun _ => ⟨(0 : C(ℝ, ℂ))⟩
  have hH₁ : ∀ ω, H₁ (f ω) = H ω := fun ω => congrFun hH₁f ω
  have hη₂ : ∀ ω, η₂ (f ω) = η' ω := fun ω => congrFun hη₂f ω
  have hcode' : (P.map f).map (fun x => slePathCode (ηL' x)) = ν (16 / γ ^ 2) := by
    have hm : Measurable fun x => slePathCode (ηL' x) :=
      measurableEmbedding_slePathCode.measurable.comp hC'.measurable_curves.1
    rw [Measure.map_map hm hf.measurable, ← hcode]
    congr 1
    funext ω
    simp only [Function.comp_apply, (hcoord ω).2.2.2.1]
  have hJ' : ∀ a u b : ℝ, a < u → u < b → ∀ᵐ x ∂(P.map f), LQGMetric.JordanMap.IsJordanCurve
      (frontier (connectedComponentIn (interior (η₁ x '' Icc a b)) (η₁ x u))) := by
    intro a u b hau hub
    refine hf.ae_map_iff.2 ?_
    filter_upwards [hJ a u b hau hub] with ω hω
    rw [(hcoord ω).2.2.2.2.1]
    exact hω
  have hpair : ∀ᵐ x ∂(P.map f), ∀ φ : LQGMetric.TestC, coneField (X' x)
      (coneRadial γ γ (fun u => C u x) (fun u => C' u x)) φ = H₁ x φ := by
    refine hf.ae_map_iff.2 ?_
    filter_upwards [hHae, hae] with ω hω hb φ
    obtain ⟨hB1, hB2, -, -, -⟩ := hb
    have e1 : (fun u => C u (f ω)) = fun u => B u ω := funext hB1
    have e2 : (fun u => C' u (f ω)) = fun u => B' u ω := funext hB2
    rw [(hcoord ω).1, e1, e2, hH₁ ω]
    exact hω φ
  have hae' : ∀ᵐ x ∂(P.map f), η₂ x = η₁ x := by
    refine hf.ae_map_iff.2 ?_
    filter_upwards [hη'ae] with ω hω
    rw [hη₂ ω, hω, (hcoord ω).2.2.2.2.1]
  have e : ∀ ω, (H₁ (f ω), η₂ (f ω)) = (H ω, η' ω) := fun ω => by rw [hH₁ ω, hη₂ ω]
  have hstat' : ∀ t : ℝ, ∀ A : Set (LQGMetric.DistC × C(ℝ, ℂ)),
      MeasurableSet[curveDecoratedSurfaceSigma γ univ] A →
        (P.map f) ((fun x => (H₁ x, η₂ x)) ⁻¹' A) =
          (P.map f) ((fun x => lqgAreaTimeRecentre t (H₁ x, η₂ x)) ⁻¹' A) := by
    intro t A hA
    rw [hf.map_apply, hf.map_apply]
    have h1 : f ⁻¹' ((fun x => (H₁ x, η₂ x)) ⁻¹' A) = (fun ω => (H ω, η' ω)) ⁻¹' A := by
      ext ω
      simp only [mem_preimage, e]
    have h2 : f ⁻¹' ((fun x => lqgAreaTimeRecentre t (H₁ x, η₂ x)) ⁻¹' A) =
        (fun ω => lqgAreaTimeRecentre t (H ω, η' ω)) ⁻¹' A := by
      ext ω
      simp only [mem_preimage, e]
    rw [h1, h2]
    exact hstat t A hA
  have hind' : Indep (MeasurableSpace.comap (fun x => (H₁ x, η₂ x))
      (intrinsicCurveDecoratedSurfaceSigma γ (Iic 0)))
      (MeasurableSpace.comap (fun x => (H₁ x, η₂ x)) (intrinsicCurveDecoratedSurfaceSigma γ (Ici 0)))
      (P.map f) := by
    rw [Indep_iff]
    intro s t hs ht
    obtain ⟨A₁, hA₁, rfl⟩ := hs
    obtain ⟨A₂, hA₂, rfl⟩ := ht
    rw [hf.map_apply, hf.map_apply, hf.map_apply, preimage_inter]
    have h1 : f ⁻¹' ((fun x => (H₁ x, η₂ x)) ⁻¹' A₁) = (fun ω => (H ω, η' ω)) ⁻¹' A₁ := by
      ext ω
      simp only [mem_preimage, e]
    have h2 : f ⁻¹' ((fun x => (H₁ x, η₂ x)) ⁻¹' A₂) = (fun ω => (H ω, η' ω)) ⁻¹' A₂ := by
      ext ω
      simp only [mem_preimage, e]
    rw [h1, h2]
    exact (Indep_iff _ _ _).1 hindep _ _ ⟨A₁, hA₁, rfl⟩ ⟨A₂, hA₂, rfl⟩
  exact ⟨P.map f, X', X₀', hIG', C, C', C₀, C₀', U', ηL', η₁, η₀', bm', hC', hcode', hJ', H₁, η₂,
    hH₁m, hpair, hη₂m, hae', hstat', hind'⟩

/-- **Theorems 1.4 and 1.6 at the canonical space-filling SLE model from one bundle per `γ` on a standard Borel
sample space.** -/
theorem closed_1_4_and_1_6_canonical_of_standardBorelBundle (ν : ℝ → Measure SLEPathCode)
    (hB : ∀ γ : ℝ, 0 < γ → γ < 2 →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω), CouplingBundle ν γ Ω) :
    ConvergenceOfIDLAStmt (ProbeMi.canonicalSLEModel ν) ∧
      ConvergenceOfDivSandpileStmt (ProbeMi.canonicalSLEModel ν) :=
  closed_1_4_and_1_6_canonical_of_couplingBundle ν fun γ hγ0 hγ2 => by
    obtain ⟨Ω, _, _, h⟩ := hB γ hγ0 hγ2
    exact couplingBundle_real_of_standardBorel ν γ h

end MatedCRT.FirstPass.Derived
