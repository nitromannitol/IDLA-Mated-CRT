import MatedCRT.FirstPass.Derived.SheffieldWangGlue
import LatticeProb.Bonanno.LQGMetric.Field.StandardBorelRange
import LatticeProb.Bonanno.LQGMetric.Papers.GM.S1.FieldAux
import LatticeProb.Bonanno.LQGMetric.Papers.DFGPS.MarkovNorm

/-!
# Gluing a zero-boundary field into a whole-plane field

Let `h` be a field on a probability space with the law of the restriction to an open set `D` of the
zero-boundary part `hz` of a whole-plane field `hz + hh` (`hh` independent of `hz`). A conditional sample of `hz`
given its restriction to `D`, driven by a uniform variable, extends `h` to a field `Z` on the product space with
`Z|_D = h` almost surely, and the pair `(Z, hh)` has the law of `(hz, hh)`.

* `MatedCRT.SheffieldWang.isWholePlaneGFF_of_map_eq`: being a whole-plane Gaussian free field only depends on the
  law.
* `MatedCRT.SheffieldWang.exists_glued_field`: the extension.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory

namespace MatedCRT.SheffieldWang

open LQGMetric

/-- Being a whole-plane Gaussian free field depends only on the law of the field. -/
theorem isWholePlaneGFF_of_map_eq {Ω Ω₁ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁] {P : Measure Ω}
    {P₁ : Measure Ω₁} {X : Ω → DistC} {Y : Ω₁ → DistC} (hX : LQGMetric.IsWholePlaneGFF X P)
    (hY : Measurable Y) (hlaw : P₁.map Y = P.map X) : LQGMetric.IsWholePlaneGFF Y P₁ := by
  have hid := LQGMetric.GM.isWholePlaneGFF_id_map hX
  rw [← hlaw] at hid
  refine ⟨hY, ⟨fun J => ?_⟩, fun φ => ?_, fun φ ψ => ?_⟩
  · have hm : Measurable fun g : DistC => J.restrict fun φ : TestC0 => g φ.1 :=
      measurable_pi_iff.2 fun _ => GFFInv.measurable_pair _
    have h1 := (hid.gaussian.hasGaussianLaw J)
    have e := Measure.map_map hm hY (μ := P₁)
    refine ⟨(hm.comp hY).aemeasurable, ?_⟩
    change IsGaussian (P₁.map fun ω => J.restrict fun φ : TestC0 => Y ω φ.1)
    have : (fun ω => J.restrict fun φ : TestC0 => Y ω φ.1) = (fun g : DistC => J.restrict fun φ : TestC0 => g φ.1) ∘ Y := rfl
    rw [this, ← e]
    exact h1.isGaussian_map
  · have : ∫ g : DistC, g φ.1 ∂(P₁.map Y) = 0 := hid.centered φ
    rwa [integral_map hY.aemeasurable (GFFInv.measurable_pair _).aestronglyMeasurable] at this
  · have : cov[fun g : DistC => g φ.1, fun g : DistC => g ψ.1; P₁.map Y] = logCov φ.1 ψ.1 :=
      hid.covariance_eq φ ψ
    rwa [covariance_map (GFFInv.measurable_pair _).aestronglyMeasurable
      (GFFInv.measurable_pair _).aestronglyMeasurable hY.aemeasurable] at this

open unitInterval in
/-- **The extension of a zero-boundary field by a conditional sample.** If `h` has the law of the restriction to
`D` of `hz`, and `hh` is independent of `hz`, there is a measurable `Z` on `Ω × (I × Ω₀)` with `Z|_D = h ∘ fst`
almost surely such that `(Z, hh ∘ snd ∘ snd)` has the law of `(hz, hh)`. -/
theorem exists_glued_field {Ω Ω₀ : Type} [MeasurableSpace Ω] [MeasurableSpace Ω₀] {P : Measure Ω}
    [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {D : TopologicalSpace.Opens ℂ}
    {h : Ω → DistOn D} {hh0 hz0 : Ω₀ → DistC} (hhm : Measurable h) (hh0m : Measurable hh0)
    (hz0m : Measurable hz0) (hind : IndepFun hh0 hz0 P₀)
    (hlaw : P.map h = P₀.map (fun ω => restrictTo D (hz0 ω))) :
    ∃ Z : Ω × (I × Ω₀) → DistC, Measurable Z ∧
      (∀ᵐ q ∂(P.prod ((volume : Measure I).prod P₀)), restrictTo D (Z q) = h q.1) ∧
      (P.prod ((volume : Measure I).prod P₀)).map (fun q => (Z q, hh0 q.2.2)) =
        P₀.map (fun ω => (hz0 ω, hh0 ω)) := by
  obtain ⟨F, hFm, hF⟩ := exists_sampler (P := P) (P₀ := P₀) (a := fun ω => restrictTo D (hz0 ω)) (b := hz0)
    hhm ((measurable_restrictTo D).comp hz0m) hz0m hlaw
  set μ : Measure (Ω × I) := P.prod (volume : Measure I) with hμ
  set Zf : Ω × I → DistC := fun p => F (h p.1) p.2 with hZf
  have hZfm : Measurable Zf := hFm.comp ((hhm.comp measurable_fst).prodMk measurable_snd)
  have hT : Measurable fun p : Ω × I => (h p.1, Zf p) := (hhm.comp measurable_fst).prodMk hZfm
  refine ⟨fun q => Zf (q.1, q.2.1), hZfm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)),
    ?_, ?_⟩
  · -- the restriction of the sample
    have hS : MeasurableSet {x : DistOn D × DistC | restrictTo D x.2 = x.1} :=
      measurableSet_eq_fun ((measurable_restrictTo D).comp measurable_snd) measurable_fst
    have hae : ∀ᵐ p ∂μ, restrictTo D (Zf p) = h p.1 := by
      have h0 : (μ.map fun p : Ω × I => (h p.1, Zf p)) {x | restrictTo D x.2 = x.1}ᶜ = 0 := by
        have hmeas : Measurable fun ω : Ω₀ => (restrictTo D (hz0 ω), hz0 ω) :=
          ((measurable_restrictTo D).comp hz0m).prodMk hz0m
        rw [hF, Measure.map_apply hmeas hS.compl]
        simp
      rw [Measure.map_apply hT hS.compl] at h0
      rw [ae_iff]
      exact h0
    have hmp : MeasurePreserving (fun q : Ω × (I × Ω₀) => (q.1, q.2.1))
        (P.prod ((volume : Measure I).prod P₀)) μ :=
      (measurePreserving_fst (μ := μ) (ν := P₀)).comp
        (measurePreserving_prodAssoc P (volume : Measure I) P₀).symm
    exact hmp.quasiMeasurePreserving.ae hae
  · have hZ : μ.map Zf = P₀.map hz0 := by
      have h1 := congrArg (fun m : Measure (DistOn D × DistC) => m.map Prod.snd) hF
      have hm0 : Measurable fun ω : Ω₀ => (restrictTo D (hz0 ω), hz0 ω) :=
        ((measurable_restrictTo D).comp hz0m).prodMk hz0m
      rw [Measure.map_map measurable_snd hT, Measure.map_map measurable_snd hm0] at h1
      exact h1
    have e := (measurePreserving_prodAssoc P (volume : Measure I) P₀).map_eq
    have hind' := (indepFun_iff_map_prod_eq_prod_map_map hz0m.aemeasurable hh0m.aemeasurable).1 hind.symm
    have hpair : (P.prod ((volume : Measure I).prod P₀)).map
        (fun q : Ω × (I × Ω₀) => (Zf (q.1, q.2.1), hh0 q.2.2)) =
        (μ.map Zf).prod (P₀.map hh0) := by
      have hG : Measurable fun q : Ω × (I × Ω₀) => (Zf (q.1, q.2.1), hh0 q.2.2) :=
        (hZfm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
          (hh0m.comp (measurable_snd.comp measurable_snd))
      rw [← e, Measure.map_map hG (MeasurableEquiv.measurable _), Measure.map_prod_map μ P₀ hZfm hh0m]
      rfl
    rw [hpair, hZ, hind']

end MatedCRT.SheffieldWang
