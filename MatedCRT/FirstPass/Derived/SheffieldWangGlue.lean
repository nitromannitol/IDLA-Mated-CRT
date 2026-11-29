import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Representation
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Sampling a field with a prescribed marginal

Let `h` and `a` be random variables with the same law and let `b` be a random variable on the space of `a`, with
values in a standard Borel space. A conditional sample of `b` given `a`, driven by an independent uniform variable,
turns `h` into a pair `(h, F(h, t))` with the law of `(a, b)`:

* `MatedCRT.SheffieldWang.exists_sampler`: the sampler `F`, jointly measurable, with the pair law identity. It is
  the conditional distribution of `b` given `a` (`ProbabilityTheory.condDistrib`) written as the image of the
  uniform measure on `[0, 1]` (`ProbabilityTheory.Kernel.exists_measurable_map_eq_unitInterval`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory unitInterval

namespace MatedCRT.SheffieldWang

/-- **A conditional sample of `b` given `a`, driven by a uniform variable.** If `h` has the law of `a`, there is a
jointly measurable `F` such that `(h, F(h, t))`, with `t` uniform on `[0, 1]` and independent of `h`, has the
law of `(a, b)`. -/
theorem exists_sampler {Ω Ω₀ A B : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀] [MeasurableSpace A]
    [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B] {P : Measure Ω} [IsProbabilityMeasure P]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {h : Ω → A} {a : Ω₀ → A} {b : Ω₀ → B}
    (hh : Measurable h) (ha : Measurable a) (hb : Measurable b) (hlaw : P.map h = P₀.map a) :
    ∃ F : A → I → B, Measurable (Function.uncurry F) ∧
      (P.prod (volume : Measure I)).map (fun p : Ω × I => (h p.1, F (h p.1) p.2)) =
        P₀.map (fun ω => (a ω, b ω)) := by
  obtain ⟨F, hFm, hF⟩ := Kernel.exists_measurable_map_eq_unitInterval (condDistrib b a P₀)
  refine ⟨F, hFm, ?_⟩
  have hmap : Measurable fun p : Ω × I => (h p.1, F (h p.1) p.2) :=
    (hh.comp measurable_fst).prodMk (hFm.comp ((hh.comp measurable_fst).prodMk measurable_snd))
  rw [← compProd_map_condDistrib ha.aemeasurable hb.aemeasurable, ← hlaw]
  ext S hS
  rw [Measure.map_apply hmap hS, Measure.prod_apply (hmap hS), Measure.compProd_apply hS,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hS) hh]
  refine lintegral_congr fun ω => ?_
  have hpre : Prod.mk ω ⁻¹' ((fun p : Ω × I => (h p.1, F (h p.1) p.2)) ⁻¹' S) =
      F (h ω) ⁻¹' (Prod.mk (h ω) ⁻¹' S) := rfl
  have hFx : Measurable (F (h ω)) := hFm.comp (measurable_prodMk_left (x := h ω))
  rw [hpre, ← Measure.map_apply hFx (measurable_prodMk_left hS), hF]

end MatedCRT.SheffieldWang
