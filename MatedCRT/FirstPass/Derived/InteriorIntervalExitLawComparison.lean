import MatedCRT.FirstPass.Derived.InteriorIntervalExitLawComparisonJoint
import MatedCRT.FirstPass.Derived.PeanosphereTriplePoints.PeanosphereTriplePointsHolds
import MatedCRT.FirstPass.Derived.PeanosphereTriplePoints.CellSideOfPeanosphere
import MatedCRT.FirstPass.Derived.PlanarBMConePoints.Holds

/-!
# The recorded exit law at the marked point is close to the grid exit law of the walk

Berestycki–Gwynne (2020), proof of Lemma 7.21, with exit-time laws in place of chart path laws. For the interior
interval observation of a good window `(a, u, b)` and `0 < r < 1`, the integral of a bounded continuous test function
against the recorded mixed exit law at the chart point `0` (the chart image of `η u`) is close in probability to the
integral against the image of the interpolated walk law at `η u` under the grid exit from the chart subdisc.

By the subsequence criterion it suffices to treat a subsequence along which the pairs (curve, interpolated walk law)
converge jointly in law (tightness from the uniform-start invariance principle). The chart code of the window, a Borel
function of the curve, is adjoined to this joint convergence since the curve has the same law at every level
(`tendsto_integral_comp_prodMk_of_map_fst_eq`). Almost every limiting law family defines a time change of Brownian
motion (the binder `hN5a`), so almost every limiting path crosses the subdisc
(`ae_interiorSubdisk_crossing_of_definesTimeChangedBM`). The extended continuous mapping theorem in probability
(`ExtendedMapping.tendsto_measure_le_of_badness`) applies with the badness given by the Lévy–Prokhorov distance of the
walk law from the start cell to the interpolated law at `η u` plus the indicator of the environments where the
deterministic identification fails: along the admissible sequences both integrals converge to the integral against the
exit-time law of the limiting walk law at `η u` from the limit subdisc
(`tendsto_integral_interiorExit_of_admissible`).

* `MatedCRT.tendsto_prob_abs_sub_interiorExitLaw`: the comparison.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Set Metric MarkovProcess
open MatedCRT.FirstPass.Derived (walkLawModulus maxCellDiam pathLevyProkhorovEDist)
open scoped NNReal ENNReal BoundedContinuousFunction

namespace MatedCRT

/-- **The recorded exit law at the marked point is close to the grid exit law of the interpolated walk law**
(Berestycki–Gwynne (2020), proof of Lemma 7.21), from the uniform-start invariance principle with the reference
environments of the model (`hEnvS`, `hN4`, `hν`, `href`, `hU`, as in `bg20FrozenWindowLawComparison`) and the
time-change half `hN5a` of Lemma 7.4 of Berestycki–Gwynne. The labels of the record are `Finset.Ioc ⌊a / ε⌋ ⌈b / ε⌉`.
The window `(a, u, b)` is almost surely good (`hgood`: the interior record has an open disc chart and an eligible
rational mark, as in `WindowInteriorIntervalInput`). -/
theorem tendsto_prob_abs_sub_interiorExitLaw {𝒮 : SpaceFillingSLEModel} {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    {Ω : Type} [MeasurableSpace Ω] {S : MatedCRTEnv Ω} (hS : S.IsValid 𝒮 γ)
    {η' : Ω → C(ℝ, ℂ)} (hη' : Measurable η') (hae : ∀ᵐ ω ∂S.P, ⇑(η' ω) = S.η ω)
    {ε : ℕ → ℝ} (hε0 : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    (hEnvS : ConeEnvironmentScalingStep 𝒮)
    (hN4 : GMS21UniformStartInput 𝒮) {ν : ℝ → Measure SLEPathCode} (hν : HasNormalizedSLELaw 𝒮 ν)
    (href : HasReferenceEnvironments 𝒮)
    (hU : ∀ γ : ℝ, 0 < γ → γ < 2 → ∃ G : Set MatedCRTHarmonic.MatedCRT.Path2,
      (∀ μ : Measure MatedCRTHarmonic.MatedCRT.Path2, MatedCRTHarmonic.MatedCRT.IsCorrelatedBM2 γ μ →
        μ Gᶜ = 0) ∧ MatingRigidLEOn G)
    (hN5a : ∀ γ, 0 < γ → γ < 2 → ∀ (Ω : Type) [MeasurableSpace Ω] (S : MatedCRTEnv Ω), S.IsValid 𝒮 γ →
      ∀ η' : Ω → C(ℝ, ℂ), Measurable η' → (∀ᵐ ω ∂S.P, ⇑(η' ω) = S.η ω) →
      ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
      ∀ ν₂ : Measure PathLawFamily, IsProbabilityMeasure ν₂ →
      (∀ f : PathLawFamily →ᵇ ℝ,
        Tendsto (fun n => ∫ ω, f (interpWalkLaw S η' (ε n) ω) ∂S.P) atTop (𝓝 (∫ P, f P ∂ν₂))) →
      ∀ᵐ P ∂ν₂, DefinesTimeChangedBM P)
    (a u b r : ℝ) (hau : a < u) (hub : u < b) (hr : 0 < r) (hr1 : r < 1)
    (hgood : ∀ᵐ ω ∂S.P, interiorWindowGood a u b (η' ω))
    (g : ℝ≥0∞ →ᵇ ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => S.P {ω | δ ≤
      |∫ t, g t ∂((interiorIntervalObs a u b (ε n) (η' ω) (S.mult (ε n) ω)).exitLawAtPoint (ε n) r
            (S.mε (ε n)) (Finset.Ioc ⌊a / ε n⌋ ⌈b / ε n⌉) 0 : Measure ℝ≥0∞) -
        ∫ t, g t ∂((interpWalkLaw S η' (ε n) ω (η' ω u) : Measure (ContinuousPath ℂ)).map
          (interiorPathGridExit (Real.toNNReal (S.mε (ε n)))⁻¹
            (gapDomain (interiorSubdiskGap a u b r hr hr1 (η' ω)))) : Measure ℝ≥0∞)|})
      atTop (𝓝 0) := by
  have hPP := hS.isProbabilityMeasure
  have : PolishSpace C(ℝ, ℂ) := LatticeProb.polishSpace_continuousMap ℝ ℂ
  have : PolishSpace PathLawFamily :=
    LatticeProb.polishSpace_continuousMap ℂ (ProbabilityMeasure (ContinuousPath ℂ))
  have hcell : MatingOfTreesCellSideIdentity 𝒮 :=
    matingOfTreesCellSideIdentity_of_peanosphere planarBMNoTwoSidedConePoints
      PeanosphereTriplePoints.correlatedBMPeanosphereTriplePointsNoContinuum_holds
  have h213 := FirstPass.Derived.greenKernelLowerBoundStmt_of_reference_of_forall_gamma hν hν href hU
  have h214 := FirstPass.Derived.exitTimeUpperBoundStmt_of_greenKernelUpper
    (FirstPass.Derived.greenKernelUpperBoundStmt_of_reference_of_forall_gamma hν href hU)
  have hmε := FirstPass.Derived.tendsto_mε_atTop_of_uniformStart h213 h214 hN4 hγ hγ2 hS hε0 hε
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have he0 : ∀ n, 0 < ε (ns n) := fun n => hε0 _
  have he : Tendsto (fun n => ε (ns n)) atTop (𝓝 0) := hε.comp hns
  have hmeas : ∀ n, AEMeasurable (fun ω => (η' ω, interpWalkLaw S η' (ε (ns n)) ω)) S.P := fun n =>
    hη'.aemeasurable.prodMk (aemeasurable_interpWalkLaw hS hη' hae (he0 n))
  have hprob : ∀ n, IsProbabilityMeasure (S.P.map fun ω => (η' ω, interpWalkLaw S η' (ε (ns n)) ω)) :=
    fun n => (Measure.isProbabilityMeasure_map_iff (hmeas n)).2 inferInstance
  have htight := FirstPass.Derived.isTightMeasureSet_data_interpWalkLaw_of_uniformStart_holder hEnvS hN4 hγ hγ2
    hν href hU hS hη' hae he0 he η' hη'.aemeasurable
  obtain ⟨φ, hφ, ν₀, hν₀, hconv⟩ := LatticeProb.exists_subseq_tendsto_integral_of_isTightMeasureSet
    (fun n => S.P.map fun ω => (η' ω, interpWalkLaw S η' (ε (ns n)) ω))
    (by
      convert htight using 1
      ext p
      simp only [Set.mem_range, Set.mem_ofPred_eq]
      exact exists_congr fun n => eq_comm)
  have hconv' : ∀ f : (C(ℝ, ℂ) × PathLawFamily) →ᵇ ℝ,
      Tendsto (fun k => ∫ ω, f (η' ω, interpWalkLaw S η' (ε (ns (φ k))) ω) ∂S.P) atTop
        (𝓝 (∫ x, f x ∂ν₀)) :=
    fun f => (hconv f).congr fun k => integral_map (hmeas _) f.continuous.aestronglyMeasurable
  refine ⟨φ, ?_⟩
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hE0 : ∀ k, 0 < ε (ns (φ k)) := fun k => hε0 _
  have hE : Tendsto (fun k => ε (ns (φ k))) atTop (𝓝 0) := he.comp hφt
  have hlaw : ∀ f : PathLawFamily →ᵇ ℝ,
      Tendsto (fun k => ∫ ω, f (interpWalkLaw S η' (ε (ns (φ k))) ω) ∂S.P) atTop
        (𝓝 (∫ K, f K ∂(ν₀.map Prod.snd))) := fun f => by
    rw [integral_map measurable_snd.aemeasurable f.continuous.aestronglyMeasurable]
    exact hconv' (f.compContinuous ⟨Prod.snd, continuous_snd⟩)
  have hν₂ : IsProbabilityMeasure (ν₀.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have hdef : ∀ᵐ x ∂ν₀, DefinesTimeChangedBM x.2 :=
    ae_of_ae_map measurable_snd.aemeasurable
      (hN5a γ hγ hγ2 Ω S hS η' hη' hae _ hE0 hE (ν₀.map Prod.snd) hν₂ hlaw)
  exact tendsto_prob_abs_sub_interiorExitLaw_of_jointLimit hγ hγ2 hS hcell hη' hae hE0 hE
    (hmε.comp (hns.comp hφt))
    (FirstPass.Derived.hEqLaw_of_uniformStart_holder hEnvS hN4 hγ hγ2 hν href hU hS hae hE0 hE)
    (FirstPass.Derived.hdiam_of_isValid hS hae hE) hconv' hdef a u b r hau hub hr hr1 hgood g hδ

end MatedCRT
