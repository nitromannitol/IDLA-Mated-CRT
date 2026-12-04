import MatedCRT.FirstPass.Derived.InteriorIntervalExitLaw
import MatedCRT.FirstPass.Derived.WindowInteriorIntervalIndependence

/-!
# Mixed starting points for the interior exit experiment

Starting points in the chart select the first retained cell that contains them.
The experiment then mixes the recorded lifetime laws over a fixed starting measure.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Topology
open _root_.MatedCRTHarmonic.MatedCRT
open scoped ENNReal

namespace MatedCRT

local instance : MeasurableSpace (Option ℤ) := ⊤
local instance : MeasurableSingletonClass (Option ℤ) := ⟨fun _ => trivial⟩

/-- Distance to the closure of the rational-time evaluations of a mesh cell. -/
noncomputable def InteriorMeshCode.cellEDist (C : InteriorMeshCode) (ε : ℝ) (j : ℤ) (z : ℂ) :
    ℝ≥0∞ :=
  ⨅ q : ℚ, ⨅ (_ : (q : ℝ) ∈ Ioo (ε * ((j : ℝ) - 1)) (ε * j)), edist z (C.2.1 q)

theorem measurable_interiorMeshCode_cellEDist (ε : ℝ) (j : ℤ) :
    Measurable fun q : InteriorMeshCode × ℂ => q.1.cellEDist ε j q.2 := by
  unfold InteriorMeshCode.cellEDist
  refine Measurable.iInf fun q => Measurable.iInf_Prop _ ?_
  have h : Measurable (fun p : InteriorMeshCode × ℂ => p.1.2.1 q) :=
    (measurable_pi_apply q).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
  exact measurable_snd.edist h


/-- For a retained cell, distance from the rational samples equals distance from its full charted image. -/
theorem interiorIntervalObs_cellEDist_eq {a u b ε : ℝ} {η : C(ℝ, ℂ)}
    {m : ℤ → ℤ → ℕ} (hgood : interiorWindowGood a u b η) (hε : 0 < ε) (j : ℤ)
    (hret : Icc (ε * ((j : ℝ) - 1)) (ε * j) ⊆ interiorWindowTimes a u b η)
    (z : ℂ) :
    (interiorIntervalObs a u b ε η m).cellEDist ε j z =
      Metric.infEDist z ((interiorIntervalObs a u b ε η m).eval ''
        Icc (ε * ((j : ℝ) - 1)) (ε * j)) := by
  let l : ℝ := ε * ((j : ℝ) - 1)
  let u' : ℝ := ε * j
  let R : Set ℝ := ((↑) : ℚ → ℝ) '' {q | (q : ℝ) ∈ Ioo l u'}
  let C := interiorIntervalObs a u b ε η m
  have hlu : l < u' := mul_lt_mul_of_pos_left (by linarith) hε
  have hR : R = Ioo l u' ∩ range ((↑) : ℚ → ℝ) := by
    ext t
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨hq, q, rfl⟩
    · rintro ⟨ht, q, rfl⟩
      exact ⟨q, ht, rfl⟩
  have hsub : R ⊆ Icc l u' := hR ▸ fun _ ht => Ioo_subset_Icc_self ht.1
  have hclosure : closure R = Icc l u' := by
    refine subset_antisymm (closure_minimal hsub isClosed_Icc) ?_
    have h₀ : Ioo l u' ⊆ closure R := by
      rw [hR]
      exact Dense.open_subset_closure_inter Rat.denseRange_cast isOpen_Ioo
    rw [← closure_Ioo hlu.ne]
    exact closure_minimal h₀ isClosed_closure
  have hcont : ContinuousOn C.eval (closure R) := by
    rw [hclosure]
    exact (continuousOn_interiorIntervalObs_eval hgood).mono hret
  have hdense : C.eval '' Icc l u' ⊆ closure (C.eval '' R) := by
    rw [← hclosure]
    exact hcont.image_closure
  have himage : C.eval '' R = C.2.1 '' {q : ℚ | (q : ℝ) ∈ Ioo l u'} := by
    rw [Set.image_image]
    apply image_congr
    intro q hq
    have hqO := hret (Ioo_subset_Icc_self hq)
    exact (interiorIntervalObs_eval_of_mem_times hgood hqO).trans
      (by
        classical
        simp [C, interiorIntervalObs, hgood, hqO])
  calc
    C.cellEDist ε j z = Metric.infEDist z (C.eval '' R) := by
      rw [himage]
      simp only [InteriorMeshCode.cellEDist, Metric.infEDist, iInf_image]
      rfl
    _ = Metric.infEDist z (C.eval '' Icc l u') := by
      apply le_antisymm
      · rw [← Metric.infEDist_closure (s := C.eval '' R)]
        exact Metric.infEDist_anti hdense
      · exact Metric.infEDist_anti (image_mono hsub)

/-- A starting point can use a retained cell at zero distance from its recorded image. -/
def InteriorMeshCode.canStart (C : InteriorMeshCode) (ε : ℝ) (j : ℤ) (z : ℂ) : Prop :=
  C.covers (ε * ((j : ℝ) - 1)) (ε * j) ∧ C.cellEDist ε j z = 0

/-- The starting-cell test detects membership in the full charted cell, including its endpoints. -/
theorem interiorIntervalObs_canStart_iff {a u b ε : ℝ} {η : C(ℝ, ℂ)}
    {m : ℤ → ℤ → ℕ} (hgood : interiorWindowGood a u b η) (hε : 0 < ε) (j : ℤ) (z : ℂ) :
    (interiorIntervalObs a u b ε η m).canStart ε j z ↔
      Icc (ε * ((j : ℝ) - 1)) (ε * j) ⊆ interiorWindowTimes a u b η ∧
      z ∈ (interiorIntervalObs a u b ε η m).eval '' Icc (ε * ((j : ℝ) - 1)) (ε * j) := by
  have hle : ε * ((j : ℝ) - 1) ≤ ε * j := mul_le_mul_of_nonneg_left (by linarith) hε.le
  rw [InteriorMeshCode.canStart, interiorIntervalObs_covers_iff hgood hle]
  refine and_congr_right fun hret => ?_
  have hcont : ContinuousOn (interiorIntervalObs a u b ε η m).eval
      (Icc (ε * ((j : ℝ) - 1)) (ε * j)) :=
    (continuousOn_interiorIntervalObs_eval (ε := ε) (m := m) hgood).mono hret
  have hclosed := (isCompact_Icc.image_of_continuousOn hcont).isClosed
  rw [interiorIntervalObs_cellEDist_eq hgood hε j hret,
    ← Metric.mem_closure_iff_infEDist_zero, hclosed.closure_eq]

theorem measurableSet_interiorMeshCode_canStart (ε : ℝ) (j : ℤ) :
    MeasurableSet {q : InteriorMeshCode × ℂ | q.1.canStart ε j q.2} :=
  ((measurableSet_interiorMeshCode_covers (ε * ((j : ℝ) - 1)) (ε * j)).preimage
    measurable_fst).inter
    (measurableSet_eq_fun (measurable_interiorMeshCode_cellEDist ε j) measurable_const)

open Classical in
/-- The least eligible label among the finitely many labels in the window. -/
noncomputable def InteriorMeshCode.startLabel (C : InteriorMeshCode) (ε : ℝ) (labels : Finset ℤ)
    (z : ℂ) : Option ℤ :=
  labels.sort.find? (fun j => decide (C.canStart ε j z))

open Classical in
theorem measurable_interiorMeshCode_startLabel (ε : ℝ) (labels : Finset ℤ) :
    Measurable fun q : InteriorMeshCode × ℂ => q.1.startLabel ε labels q.2 := by
  unfold InteriorMeshCode.startLabel
  generalize labels.sort = L
  induction L with
  | nil => exact measurable_const
  | cons j L ih =>
    have hstep :
        (fun q : InteriorMeshCode × ℂ => (j :: L).find? (fun k => decide (q.1.canStart ε k q.2))) =
          (fun q : InteriorMeshCode × ℂ => if q.1.canStart ε j q.2 then some j else
            L.find? (fun k => decide (q.1.canStart ε k q.2))) := by
      funext q
      by_cases h : q.1.canStart ε j q.2 <;> simp [h]
    rw [hstep]
    exact Measurable.ite (measurableSet_interiorMeshCode_canStart ε j) measurable_const ih

/-- The lifetime law from a sampled starting point. Failure to find a start gives infinite lifetime. -/
noncomputable def InteriorMeshCode.exitLawAtPoint (C : InteriorMeshCode) (ε r speed : ℝ)
    (labels : Finset ℤ) (z : ℂ) : ProbabilityMeasure ℝ≥0∞ :=
  match C.startLabel ε labels z with
  | none => ⟨Measure.dirac ⊤, inferInstance⟩
  | some j => C.exitLaw ε r speed j

theorem measurable_interiorMeshCode_exitLawAtPoint (ε r speed : ℝ) (labels : Finset ℤ) :
    Measurable fun q : InteriorMeshCode × ℂ => q.1.exitLawAtPoint ε r speed labels q.2 := by
  let law : InteriorMeshCode × Option ℤ → ProbabilityMeasure ℝ≥0∞ := fun q =>
    match q.2 with
    | none => ⟨Measure.dirac ⊤, inferInstance⟩
    | some j => q.1.exitLaw ε r speed j
  have hm : Measurable law := by
    apply measurable_from_prod_countable_left
    intro j
    cases j with
    | none => exact measurable_const
    | some k =>
      exact (measurable_interiorMeshCode_exitLaw ε r speed).comp
        (measurable_id.prodMk (measurable_const (a := k)))
  exact hm.comp (measurable_fst.prodMk (measurable_interiorMeshCode_startLabel ε labels))

/-- Draw the starting point from `ρ` and run the lifetime experiment. -/
noncomputable def interiorMixedExitKernel (ε r speed : ℝ) (labels : Finset ℤ)
    (ρ : ProbabilityMeasure ℂ) : Kernel InteriorMeshCode ℝ≥0∞ :=
  let exit : Kernel (InteriorMeshCode × ℂ) ℝ≥0∞ :=
    ⟨fun q => (q.1.exitLawAtPoint ε r speed labels q.2 : Measure ℝ≥0∞),
      measurable_subtype_coe.comp (measurable_interiorMeshCode_exitLawAtPoint ε r speed labels)⟩
  exit ∘ₖ (Kernel.deterministic id measurable_id ×ₖ Kernel.const InteriorMeshCode (ρ : Measure ℂ))

instance interiorMixedExitKernel_isMarkovKernel (ε r speed : ℝ) (labels : Finset ℤ) (ρ : ProbabilityMeasure ℂ) :
    IsMarkovKernel (interiorMixedExitKernel ε r speed labels ρ) := by
  unfold interiorMixedExitKernel
  have exit_markov : IsMarkovKernel
      (⟨fun q : InteriorMeshCode × ℂ => (q.1.exitLawAtPoint ε r speed labels q.2 : Measure ℝ≥0∞),
        measurable_subtype_coe.comp (measurable_interiorMeshCode_exitLawAtPoint ε r speed labels)⟩ :
        Kernel (InteriorMeshCode × ℂ) ℝ≥0∞) := ⟨fun q => (q.1.exitLawAtPoint ε r speed labels q.2).property⟩
  infer_instance


/-- At fixed mesh, the all-visit area and the mixed-start lifetime law of each half form
two independent observations. -/
theorem indepFun_interiorMixedExitExperiments {𝒮 : SpaceFillingSLEModel}
    (hI : WindowInteriorIntervalInput 𝒮) (hDMS : DMS21IntrinsicPastFutureIndependence 𝒮)
    {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {Ω : Type} [MeasurableSpace Ω]
    (S : MatedCRTEnv Ω) (hS : S.IsValid 𝒮 γ)
    (η' : Ω → C(ℝ, ℂ)) (hη : Measurable η') (hηae : ∀ᵐ ω ∂S.P, ⇑(η' ω) = S.η ω)
    (H : Ω → LQGMetric.DistC) (hH : Measurable H)
    (hHae : ∀ᵐ ω ∂S.P, ∀ φ : LQGMetric.TestC, S.hC ω φ = H ω φ)
    {ε : ℝ} (hε : 0 < ε) (r speed : ℝ) (labels₁ labels₂ : Finset ℤ)
    (ρ : ProbabilityMeasure ℂ) :
    IndepFun (fun ω =>
      let C := interiorIntervalObs (-3) (-2) (-1) ε (η' ω) (S.mult ε ω)
      (C.visitMeasure, interiorMixedExitKernel ε r speed labels₁ ρ C))
      (fun ω =>
      let C := interiorIntervalObs 1 2 3 ε (η' ω) (S.mult ε ω)
      (C.visitMeasure, interiorMixedExitKernel ε r speed labels₂ ρ C)) S.P := by
  have hmeas (labels : Finset ℤ) :
      Measurable (fun C => (C.visitMeasure, interiorMixedExitKernel ε r speed labels ρ C)) :=
    measurable_interiorMeshCode_visitMeasure.prodMk (interiorMixedExitKernel ε r speed labels ρ).measurable
  exact (indepFun_interiorIntervalObs hI hDMS hγ hγ2 S hS η' hη hηae H hH hHae hε).comp
    (hmeas labels₁) (hmeas labels₂)

end MatedCRT
