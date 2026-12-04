import MatedCRT.FirstPass.Derived.IntrinsicWindowChart
import MatedCRT.FirstPass.Derived.WindowChartBG
import MatedCRT.External.DMSIntrinsicPastFutureIndependence

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set
open _root_.MatedCRTHarmonic.MatedCRT

namespace MatedCRT

abbrev InteriorMeshCode :=
  ((ℚ × ℚ) → Bool) × (ℚ → ℂ) × (ℤ → ℤ → ℕ)

def interiorWindowTimes (a u b : ℝ) (η : C(ℝ, ℂ)) : Set ℝ :=
  Ioo a b ∩ (⇑η) ⁻¹' windowDomain η a u b

def interiorWindowMark (a u b : ℝ) (η : C(ℝ, ℂ)) (n : ℕ) : Prop :=
  (ratEnum n : ℝ) ∈ interiorWindowTimes a u b η ∧ η (ratEnum n : ℝ) ≠ η u

def interiorWindowGood (a u b : ℝ) (η : C(ℝ, ℂ)) : Prop :=
  HasOpenWindowDiscMap a u b η ∧ ∃ n, interiorWindowMark a u b η n

noncomputable def interiorIntervalObs (a u b ε : ℝ) (η : C(ℝ, ℂ))
    (m : ℤ → ℤ → ℕ) : InteriorMeshCode := by
  classical
  let O := interiorWindowTimes a u b η
  by_cases h : interiorWindowGood a u b η
  · let n : ℕ := Nat.find h.2
    let ψ := openWindowDiscInv a u b η
    let rot := unitRotation (ψ (η (ratEnum n : ℝ)))
    let keep (k : ℤ) : Prop := Icc (ε * ((k : ℝ) - 1)) (ε * (k : ℝ)) ⊆ O
    exact ⟨(fun pq => decide ((pq.1 : ℝ) < (pq.2 : ℝ) ∧
                              Icc (pq.1 : ℝ) (pq.2 : ℝ) ⊆ O)),
           (fun q => if (q : ℝ) ∈ O then rot * ψ (η (q : ℝ)) else 0),
           (fun j k => if keep j ∧ keep k then m j k else 0)⟩
  · exact ⟨(fun _ => false), (fun _ => 0), (fun _ _ => 0)⟩

def InteriorWindowOnHalf (𝒮 : SpaceFillingSLEModel) (a u b : ℝ) (T : Set ℝ) : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 2 →
  ∀ (Ω : Type) [MeasurableSpace Ω] (S : MatedCRTEnv Ω), S.IsValid 𝒮 γ →
  ∀ η' : Ω → C(ℝ, ℂ), Measurable η' → (∀ᵐ ω ∂S.P, ⇑(η' ω) = S.η ω) →
  ∀ H : Ω → LQGMetric.DistC, Measurable H →
    (∀ᵐ ω ∂S.P, ∀ φ : LQGMetric.TestC, S.hC ω φ = H ω φ) →
    (∀ᵐ ω ∂S.P, interiorWindowGood a u b (η' ω)) ∧
    ∀ ε : ℝ, 0 < ε →
      ∃ F : (LQGMetric.DistC × C(ℝ, ℂ)) → InteriorMeshCode,
        Measurable[intrinsicCurveDecoratedSurfaceSigma γ T] F ∧
        ∀ᵐ ω ∂S.P, F (H ω, η' ω) = interiorIntervalObs a u b ε (η' ω) (S.mult ε ω)

def WindowInteriorIntervalInput (𝒮 : SpaceFillingSLEModel) : Prop :=
  InteriorWindowOnHalf 𝒮 (-3) (-2) (-1) (Iic 0) ∧
  InteriorWindowOnHalf 𝒮 1 2 3 (Ici 0)

end MatedCRT

