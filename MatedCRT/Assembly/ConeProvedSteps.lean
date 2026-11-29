import MatedCRT.Assembly.ProvedSteps
import MatedCRT.FirstPass.Derived.Counted
import MatedCRT.FirstPass.S2g.Draft24
import MatedCRT.FirstPass.S4d.ScaleBridge
import MatedCRT.FirstPass.S4d.HorizonUnique
import MatedCRT.FirstPass.Derived.ConeRescaledFieldHolds
import MatedCRT.FirstPass.Derived.CoreExitTimeFromBG20
import MatedCRT.FirstPass.Derived.QuantumConeScalingDerived
import MatedCRT.FirstPass.Derived.EnvironmentScalingHolds
import MatedCRT.Proofs.Sec2.ConeFamilyMeasurable.RadialContainment

/-!
# The harmonic balls of the quantum cone, with no hypothesis

Lemma 2.3, the Draft forms of Lemmas 2.4 and 2.5 (the harmonic balls of the cone up to the half-ball time, and their
scale invariance), and the measurability of the family of Lemma 2.4 as a function of the field are proved for every
space-filling SLE model, from the quantum cone scaling of the first-pass results.

## Main statements

* `coneHarmonicBallsStmt_holds`: Lemma 2.3.
* `coneHarmonicBallsUpToFixedTimeStmt_holds`: Lemma 2.4.
* `coneScaleInvarianceUpToFixedTimeStmt_holds`: Lemma 2.5.
* `coneFamilyAEMeasurableStep_holds`: the family of Lemma 2.4 is almost surely a measurable function of the field.
-/

set_option autoImplicit false

open MeasureTheory

namespace MatedCRT

/-- **Lemma 2.3** (harmonic balls of the quantum cone), with no hypothesis. -/
theorem coneHarmonicBallsStmt_holds : ConeHarmonicBallsStmt :=
  closed_2_3_lp_derivedInputs FirstPass.Derived.quantumConeScalingInput_derived

/-- **Lemma 2.4** (Draft form: the harmonic balls of the cone up to the half-ball time, with the uniqueness of the
time), with no hypothesis. -/
theorem coneHarmonicBallsUpToFixedTimeStmt_holds : ConeHarmonicBallsUpToFixedTimeStmt :=
  coneHarmonicBallsUpToFixedTimeStmt_of_canonical coneCanonicalHalfBallStep_holds coneHalfBallClosureInsideStep_holds

/-- **Lemma 2.5** (Draft form: scale invariance of the cone harmonic balls up to the half-ball time), with no
hypothesis. -/
theorem coneScaleInvarianceUpToFixedTimeStmt_holds : ConeScaleInvarianceUpToFixedTimeStmt :=
  coneScaleInvarianceUpToFixedTimeStmt_of_canonical coneCanonicalHalfBallStep_holds
    coneHalfBallClosureInsideStep_holds (closed_2_5_lp_derivedInputs FirstPass.Derived.quantumConeScalingInput_derived)
    (coneRescaledHalfBallHorizonUnique_fp coneCanonicalHalfBallStep_holds coneHalfBallClosureInsideStep_holds
      (FirstPass.Derived.coneRescaledMeasureIsConeFieldInput_of_scaling
        FirstPass.Derived.quantumConeScalingInput_derived))

/-- The family of Lemma 2.4 is almost surely a measurable function of the field (`ConeFamilyAEMeasurableStep`), with
no hypothesis. -/
theorem coneFamilyAEMeasurableStep_holds : ConeFamilyAEMeasurableStep :=
  coneFamilyAEMeasurableStep_of_numbered_results coneHarmonicBallsUpToFixedTimeStmt_holds
    coneScaleInvarianceUpToFixedTimeStmt_holds FirstPass.Derived.volumeGrowthStmt_holds
    FirstPass.Derived.quantumConeScalingInput_derived
    (lqgMeasurePropertiesStmt_of_scaling FirstPass.Derived.quantumConeScalingInput_derived)

end MatedCRT
