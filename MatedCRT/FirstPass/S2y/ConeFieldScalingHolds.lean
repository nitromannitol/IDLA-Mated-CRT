import MatedCRT.FirstPass.S2y.LateralAssembly250
import MatedCRT.FirstPass.Derived.QuantumConeScalingDerived

/-!
# The scaling step of the cone field, with no hypothesis

`ConeFieldScalingStep` holds with no hypothesis. It is `coneFieldScalingStep_proved_radial` applied to
`quantumConeScalingInput_derived`.

## Main statements

* `coneFieldScalingStep_holds`: `ConeFieldScalingStep`.
-/

set_option autoImplicit false

namespace MatedCRT.LQGMeasure

/-- `ConeFieldScalingStep` holds with no hypothesis: `coneFieldScalingStep_proved_radial` applied to
`quantumConeScalingInput_derived`. -/
theorem coneFieldScalingStep_holds : ConeFieldScalingStep :=
  coneFieldScalingStep_proved_radial MatedCRT.FirstPass.Derived.quantumConeScalingInput_derived

end MatedCRT.LQGMeasure
