import MatedCRT.FirstPass.S6r.ShortWindowClosed
import MatedCRT.FirstPass.LPBridge.ConeMeanZeroRestrictionFinal
import MatedCRT.FirstPass.Derived.LQGMeasureInputs
import MatedCRT.FirstPass.Derived.UpperVolumeTail

/-!
# The cone transfer of the annulus iterate and the prevalence of good radii in short windows, with no hypothesis

`AnnulusIterateConeTransferStep` and `ShortWindowGoodRadiusPrevalenceStmt` hold with no hypothesis. The first is
`annulusIterateConeTransfer` applied to `fpConeMeanZeroRestriction_holds`. The second is
`shortWindowGoodRadiusPrevalence_closed` applied to `wholePlaneLQGExistenceStep_holds`,
`wholePlaneLQGCoordinateChangeStep_holds`, `wholePlaneUpperVolumeTailStep_holds` and
`fpConeMeanZeroRestriction_holds`.

## Main statements

* `annulusIterateConeTransfer_holds`: `AnnulusIterateConeTransferStep`.
* `shortWindowGoodRadiusPrevalence_holds`: `ShortWindowGoodRadiusPrevalenceStmt`.
-/

set_option autoImplicit false

namespace MatedCRT.Lemma68Window

/-- `AnnulusIterateConeTransferStep` holds with no hypothesis: `annulusIterateConeTransfer` applied to
`fpConeMeanZeroRestriction_holds`. -/
theorem annulusIterateConeTransfer_holds : AnnulusIterateConeTransferStep :=
  annulusIterateConeTransfer MatedCRT.ConeMeanZeroRestriction.fpConeMeanZeroRestriction_holds

/-- `ShortWindowGoodRadiusPrevalenceStmt` holds with no hypothesis: `shortWindowGoodRadiusPrevalence_closed` applied
to `wholePlaneLQGExistenceStep_holds`, `wholePlaneLQGCoordinateChangeStep_holds`,
`wholePlaneUpperVolumeTailStep_holds` and `fpConeMeanZeroRestriction_holds`. -/
theorem shortWindowGoodRadiusPrevalence_holds : ShortWindowGoodRadiusPrevalenceStmt :=
  shortWindowGoodRadiusPrevalence_closed MatedCRT.FirstPass.Derived.wholePlaneLQGExistenceStep_holds
    MatedCRT.FirstPass.Derived.wholePlaneLQGCoordinateChangeStep_holds
    MatedCRT.FirstPass.Derived.wholePlaneUpperVolumeTailStep_holds
    MatedCRT.ConeMeanZeroRestriction.fpConeMeanZeroRestriction_holds

end MatedCRT.Lemma68Window
