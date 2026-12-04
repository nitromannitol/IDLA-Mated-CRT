import MatedCRT.FirstPass.Derived.Counted
import MatedCRT.FirstPass.Derived.ZeroConeAreaCoordinateChangeProof
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4Proof
import MatedCRT.FirstPass.Derived.BG20FrozenWindowLawComparisonProof
import MatedCRT.FirstPass.Derived.MatingOfTreesCellSideInputsProof
import MatedCRT.FirstPass.Derived.GMS21CanonicalTutteLPQuenched
import MatedCRT.FirstPass.Derived.GMS21CanonicalTutteLPQuenchedLiterature
import MatedCRT.FirstPass.Derived.WindowFrontierJordanTransfer
import MatedCRT.FirstPass.Derived.PlanarBMConePoints.Holds
import MatedCRT.FirstPass.Derived.BrownianBeurling.BrownianBeurlingEstimateProof
import MatedCRT.FirstPass.Derived.PeanosphereTriplePoints.CellSideOfPeanosphere
import MatedCRT.FirstPass.Derived.PeanosphereTriplePoints.ContinuumCover
import MatedCRT.FirstPass.Derived.GFFLocalRegularity.Main
import MatedCRT.FirstPass.Derived.ConeAnnulusAreaLawEquivalenceHolds
import MatedCRT.FirstPass.Derived.LQGMeasureChartMain
import MatedCRT.FirstPass.Derived.PeanosphereTriplePoints.PeanosphereTriplePointsHolds
import MatedCRT.FirstPass.Derived.GMS21Theorem310Bridge
import MatedCRT.FirstPass.Derived.SheffieldWangEnvelopeHolds
import MatedCRT.FirstPass.Derived.ZeroConeLemmaA4LawFinal
import MatedCRT.FirstPass.Derived.ZeroConePolygonalConfigurationHolds
import MatedCRT.FirstPass.Derived.ZeroConePolygonalConfigurationOfCoupling
import MatedCRT.FirstPass.S2y.ConeFieldScalingHolds
import MatedCRT.FirstPass.S6r.ShortWindowHolds
import MatedCRT.FirstPass.Derived.InteriorIntervalCanonicalBridge
import MatedCRT.FirstPass.Derived.CanonicalCountedFormsLocalSpeed

/-!
# Axiom audit of the derived counted forms

Each line must print only `propext`, `Classical.choice` and `Quot.sound`.
-/

#print axioms MatedCRT.closed_1_4_lp_noSC_noSup_derivedInputs
#print axioms MatedCRT.closed_1_6_lp_noSC_noSup_derivedInputs
#print axioms MatedCRT.closed_2_3_lp_derivedInputs
#print axioms MatedCRT.closed_2_4_lp_derivedInputs
#print axioms MatedCRT.closed_2_5_lp_derivedInputs
#print axioms MatedCRT.closed_2_6_lp_derivedInputs
#print axioms MatedCRT.closed_2_19_ownBinders_derivedInputs
#print axioms MatedCRT.closed_3_3_ownBinders_derivedInputs
#print axioms MatedCRT.closed_3_4_ownBinders_derivedInputs
#print axioms MatedCRT.closed_3_5_lp_derivedInputs
#print axioms MatedCRT.closed_3_6_lp_uniform_derivedInputs
#print axioms MatedCRT.closed_3_7_lp_derivedInputs
#print axioms MatedCRT.closed_4_1_lp_derivedInputs
#print axioms MatedCRT.FirstPassClosure.closed_4_2_lp_derivedInputs
#print axioms MatedCRT.closed_4_7_ownBinders_derivedInputs
#print axioms MatedCRT.closed_4_8_lp_derivedInputs
#print axioms MatedCRT.FirstPassClosure.closed_5_1_lp_noSup_derivedInputs
#print axioms MatedCRT.closed_5_2_ownBinders_derivedInputs
#print axioms MatedCRT.closed_5_3_clean_derivedInputs
#print axioms MatedCRT.closed_6_1_lp_noSup_derivedInputs
#print axioms MatedCRT.closed_6_4_lp_derivedInputs
#print axioms MatedCRT.closed_6_10_lp_derivedInputs
#print axioms MatedCRT.closed_7_1_lp_derivedInputs
#print axioms MatedCRT.closed_8_1_lp_noSup_derivedInputs
#print axioms MatedCRT.firstPass_2_17_ownBinders_derivedInputs
#print axioms MatedCRT.S3c.firstPass_3_1_faithful_derivedInputs
#print axioms MatedCRT.firstPass_4_6_h35c_derivedInputs
#print axioms MatedCRT.FirstPass64.firstPass_6_5_uniform_derivedInputs
#print axioms MatedCRT.LIClosed68Y.firstPass_6_7_derivedInputs
#print axioms MatedCRT.LIClosed68Y.firstPass_6_8_derivedInputs
#print axioms MatedCRT.LIClosed68Y.firstPass_6_9_derivedInputs

-- Results of the counted forms (some take named hypotheses, listed in their statements): the coordinate change of
-- the area measure of the zero cone, with no hypothesis (Sheffield–Wang, arXiv:1605.06171), and Lemma A.4 of
-- Gwynne–Miller–Sheffield (arXiv:1705.11161) from the open hypothesis `ZeroConeUniformRootLemmaA4` (Lemma A.4 at
-- uniform roots of dyadic squares).
#print axioms MatedCRT.zeroConeAreaCoordinateChange
#print axioms MatedCRT.zeroConeLemmaA4

-- The frozen window law comparison (Berestycki–Gwynne, arXiv:2003.10320), under the hypotheses listed in its
-- statement.
#print axioms MatedCRT.bg20FrozenWindowLawComparison

-- The Brownian inputs of the cell-side identity, from the named hypotheses `PlanarBMNoTwoSidedConePoints` and
-- `CorrelatedBMTraversalTriplePointsNoContinuum`.
#print axioms MatedCRT.correlatedBMNoCommonLocalMin
#print axioms MatedCRT.validEnvTriplePointsNoContinuum
#print axioms MatedCRT.matingOfTreesCellSideIdentity_of_literature

-- Forms of the premise `tutteLP` from the quenched unit-scale convergence of the zero cone; they take the named
-- hypotheses listed in their statements.
#print axioms MatedCRT.tutteLP_canonical_of_theorem310_quenchedZeroCone_edgeCountCode
#print axioms MatedCRT.tutteLP_canonical_of_theorem310_quenchedZeroCone
#print axioms MatedCRT.tutteLP_canonical_of_theorem310_quenchedZeroCone_literature

-- The Jordan frontier of the windows from the named hypothesis `WindowFrontierJordanGenuineCurve` (one curve per
-- correlated pair).
#print axioms MatedCRT.windowFrontierJordanInput_of_genuineCurve

-- Planar Brownian motion has no two-sided cone points of angle less than `π` (Le Gall, Saint-Flour XX, Chapter III,
-- Theorem 3(i)) and the correlated pair has no common local minimum, with no named hypothesis; and the cell-side
-- identity from the named hypothesis `CorrelatedBMTraversalTriplePointsNoContinuum`.
#print axioms MatedCRT.PlanarBMConePoints.noTwoSidedConePoints
#print axioms MatedCRT.planarBMNoTwoSidedConePoints
#print axioms MatedCRT.correlatedBMNoCommonLocalMin_holds
#print axioms MatedCRT.matingOfTreesCellSideIdentity_of_triplePoints

-- Proved inputs of the counted forms: the Beurling estimate for planar Brownian motion (Lawler, Theorem 3.76).
#print axioms MatedCRT.BrownianBeurling.brownianBeurlingEstimate

-- The cell-side identity from the hypotheses `PlanarBMNoTwoSidedConePoints` and
-- `CorrelatedBMPeanosphereTriplePointsNoContinuum` (triple points of Peanosphere curves), both proved by declarations
-- audited in this file (`planarBMNoTwoSidedConePoints` above, `correlatedBMPeanosphereTriplePointsNoContinuum_holds`
-- below); and a covering lemma for continua.
#print axioms MatedCRT.validEnvTriplePointsNoContinuum_of_peanosphere
#print axioms MatedCRT.matingOfTreesCellSideIdentity_of_peanosphere
#print axioms MatedCRT.PeanosphereTriplePoints.not_containsNondegenerateContinuum_of_subset_biUnion

-- A proved input of the coordinate change of the LQG measure: the local negative regularity of the zero-boundary
-- Gaussian free field on a disc (De Nitti–Schweiger, arXiv:2301.13781v4, Proposition 2.1).
#print axioms MatedCRT.GFFLocalRegularity.zeroBoundaryGFFLocalRegularity

-- A proved input of the premise tutteLP: the mutual absolute continuity of the area measures of the quantum cones
-- on a bounded annulus.
#print axioms MatedCRT.coneAnnulusAreaLawEquivalence

-- A proved input of the counted forms: Theorem 3.10 of Gwynne–Miller–Sheffield, arXiv:1807.07515.
#print axioms MatedCRT.gmsTheorem310

-- The coordinate change of the LQG measure for all inverse charts from the envelope statement of Sheffield–Wang.
#print axioms MatedCRT.lqgMeasureChartStmt_of_envelope

-- The triple points of the Peanosphere curves of the correlated Brownian pair contain no continuum.
#print axioms MatedCRT.PeanosphereTriplePoints.correlatedBMPeanosphereTriplePointsNoContinuum_holds

-- The envelope bounds of Sheffield–Wang (2016), proof of Theorem 1.2.
#print axioms MatedCRT.sheffieldWangEnvelope_holds

-- The law clause of Lemma A.4 of Gwynne–Miller–Sheffield, arXiv:1705.11161.
#print axioms MatedCRT.zeroConeUniformRootLemmaA4Law_holds

-- The polygonal configuration of the zero cone from the law clause of Lemma A.4.
#print axioms MatedCRT.ZeroConePolygonal.zeroConePolygonalConfiguration_of_lemmaA4Law
-- The polygonal configuration of the zero cone for every mating-of-trees coupling.
#print axioms MatedCRT.ZeroConePolygonal.zeroConePolygonalConfiguration_holds

-- The scaling step of the cone field, with no hypothesis.
#print axioms MatedCRT.LQGMeasure.coneFieldScalingStep_holds
-- The cone transfer of the annulus iterate, with no hypothesis.
#print axioms MatedCRT.Lemma68Window.annulusIterateConeTransfer_holds
-- The prevalence of good radii in short windows, with no hypothesis.
#print axioms MatedCRT.Lemma68Window.shortWindowGoodRadiusPrevalence_holds

-- The local speed recovery input at the canonical model from the interior interval input.
#print axioms MatedCRT.FirstPass.Derived.bg20LocalSpeedRecoveryInput_canonical_of_interval
-- The Tutte-type estimate at the canonical model from the couplings.
#print axioms MatedCRT.FirstPass.Derived.tutteLP_canonical_of_coupling
-- The counted forms through the local speed recovery input.
#print axioms MatedCRT.FirstPass.Derived.closed_1_4_quantumConeScaling_coneDimension_markovLimit_noHN5_noHN8_tutteLP_localSpeed
#print axioms MatedCRT.FirstPass.Derived.closed_1_6_quantumConeScaling_coneDimension_markovLimit_noHN5_noHN8_tutteLP_localSpeed
#print axioms MatedCRT.FirstPass.Derived.closed_1_4_quantumConeScaling_coneDimension_markovLimit_canonical_of_coupling_tutteLP_localSpeed
#print axioms MatedCRT.FirstPass.Derived.closed_1_6_quantumConeScaling_coneDimension_markovLimit_canonical_of_coupling_tutteLP_localSpeed
#print axioms MatedCRT.FirstPass.Derived.closed_1_4_quantumConeScaling_coneDimension_canonical_of_coupling_tutteLP_localSpeed
#print axioms MatedCRT.FirstPass.Derived.closed_1_6_quantumConeScaling_coneDimension_canonical_of_coupling_tutteLP_localSpeed
