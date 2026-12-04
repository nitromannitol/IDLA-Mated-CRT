# IDLA count ledger (numbered results)

One row per paper-owned numbered result of "Internal DLA on mated-CRT maps": the 42 rows of
docs/campaign/INVENTORY.tsv whose kind starts with `paper-owned` (results 1.4 to 8.1, and A.1 to A.4). The 14 rows of
kind `cited` are not counted here. Two extra rows (B6) give the counted forms that replace `firstPassMain_1_4` and
`firstPassMain_1_6` (audit R1 B6; those two are not counted: Main.lean:46, :74).

## Columns

- **Counted declaration**: the Lean name of the declaration the row counts; file:line is its location.
- **Kind**: `COUNTED (proof)` if the body is a tactic proof or a multi-step term. `DERIVED (file)` if the body is a
  one-line application of another theorem, located in `file`; the proof of the row is there.
- **Binder classes**: each explicit or implicit binder is classed by the file that defines its Prop:
  External, Frozen, Proposed, HB (Harmonic-Balls-LQG/HarmonicBalls/Draft), HBdef (other HarmonicBalls), model core
  (CertifiedReferenceModel and CertifiedReferenceModelCore, SLERef/Certified.lean:54 and FirstPass/S5qe.lean:33; class `model core`, lead li 2026-11-11 08:20), data (SpaceFillingSLEModel, `ν`), Def (MatedCRT/Defs), Step (a paper step outside
  Frozen, External and Proposed), DRAFT (MatedCRT/Draft, a Draft statement of this paper), Proof? (defined in a
  non-Frozen FirstPass or Proofs file, to be examined), std (Mathlib types). A binder whose Prop is an alias (its
  definition is one identifier) takes the class of the target when the target is Proposed, External, HB or DRAFT.
- **Flagged binders**: binders of class DRAFT, Step or Proof?. Under the literature-binder rule these must be replaced
  by theorems, except `hND` (LQGMeasureNonDyadicDilationPart), kept by operator ruling (tasks/li.md:196; req 104a). A
  row with `none` has no flagged binder.

## Open items for the lead

- **3.1 (audit m3).** `closed_3_1` concludes `DiscretePotentialTightnessCorrectedStmt`, the weak form; it is not
  counted. Two earlier candidate names for 3.1 were never declared and are not used. The counted candidates are
  `firstPass_3_1_faithful` (FirstPass/S3c.lean:125, samplewise form, `DiscretePotentialTightnessPointwiseStmt`) and
  `firstPass_3_1_countable` (FirstPass/S3c/CountableFamilies.lean:97, countable families). The Draft
  (Draft/Section3.lean:42) has no `IsOpen D`; both candidates assume `IsOpen D`. The row uses the samplewise form. The
  Lead decision (lead li 2026-11-11 08:20): "domain" in the corrected tex l.981-986 ("every connected domain D ⊂ B_ρ") means an open connected set (the standard convention of potential theory), so `IsOpen D` is the printed hypothesis, not an addition; the "not in the paper" flag is dropped. The choice of the samplewise form is not changed by this decision.
- **1.4 and 1.6 (audit B6).** Counted as `closed_1_4_lp_noSC_noSup` and `closed_1_6_lp_noSC_noSup` (Closure/LssDerived.lean:54 and :95; MQ-li-4), which apply `closed_1_4_lp_noSC` and `closed_1_6_lp_noSC` (Closure/Clean14And16LPNoSC.lean;
  rule 1, see the section on LP forms). The earlier counted forms are `closed_1_4_full` and `closed_1_6_full`
  (Closure/Final14Full.lean), the same binders as `firstPassMain_1_4_full` and `firstPassMain_1_6_full` (FirstPass/Main.lean,
  section Counted). Their only flagged binder is `hND`.
- **5.1 (audit m1).** `closed_5_1` binds `hcell`; the wrapper `closed_5_1_cellRewire` (Closure/CellRewire.lean) applies
  `adjacentCellsMeetAeStep` instead. Both still bind paper-step inputs (`h22`, `h24c`, `h27`, `hG15`); see the flags.
- **2.13 (audit m1).** `closed_2_13` binds `hcell`; the wrapper `closed_2_13_cellRewire` (Closure/CellRewire.lean)
  has no `hcell`.
- **Candidates not named in tasks/li.md**: 2.4, 2.5, 2.17, 4.1, 4.2, 5.3, 6.1, 7.1, 8.1, A.2, A.3, A.4 (2.6 and 6.5 are confirmed by the lead, p2-ledger-lp-counted-status). The
  generator picked the declaration with the name stated in the row; the lead to confirm each.
- **Draft binders in counted forms.** Several rows bind `VolumeGrowthStmt` (2.7, DRAFT `h27`) or
  `ExitTimeUpperBoundStmt` (2.18, DRAFT `h218`) or other Draft statements of this paper. The flags show which.

## Lead decisions of 2026-11-11 08:20 and operator items

- Row 3.1: `IsOpen D` is the printed hypothesis (domain = open connected set); the "not in the paper" flag is dropped
  (lead li 2026-11-11 08:20).
- Binder class `model core` for `CertifiedReferenceModel` and `CertifiedReferenceModelCore` (SLERef/Certified.lean:54,
  SLERef/S5qe); as now (lead li 2026-11-11 08:20).
- hE1 `ConeCircleLawUniqueStep` and hE2 `ConeReferenceExistsStep`: keep class Frozen (FirstPass/Frozen/S2i.lean:16, :27).
- Blockers owned by other workers, not worked here: h35 in 4.1, 4.2, 4.6 (z12, H35CorrectedRewire.lean); hG15 and h215
  (5.1, 5.4), h22 in 5.1 and 5.4, hnj, hcan, hcl in 4.2 (z9, Clean51And54.lean, Steps42.lean).

**FOR OPERATOR.**

- Literature binders hLit, hBM, hCC, hμ are class `HB Proposed` with locators S2VG/Literature.lean:48, :26, :34 and
  S4S6c/LitConeLQG68.lean:26. They are not staged in MatedCRT/External. hLit and hBM are proved in HB and hCC in IDLA (theorem names in the binder table below); hμ remains a named hypothesis, for the operator.
- `hcone : FrozenConeEnvironmentScaling 𝒮` (Frozen/S3S4.lean:27) holds for every model with the three SLE closure inputs. The counted
  4.1 form `firstPass_4_1_ownBinders_counted` (H35CorrectedRewire.lean:62) and the 4.2 copy `firstPass_4_2_final_h35c`
  (H35CorrectedRewire.lean:64) bind it. The 4.1 cone-law form `firstPass_4_1_coneLaw_h35c` binds
  `FrozenConeScalingLaw` instead (Frozen/S4S6c.lean:18). The 4.2 row needs the same replacement; the operator decides.
- 4.6 copy (z12): operator decision needed, add `h28` (or `hC`) to `firstPass_4_6_corrected`'s copy.
- Import clash (resolved, lead operator note li 2026-11-11 08:44): the two-argument `MatedCRT.ratPoint` (CircleAverage.lean:23) is renamed `MatedCRT.rationalGridPoint`; the one-argument `ratPoint` (LawCode.lean:24) keeps its name. Pure rename, no statement change.
- The Frozen binders `hexc` (FrozenBrownianOutwardExcursionAtExit) and `hcone` (FrozenConeScalingLaw) are added to the
  5.3 and 4.1 rows as inputs of `closed_3_5` and of the cone-law route; the operator to confirm.

## MQ-li-4 counted-form switch (lead decision, operator note 13:14 UTC)

Rows 1.4, 1.4n, 1.6, 1.6n, B6 (1.4 and 1.6), 5.1, 5.1lp, m1 (5.1 cellRewire), 6.1, 6.1lp, 8.1 and 8.1lp count the `_noSup` wrapper of their declaration in MatedCRT/FirstPass/Closure/LssDerived.lean (commit 3588558d). Each wrapper is its base declaration with `hsup : FrozenLeastSupersolutionMemCone 𝒮` replaced by `h27 : VolumeGrowthStmt` (DRAFT, Draft/Section2.lean:121), except `closed_5_1_cellRewire_noSup`, which drops `hsup` (h27 was already a binder). The base name stays as the "applies" chain entry. Under rule 1 the `_noSup` form is not a strict sub-list of its base (one binder swapped); it is counted by the lead decision. The Frozen count drops by one, the DRAFT count rises by one (h27, flagged), except m1 (Frozen drops by one). `FrozenLeastSupersolutionMemCone` is DERIVED (FROZEN-PROVENANCE.md, row 72).

## LP forms under the counting rule (p2-ledger-lp-counted-status, 2026-11-11)

Rule 1 (lead): an `_lp` or `_noSC` form is the counted form of its row iff its binder list is a strict sub-list of the base form's binder list (same names and types, same conclusion). If no binder is discharged, the form is an alias and the base row stays counted (DUPLICATES.md D11). If a binder is added or strengthened, the form is an LP alternative and is not counted. The check compared the binder lists (names and type text) and the conclusions of the Lean signatures at HEAD 77939262 (re-checked after 0a692f2d; the only cited file changed in between is Clean2xLP.lean, by a docstring edit, and its line numbers and binder lists are unchanged).

| Row | LP form (file:line) | Base form compared (file:line) | Outcome |
|---|---|---|---|
| 1.4 | `closed_1_4_lp_noSC` (Clean14And16LPNoSC.lean:24); `closed_1_4_lp` (Final14LP.lean:35) | `closed_1_4_full` (Final14Full.lean:21) | Counted: `closed_1_4_lp_noSC_noSup` (LssDerived.lean:54; MQ-li-4), applying `closed_1_4_lp_noSC`. Chain: noSC (hSCHB dropped) inside lp (15 binders dropped) inside full. |
| 1.6 | `closed_1_6_lp_noSC` (Clean14And16LPNoSC.lean:73); `closed_1_6_lp` (Final14LP.lean:89) | `closed_1_6_full` (Final14Full.lean:89) | Counted: `closed_1_6_lp_noSC_noSup` (LssDerived.lean:95; MQ-li-4), applying `closed_1_6_lp_noSC`. Same chain. |
| 2.3 | `closed_2_3_lp` (Clean2xLP.lean:37) | `closed_2_3_lit` (Final23.lean:43); `closed_2_3_lit_noSC` (HSCRewire.lean:166) | Counted: `closed_2_3_lp` (hSCHB, hU, hmeasT, hmin, hGB, hpole dropped vs 2.3). |
| 2.4 | `closed_2_4_lp` (Clean2xLP.lean:77) | `firstPass_2_4_ownBinders` (OwnBinderRewire.lean:133) | Counted (hSC dropped). |
| 2.5 | `closed_2_5_lp` (Clean2xLP.lean:99) | `firstPass_2_5_ownBinders` (OwnBinderRewire.lean:153) | Counted (hSC dropped). |
| 2.6 | `closed_2_6_lp` (Clean2xLP.lean:122) | `firstPass_2_6_ownBinders` (OwnBinderRewire.lean:174) | Counted (hSC dropped). Row 2.6 confirmed. |
| 2.13 | `closed_2_13_lp` (CleanSec23LP.lean:31) | `closed_2_13_cellRewire` (CellRewire.lean:21) | Alias (identical). D10. |
| 3.1 | `closed_3_1_lp` (CleanSec23LP.lean:37) | `firstPass_3_1_faithful` (S3c.lean:125) | LP alternative, not counted. Added: `hBG` (Frozen), `hC` (model core), `ν` (data). Removed: h27, h218 (DRAFT). |
| 3.5 | `closed_3_5_lp` (CleanSec23LP.lean:45) | `closed_3_5_ownBinders` (OwnBinderRewire.lean:57) | Counted (hexc dropped). |
| 3.6 | `closed_3_6_lp_uniform` (CleanSec23LPUniform.lean:30, commit 5953dbf2) | - | Counted (lead op 16:02 (1), GO with conditions); hBE is proved from reference environments (`frozenOneSidedBoundaryContinuityFlooredUniform_of_reference`, FirstPass/Derived/OneSidedBoundaryOfReference.lean:147; at the canonical model `correctedHarmonicConvergence_canonical`). Earlier: CONDITIONAL on hBE = `FrozenOneSidedBoundaryContinuityFlooredUniform` (uniform floored form; cited GMS arXiv:1807.07511v3 Thm 3.9 (3.31) + Lemma 3.11, "as proved (proof of Thm 3.9)"; FROZEN-PROVENANCE row 83, PENDING TRUTH CHECK). |
| 3.7 | `closed_3_7_lp` (CleanSec23LP.lean:61) | `firstPass_3_7_ownBinders` (OwnBinderRewire.lean:103) | Counted (hexc dropped). |
| 4.1 | `closed_4_1_lp` (CleanSec456LP.lean:30) | `firstPass_4_1_coneLaw_ownBinders` (HLsRewire53.lean:65) | Counted (hexc, hcone dropped). |
| 4.2 | `closed_4_2_lp` (Clean42And5LP.lean:47) | `closed_4_2_clean` (Chain42ConeLaw.lean:116) | Counted (hG, hpc, hsmp, hwmp, hpole dropped). |
| 4.8 | `closed_4_8_lp` (CleanSec456LP.lean:38) | `closed_4_8_corrected_ownBinders` (OwnBinderRewire.lean:71) | Counted (hexc dropped). |
| 5.1 | `closed_5_1_lp` (Clean42And5LP.lean:79) | `closed_5_1_clean` (Clean51And54.lean:40) | Counted as `closed_5_1_lp_noSup` (LssDerived.lean:353; MQ-li-4), applying `closed_5_1_lp` (hμae, hSB, hU, hexc, hG, hLoc, hpair, hmeasT, hmin dropped). |
| 5.3 | `closed_5_3_lp` (Clean42And5LP.lean:108) | `closed_5_3_clean` (HLsRewire53.lean:109) | Alias (identical). D11. |
| 5.4 | `closed_5_4_lp` (Clean42And5LP.lean:130) | `closed_5_4_clean` (Clean51And54.lean:73) | Alias (identical). D11. |
| 6.1 | `closed_6_1_lp` (Clean61And71LP.lean:43) | `closed_6_1_clean` (Clean61And81.lean:31) | Counted as `closed_6_1_lp_noSup` (LssDerived.lean:257; MQ-li-4), applying `closed_6_1_lp` (11 binders dropped). |
| 6.4 | `closed_6_4_lp` (CleanSec456LP.lean:45) | `firstPass_6_4_uniform` (S6p.lean:213) | Counted (hR dropped; the conclusion is the same constant, written `FirstPass64.` in the LP file). |
| 6.5 | none | none | `firstPass_6_5_uniform` (S6q.lean:26) confirmed by the operator decision (tasks/li.md:373). |
| 6.10 | `closed_6_10_lp` (CleanSec456LP.lean:52) | `closed_6_10_ownBinders` (OwnBinderRewire.lean:123) | Counted (hR dropped). |
| 7.1 | `closed_7_1_lp` (Clean61And71LP.lean:84) | `closed_7_1_clean` (Clean71.lean:42) | Counted (7 binders dropped). |
| 8.1 | `closed_8_1_lp` (Clean81LP.lean:43) | `closed_8_1_full` (Clean81Full.lean:19) | Counted as `closed_8_1_lp_noSup` (LssDerived.lean:295; MQ-li-4), applying `closed_8_1_lp` (13 binders dropped; the 8 DRAFT binders and h24c are kept). |

The forms 1.4n, 1.6n and 2.3lp are rows of their own in the table; each is the same declaration as the counted form of its row. The rows of the table were edited by hand after the generator run to record these outcomes.

## Existence of the coupling

Status: **PENDING TRUTH CHECK**. Existence is not proved in this repository; it is a cited literature input. It concerns
the valid environments `MatedCRTEnv.IsValid 𝒮 γ` (MatedCRT/Defs/Setting.lean:142).

- **Literature inputs named.** `IsMatingOfTreesCoupling` (LatticeProb module
  `LatticeProb.LQG.MatedCRT.Frozen.IsMatingOfTreesCoupling` (Lattice-Probability/LatticeProb/LQG/MatedCRT/Frozen/IsMatingOfTreesCoupling.lean:61); MatedCRT/Defs/Setting.lean:7, MatedCRT/Defs/Setting.lean:14, MatedCRT/Defs/Setting.lean:157-165) is the coupling
  conjunct of `IsValid`. `MatedCRTEnv.IsValid` (Setting.lean:142) has the fields `isQuantumCone`, `isLQGMeasure`,
  `isSLE` and the coupling. `HasReferenceEnvironments 𝒮` (MatedCRT/FirstPass/SLERef/Reference.lean:42) gives valid
  environments for every γ ∈ (0,2); it is a conjunct of `CertifiedReferenceModel ν 𝒮` (SLERef/Certified.lean:54, :54).
- **Corrected-tex invocations** (paper/idla_mated_crt-corrected.tex):
  - l.179-180: "mating-of-trees bijections" as the analogy for the mated-CRT map, citing [ghs-mating-survey].
  - l.189-191: "Let h be the random distribution on C corresponding to a γ-quantum cone ... Let η be a whole-plane
    space-filling SLE, independent of h, with parameter κ = 16/γ² ∈ (4,∞)."
  - l.427 (Definition [def:quantum-cone], circle-average embedding) and l.466-472 (μ_h, the γ-LQG area measure).
  - l.611-612 and l.624: whole-plane space-filling SLE η, "see [ghs-mating-survey, Section 3.6]".
  - The paper has no numbered theorem stating existence of the coupling; the pair (h, η) is given by l.189-191 and
    l.611-632. Truth check for the lead: whether the pairing is the cited mating-of-trees input or a paper-own claim.
- **Proved here.** The GFF conjunct: `MatedCRT.GFFExistence.exists_harmonicBalls_isWholePlaneGFF`
  (MatedCRT/FirstPass/LPBridge/GFFExistence.lean:22, commit cf7f8cd): ∃ Ω, a measurable space, a probability P, hC,
  hcirc with `HarmonicBalls.IsWholePlaneGFF P hC hcirc`.
- **Open conjuncts of `IsValid`** (reports/z8.md (c)): (i) the radial law of `isQuantumCone`, `∃ ν, IsBMConditionedPositive
  (lqgQ γ - γ) ν ∧ P.map (radialProcess ∘ hcirc) = quantumConeRadialLaw γ ν` (locator MQ-li-8; no External Prop yet);
  (ii) `isLQGMeasure : IsLQGMeasure S.P γ S.hcirc S.μ`, cited via `FPWholePlaneLQGExistence`
  (FirstPass/Frozen/S5S6S7.lean:13).
- **Effect on the ledger.** The Draft statements quantify over all `S : MatedCRTEnv Ω` with `S.IsValid 𝒮 γ`, so the
  counted implications do not use an existence statement. Existence matters only for non-vacuity of the statements.

## Own-binder wrappers

File `MatedCRT/FirstPass/Closure/OwnBinderRewire.lean` (new). Each wrapper takes the binders of its counted form minus
the Draft binder, which is supplied by a cited or counted theorem:

- `VolumeGrowthStmt` (h27; Lemma 2.7, cited, BG20 Lemma A.1) by `volumeGrowthStmt_of_berestyckiGwynne hBG`
  (Proofs/Sec3/ConeBallMass.lean:17), with the binder `hBG : FrozenBerestyckiGwynneConeBallMass` (class Frozen,
  FirstPass/Frozen/S5Cited.lean:28).
- `ExitTimeUpperBoundStmt 𝒮` (h218; Lemma 2.18, cited, BG20 Prop 5.1) by `CertifiedReferenceModel.exitTimeUpperBound hC`
  (FirstPass/SLERef/Certified.lean:135), with the binder `hC : CertifiedReferenceModel ν 𝒮` (class core; defined in
  SLERef/Certified.lean:54, not in MatedCRT/External: staging for the lead).
- h33 and h35c of 3.7 by the wrappers of 3.3 and 3.5.

Wrappers (the rows above are updated): `closed_2_19_ownBinders` (line 39), `closed_3_3_ownBinders` (line 45), `closed_3_4_ownBinders` (line 51), `closed_3_5_ownBinders` (line 57), `closed_4_7_ownBinders` (line 65), `closed_4_8_corrected_ownBinders` (line 71), `closed_5_2_ownBinders` (line 79), `firstPass_2_17_ownBinders` (line 85), `firstPass_3_1_ownBinders` (line 92), and `firstPass_3_7_ownBinders` (line 103) (row 3.1 kept on `firstPass_3_1_faithful`). Second batch: `closed_2_2_ownBinders` (line 116), `closed_6_10_ownBinders` (line 123), `firstPass_2_4_ownBinders` (line 133), `firstPass_2_5_ownBinders` (line 153), `firstPass_2_6_ownBinders` (line 174), `firstPass_4_1_ownBinders` (line 211, partial). No flagged binder remains in the first ten; the partial ones keep the flags shown in their rows.

**Expected versus available (rows not yet wrapped).** Each line gives the Draft type a binder needs, the counted
theorem that concludes it, and the reason it is not wrapped.

- h22 `LQGMeasurePropertiesStmt` (2.5, 2.6, 4.2, 5.1): available `closed_2_2_lit` (Closure/Final22.lean:37), binders
  `hscale : QuantumConeScalingInput` (External/QuantumCone.lean:16), `hBG` (Frozen), `hND` (kept). Leaf wrapped as `closed_2_2_ownBinders` (line 116), used by 2.5 and 2.6.
- h23 `ConeHarmonicBallsStmt` (4.2) and hcone (7.1): available `closed_2_3_lit` (2.3), binders via h22 and `hND` (kept).
- h28 `CellSizeEstimateStmt`, h210 `DegreeMeasureConvergenceStmt`, h211 `RandomWalkToLBMStmt`, h214
  `GreenKernelUpperBoundStmt`, h216 `GreenKernelLowerBoundStmt`, h29 `CountingMeasureConvergenceStmt`: available as
  `CertifiedReferenceModel.*` (SLERef/Certified.lean:100, :107, :123, :127, :131, :103) on `hC`. Used inline by 3.6 and 4.1; no separate leaf wrapper.
- h44 `DiscreteLaplacianBoundCorrectedStmt` (5.3): `closed_4_4` (Closure/Section4.lean:22), binder `𝒮` only.
  h213 `MaximumPrincipleStmt` (5.3): `closed_2_13_cellRewire` (CellRewire.lean:21), binder `𝒮` only.
  h610 `IterativeBoundStmt` (6.1): `closed_6_10` (Section6.lean:30), binders h0, h2, hV, hR (Frozen). Wrapped as `closed_6_10_ownBinders` (line 123).
- **h35 (4.1, 4.2, 4.6), owner z12** (lead li 2026-11-11 08:20) `DiscreteDirichletProblemStmt 𝒮` (Draft/Section3.lean:132).
  Available: `DiscreteDirichletProblemCorrectedStmt 𝒮` (closed_3_5). The uncorrected Prop is concluded only by
  `Assembly/Main.lean:156` from `MainHypotheses`. z12 copies (H35CorrectedRewire.lean): `firstPass_4_1_coneLaw_h35c` (:48),
  `firstPass_4_2_final_h35c` (:217), `firstPass_4_1_ownBinders_h35c`, `firstPass_4_1_ownBinders_counted`. Used by 5.3 (h41) above.
- **BLOCKED h24** `ConeHarmonicBallsUpToFixedTimeStmt` (4.2). Available: `ConeHarmonicBallsUpToFixedTimeCanonicalStmt` (2.4).
- **BLOCKED h24c** `ConeHarmonicBallsUpToFixedTimeCorrectedStmt` (5.1; FirstPass/S2b.lean:43). No counted theorem concludes it.
- **BLOCKED hG15, h215, owner z9** (lead li 2026-11-11 08:20) `GreenFunctionCrudeBoundStmt 𝒮` (Draft/Section2.lean:201; cited 2.15). Expected: this Prop. `firstPass_4_1_ownBinders` (line 211) has h35 as its only Draft binder.
  Available: none (the only occurrences in MatedCRT are binders, e.g. `firstPass_5_4`, S5S6S7.lean:42). Blocks 5.1 and 5.4.
- **hLs (5.3), discharged** `ConeScaleInvarianceCodedStmt` (FirstPass/S2g/LawCoded.lean:20) by `coneScaleInvarianceCoded_ownBinders`
  (HLsRewire53.lean:46) = `firstPass_2_6_coded_of_globalFamilyFactor` (S2g/LawCoded.lean:33) applied to
  `coneGlobalFamilyFactor_ownBinders` (HLsRewire53.lean:41) = `coneGlobalFamilyFactor_proved` (S2i/GlobalFactor.lean:519) with
  `hcan`, `hcl`, `closed_2_2_ownBinders` (h22, keeps `hND`), `volumeGrowthStmt_of_berestyckiGwynne` (h27). Lead li 2026-11-11 08:20.
- **h41 (5.3), discharged** by `firstPass_4_1_coneLaw_ownBinders` (HLsRewire53.lean:65) = `firstPass_4_1_coneLaw_h35c`
  (H35CorrectedRewire.lean:39) with the core reference model `hC` and `closed_3_5` (input `hexc`, Frozen); cone-law input `hcone`
  (`FrozenConeScalingLaw`, Frozen/S4S6c.lean:18). Not the counted 4.1 form.
- **BLOCKED h51, h61, h71, h42** (6.1, 8.1): h51 needs `closed_5_1` (blocked by h24c, hG15); h61 needs the 6.1 result (now `firstPass_6_1_corrected`)
  (blocked by h51); h71 needs `firstPass_7_1` (blocked by hconv); h42 needs `firstPass_4_2_final` (blocked by h35, h24),
  or `Phase2Rewire.lean:338` (not examined this round).
- hconv (7.1), h41 (5.3): `firstPass_4_1` (blocked by h35). h37 (4.6): `firstPass_3_7_ownBinders` (blocked by h35 in 4.6).
- hE1 `ConeCircleLawUniqueStep`, hE2 `ConeReferenceExistsStep` (bound by `firstPass_2_5_canonical_p2`, `firstPass_2_6_corrected_p2`,
  and by the 5.3 route): **resolved** (lead li 2026-11-11 08:20): keep the class Frozen, as the file defines them
  (FirstPass/Frozen/S2i.lean:16, :27; reports/z9.md).

**Classification of the remaining paper-own and Proof? binders.**

| Binder | Prop (location) | Class | Source | Status |
|---|---|---|---|---|
| hND | `LQGMeasureNonDyadicDilationPart` | Step | cited input, not staged | kept by operator ruling (tasks/li.md:196; req 104a); option (A), lead decision: stays a cited input. Cited: paper Fact 2.2 IV (corrected tex:483-488) for phi(z) = s z; DS11 Prop 2.1, SW16 Thm 1.1; the extension to the cone at the origin is the paper's claim (tex:471-472), unwritten; TRUE as typed (MQ-li-3, MEDIUM). MQ-li-13 (13:20 UTC): citation-scope note, SW16 does not cover the cone at the origin (attribution at tex:490-491); no erratum | DERIVED 2026-11-12: lqgMeasureNonDyadicDilationPart_holds (MatedCRT/FirstPass/Derived/ConeDilationRatioHolds.lean), supplied in the counted forms of Derived/Counted.lean. |
| hLit | `MatedCRT.S2VG.LitExistence` (FirstPass/S2VG/Literature.lean:48) | HB Proposed (lead li 2026-11-11 08:20) | HarmonicBalls Harmonic-Balls-LQG/HarmonicBalls/Proposed/LQG.lean (abbrev) | not staged in External; proved in HB: follows from `HarmonicBalls.lqgMeasureExistence_derived` at α₀ = 0 (Harmonic-Balls-LQG/HarmonicBalls/FirstPass/Phase2/LQGMeasureExistenceDerived.lean:25); still a binder of the counted forms of 6.7, 6.8, 6.9 (Derived/Counted.lean) |
| hBM | `LitWholePlaneBallMass` (FirstPass/S2VG/Literature.lean:26) | HB Proposed (lead li 2026-11-11 08:20) | Harmonic-Balls-LQG/HarmonicBalls/Proposed/LQG.lean:154; Ding-Gwynne arXiv:1807.01072 Lemma 3.8 | not staged in External; proved in HB as `HarmonicBalls.wholePlaneLQGBallMassBounds_holds` (Harmonic-Balls-LQG/HarmonicBalls/FirstPass/Phase2/BallMassBoundsHolds.lean:24); still a binder of the counted forms of 6.7, 6.8, 6.9 (Derived/Counted.lean) |
| hCC | `LitCoordChange` (FirstPass/S2VG/Literature.lean:34) | HB Proposed (lead li 2026-11-11 08:20) | HarmonicBalls Harmonic-Balls-LQG/HarmonicBalls/Proposed/LQG.lean (abbrev) | not staged in External; DERIVED: `MatedCRT.FirstPass.Derived.litCoordChange_holds` (MatedCRT/FirstPass/Derived/CoordChangeZero.lean:37), supplied in the counted forms of 6.7, 6.8, 6.9 (Derived/Counted.lean) |
| hμ | `LitQuantumConeLQGMeasureExistence` (FirstPass/S4S6c/LitConeLQG68.lean:26) | HB Proposed (lead li 2026-11-11 08:20) | not checked this round | not staged in External: FOR OPERATOR |
| hnj | `StrictGapFixedTimeUnionStep 𝒮` (FirstPass/S4d/StrictGapReduction.lean:35) | Step | paper-own step | needs proof (4.2) |
| hcan | `ConeCanonicalHalfBallStep` (FirstPass/S2g.lean:81) | Step | paper-own step | needs proof (4.2); owner z9 (lead li 2026-11-11 08:20); kept as binder in 5.3 (HLsRewire53.lean) |
| hcl | `ConeHalfBallClosureInsideStep` (Proofs/Sec2/ConeFamilyMeasurable/StoppedClosure.lean:18) | Step | paper-own step | needs proof (4.2); owner z9; kept as binder in 5.3 (HLsRewire53.lean) |
| hLs | `ConeScaleInvarianceCodedStmt` (FirstPass/S2g/LawCoded.lean:20) | paper-own (coded 2.6) | paper-own | discharged in 5.3: `coneScaleInvarianceCoded_ownBinders` (HLsRewire53.lean:52); its inputs hcan, hcl, hND stay |
| h24c | `ConeHarmonicBallsUpToFixedTimeCorrectedStmt` (FirstPass/S2b.lean:43) | paper-own (corrected 2.4) | paper-own | blocked (5.1) |

## Table

Generated by the z1 ledger script from the repository (`/tmp/z1s/ledger.py` on the work machine). It is a snapshot;
regenerate after any change to a counted declaration.

| Result | Counted declaration | file:line | Kind | Binder classes | Flagged binders | Note |
|---|---|---|---|---|---|---|
| 1.4 | `closed_1_4_lp_noSC_noSup` | MatedCRT/FirstPass/Closure/LssDerived.lean:54 | DERIVED (LssDerived.lean:54, applies `closed_1_4_lp_noSC`, MatedCRT/FirstPass/Closure/Clean14And16LPNoSC.lean:24; chain `closed_1_4_lp`, Final14LP.lean:35) | data 2 core 1 External 1 Step 1 HB 11 Frozen 19 DRAFT 1 (36 binders) | Step:hND; DRAFT:h27 (MQ-li-4) | Rule 1: `closed_1_4_lp` (37 binders) and `closed_1_4_lp_noSC` (36) are strict sub-lists of the earlier counted form `closed_1_4_full` (Final14Full.lean:21, 52 binders), same conclusion. Audit B6 accepted (lead, 05:35 UTC). firstPassMain_1_4 (FirstPass/Main.lean:50) is not counted. |
| 1.4n | `closed_1_4_lp_noSC_noSup` | MatedCRT/FirstPass/Closure/LssDerived.lean:54 | DERIVED (LssDerived.lean:54, applies `closed_1_4_lp_noSC`, MatedCRT/FirstPass/Closure/Clean14And16LPNoSC.lean:24; chain `closed_1_4_lp`, Final14LP.lean:35) | data 2 core 1 External 1 Step 1 HB 11 Frozen 19 DRAFT 1 (36 binders) | Step:hND; DRAFT:h27 (MQ-li-4) | Counted form of row 1.4 (same declaration as row 1.4; switched with it, MQ-li-4). Commit 17ca4173 (z5). Replaces `closed_1_4_full_noSC` (HSCRewire.lean:30; row 1.4 binders minus hSC, hSCHB). hSCHB discharged by `frozenClusterStrongCompatibility_of_volumeGrowth hI2HB` (FirstPass/Closure/HSCDerived.lean:19); hI2HB is the same Prop as hI2 (`FrozenLQGVolumeGrowthAllScales`, Frozen/S5Cited.lean:39, defined as `LQGVolumeGrowthAllScalesStmt.{0}`), so no hypothesis is added. The other discharges of `closed_1_4_lp` are those listed in the Final14LP.lean docstring (not re-audited here). Its base `closed_1_4_dedup` (Final14Dedup.lean:36) is not a row; row 1.4 still counts `closed_1_4_full` (open point for the lead). |
| 1.6 | `closed_1_6_lp_noSC_noSup` | MatedCRT/FirstPass/Closure/LssDerived.lean:95 | DERIVED (LssDerived.lean:95, applies `closed_1_6_lp_noSC`, MatedCRT/FirstPass/Closure/Clean14And16LPNoSC.lean:73; chain `closed_1_6_lp`, Final14LP.lean:89) | data 2 core 1 External 1 Step 1 HB 11 Frozen 19 DRAFT 1 (36 binders) | Step:hND; DRAFT:h27 (MQ-li-4) | Rule 1: `closed_1_6_lp` (37 binders) and `closed_1_6_lp_noSC` (36) are strict sub-lists of the earlier counted form `closed_1_6_full` (Final14Full.lean:89, 52 binders), same conclusion. Audit B6 accepted (lead, 05:35 UTC). firstPassMain_1_6 (FirstPass/Main.lean) is not counted. |
| 1.6n | `closed_1_6_lp_noSC_noSup` | MatedCRT/FirstPass/Closure/LssDerived.lean:95 | DERIVED (LssDerived.lean:95, applies `closed_1_6_lp_noSC`, MatedCRT/FirstPass/Closure/Clean14And16LPNoSC.lean:73; chain `closed_1_6_lp`, Final14LP.lean:89) | data 2 core 1 External 1 Step 1 HB 11 Frozen 19 DRAFT 1 (36 binders) | Step:hND; DRAFT:h27 (MQ-li-4) | Counted form of row 1.6 (same declaration as row 1.6; switched with it, MQ-li-4). Commit 17ca4173 (z5). Replaces `closed_1_6_full_noSC` (HSCRewire.lean:98). Same discharge as row 1.4n: hSCHB from hI2HB (HSCDerived.lean:19), no hypothesis added. |
| 2.3 | `closed_2_3_lp` | MatedCRT/FirstPass/Closure/Clean2xLP.lean:37 | DERIVED (from `closed_2_3_lit_noSC`, row 2.3n) | External 1 Frozen 10 HB 11 Step 1 (23 binders) | Step:hND | Rule 1: `closed_2_3_lp` is a strict sub-list of `closed_2_3_lit_noSC` and of the earlier counted form `closed_2_3_lit` (Final23.lean:43, 29 binders; hSCHB, hU, hmeasT, hmin, hGB, hpole dropped), same conclusion. Binder h22 is closed_2_2_lit; hND is the operator-staged literature input (req 104a). |
| 2.3n | `closed_2_3_lit_noSC` | MatedCRT/FirstPass/Closure/HSCRewire.lean:166 | DERIVED (from `closed_2_3_lit`, row 2.3) | row 2.3 binders minus hSCHB | none | Rule 1: strict sub-list of `closed_2_3_lit`; the counted form of row 2.3 is `closed_2_3_lp`, a strict sub-list of this form. hSCHB removed, discharged from hI2HB; no binder added. |
| 2.4 | `closed_2_4_lp` | MatedCRT/FirstPass/Closure/Clean2xLP.lean:77 | DERIVED (own-binder wrapper `firstPass_2_4_ownBinders`) | Frozen 7 HB 11 (18 binders) | none | Rule 1: strict sub-list of `firstPass_2_4_ownBinders` (OwnBinderRewire.lean:133, 19 binders; hSC dropped), same conclusion; that wrapper is the earlier counted form (of `firstPass_2_4_canonical_p2`). Own-binder wrapper: h27 by `volumeGrowthStmt_of_berestyckiGwynne hBG`. Route of the h24 input (Phase2Rewire). Not named in tasks/li.md; to be confirmed by the lead. |
| 2.5 | `closed_2_5_lp` | MatedCRT/FirstPass/Closure/Clean2xLP.lean:99 | DERIVED (own-binder wrapper `firstPass_2_5_ownBinders`) | External 1 Frozen 9 HB 11 Step 1 (22 binders) | Step:hND (kept by operator ruling; enters with `closed_2_2_ownBinders`) | Rule 1: strict sub-list of `firstPass_2_5_ownBinders` (OwnBinderRewire.lean:153, 23 binders; hSC dropped), same conclusion; that wrapper is the earlier counted form (of `firstPass_2_5_canonical_p2`). Own-binder wrapper: h27 by hBG; h22 by `closed_2_2_ownBinders` (hscale, hBG, hND). hE1, hE2 kept (classes Frozen/HB as in the ledger). |
| 2.6 | `closed_2_6_lp` | MatedCRT/FirstPass/Closure/Clean2xLP.lean:122 | DERIVED (own-binder wrapper `firstPass_2_6_ownBinders`) | External 1 Frozen 9 HB 11 Step 1 (22 binders) | Step:hND (kept by operator ruling; enters with `closed_2_2_ownBinders`) | Confirmed by the lead (p2-ledger-lp-counted-status), as 2.5. Rule 1: strict sub-list of `firstPass_2_6_ownBinders` (OwnBinderRewire.lean:174, 23 binders; hSC dropped), same conclusion; that wrapper is the earlier counted form (of `firstPass_2_6_corrected_p2`). |
| 2.3lp | `closed_2_3_lp` | MatedCRT/FirstPass/Closure/Clean2xLP.lean:37 | DERIVED (from `closed_2_3_lit_noSC`, row 2.3n) | External 1 Frozen 10 HB 11 Step 1 | Step:hND | Counted form of row 2.3 (rule 1; same declaration). Commit 8a716fde (z8). LP form: hU, hmeasT, hmin (LPBridge `_holds`), hGB, hpole (HBRewire `_of_hb`) discharged. 28 -> 23 binders. |
| 2.4lp | `closed_2_4_lp` | MatedCRT/FirstPass/Closure/Clean2xLP.lean:77 | DERIVED (own-binder wrapper `firstPass_2_4_ownBinders`) | Frozen 7 HB 11 | none | Counted form of row 2.4 (rule 1; same declaration). Commit 8a716fde (z8). hSC discharged by `frozenClusterStrongCompatibility_of_volumeGrowth` (HSCDerived.lean:19). 19 -> 18 binders. |
| 2.5lp | `closed_2_5_lp` | MatedCRT/FirstPass/Closure/Clean2xLP.lean:99 | DERIVED (own-binder wrapper `firstPass_2_5_ownBinders`) | External 1 Frozen 9 HB 11 Step 1 | Step:hND | Counted form of row 2.5 (rule 1; same declaration). Commit 8a716fde (z8). hSC discharged as 2.4; hND kept (operator ruling). 23 -> 22 binders. |
| 2.6lp | `closed_2_6_lp` | MatedCRT/FirstPass/Closure/Clean2xLP.lean:122 | DERIVED (own-binder wrapper `firstPass_2_6_ownBinders`) | External 1 Frozen 9 HB 11 Step 1 | Step:hND | Counted form of row 2.6 (rule 1; same declaration). Commit 8a716fde (z8). As 2.5. 23 -> 22 binders. |
| 2.13 | `closed_2_13_cellRewire` | MatedCRT/FirstPass/Closure/CellRewire.lean:21 | DERIVED (FirstPass/Closure/Section2.lean) | data 1 | none | Audit m1: no hcell (`adjacentCellsMeetAeStep 𝒮`). Replaces the counted row `closed_2_13` (binds hcell, Frozen 1); same statement as the m1 row below. LP form `closed_2_13_lp` (FirstPass/Closure/CleanSec23LP.lean:31) is identical (rule 1: no binder discharged), an alias listed in DUPLICATES.md D10. |
| 2.17 | `firstPass_2_17_ownBinders` | MatedCRT/FirstPass/Closure/OwnBinderRewire.lean:85 | DERIVED (own-binder wrapper of `firstPass_2_17`) | Frozen 1 | none | Own-binder wrapper: h27 by `volumeGrowthStmt_of_berestyckiGwynne hBG` (Proofs/Sec3/ConeBallMass.lean:17; hBG Frozen). No LP form: remaining binder hBG = `FrozenBerestyckiGwynneConeBallMass` (Berestycki-Gwynne arXiv:2003.10320v2 Lemma A.1), class (c) cited (lead li 10:20). |
| 2.19 | `closed_2_19_ownBinders` | MatedCRT/FirstPass/Closure/OwnBinderRewire.lean:39 | DERIVED (own-binder wrapper of `closed_2_19`) | core 1 Frozen 1 data 2 | none | Own-binder wrapper of closed_2_19 (Closure/Section2.lean:40): h27 supplied by the cited volume-growth input (hBG Frozen). No LP form: remaining binder hBG = `FrozenBerestyckiGwynneConeBallMass` (Berestycki-Gwynne arXiv:2003.10320v2 Lemma A.1), class (c) cited (lead li 10:20). |
| 3.1 | `firstPass_3_1_faithful` | MatedCRT/FirstPass/S3c.lean:125 | COUNTED (proof) | DRAFT 2 External 1 Frozen 1 data 1 | DRAFT:h27, DRAFT:h218 | Audit m3. Own-binder wrapper `firstPass_3_1_ownBinders` (MatedCRT/FirstPass/Closure/OwnBinderRewire.lean:92) removes h27 and h218 (h218 by `CertifiedReferenceModel.exitTimeUpperBound`); row kept on `firstPass_3_1_faithful` per lead. Concludes `DiscretePotentialTightnessPointwiseStmt 𝒮` (S3c.lean:100; samplewise form, fidelity fix §1.3), not the Draft `DiscretePotentialTightnessStmt 𝒮` (Draft/Section3.lean:42). Corrected tex lemma:discrete-potential-tightness (l.981-986): "every connected domain D ⊂ B_ρ"; the paper does not say D is open. `IsOpen D` is the printed hypothesis: "domain" = open connected set (lead li 2026-11-11 08:20; Draft/Section3.lean:42; the Draft has IsConnected only). closed_3_1 (weak form, DiscretePotentialTightnessCorrectedStmt) is not counted; closed_3_1_faithful / closed_3_1_countable do not exist. Alternative: firstPass_3_1_countable (S3c/CountableFamilies.lean:97). LP alternative, not counted (rule 1: binders added). `closed_3_1_lp` (FirstPass/Closure/CleanSec23LP.lean:37; data 2, core 1, External 1, Frozen 2: hBG, h32) adds `hBG` (Frozen), `hC` (model core) and `ν` (data), and drops the Draft binders h27 and h218 (lead li 10:20). |
| 3.3 | `closed_3_3_ownBinders` | MatedCRT/FirstPass/Closure/OwnBinderRewire.lean:45 | DERIVED (own-binder wrapper of `closed_3_3`) | core 1 Frozen 1 data 2 | none | Own-binder wrapper of closed_3_3 (Closure/Section3.lean:43): h27 supplied as in the 2.19 row. No LP form: remaining binder hBG = `FrozenBerestyckiGwynneConeBallMass` (Berestycki-Gwynne arXiv:2003.10320v2 Lemma A.1), class (c) cited (lead li 10:20). |
| 3.4 | `closed_3_4_ownBinders` | MatedCRT/FirstPass/Closure/OwnBinderRewire.lean:51 | DERIVED (own-binder wrapper of `closed_3_4`) | core 1 Frozen 1 data 2 | none | Own-binder wrapper of closed_3_4 (Closure/Section3.lean:36): h27 supplied as in the 2.19 row. No LP form: remaining binder hBG = `FrozenBerestyckiGwynneConeBallMass` (Berestycki-Gwynne arXiv:2003.10320v2 Lemma A.1), class (c) cited (lead li 10:20). |
| 3.5 | `closed_3_5_lp` | MatedCRT/FirstPass/Closure/CleanSec23LP.lean:45 | DERIVED (CleanSec23LP.lean; closed_3_5_ownBinders) | core 1 Frozen 1 data 2 | none | hexc discharged by `frozenBrownianOutwardExcursionAtExit_holds` (LPBridge/BrownianOutwardExcursion.lean:113), exact type. Rule 1: counted; strict sub-list of `closed_3_5_ownBinders` (hexc dropped). Remaining Frozen binder hBG (class (c) cited). Replaces `closed_3_5_ownBinders` (OwnBinderRewire.lean:57; core 1 Frozen 2 data 2). |
| 3.6 | `closed_3_6_lp_uniform` | MatedCRT/FirstPass/Closure/CleanSec23LPUniform.lean:30 (commit 5953dbf2) | DERIVED (CleanSec23LPUniform.lean; closed_3_6_full_floored_uniform_bm, Closure/Lemma36FlooredUniform.lean; hexc discharged by frozenBrownianOutwardExcursionAtExit_holds, LPBridge/BrownianOutwardExcursion.lean:113) | data 2 core 1 External 1 Frozen 1 Cited 1 | Cited:hBE (uniform floored form; GMS Thm 3.9 (3.31) + Lemma 3.11, source label "as proved (proof of Thm 3.9)") | hBE PROVED from reference environments (`frozenOneSidedBoundaryContinuityFlooredUniform_of_reference`, FirstPass/Derived/OneSidedBoundaryOfReference.lean:147; `ReferenceInputs.correctedHarmonicConvergence`, Assembly/Reference.lean:216). Earlier: **CONDITIONAL** (lead li 16:58 (SW), after op 16:02 (1)): hBE = FrozenOneSidedBoundaryContinuityFlooredUniform (S3i/LensFloored.lean:68; FROZEN-PROVENANCE row 83, PENDING TRUTH CHECK: uniformity in rho from beta = beta(gamma), operator decision). FROZEN-PROVENANCE row 81); the earlier clause "CONDITIONAL on hBE (MQ-li-7a)" is replaced by the row 83 condition. Floored `closed_3_6_rate_floored` (Lemma36RateFloored.lean:112) remains as a separate form. Frozen 1 is h32 (FrozenDiscreteHolderContinuityCorrected, UNSURE). Own-binder wrapper (partial): h211 and h28 by the CertifiedReferenceModel projections on hC. |
| 3.7 | `closed_3_7_lp` | MatedCRT/FirstPass/Closure/CleanSec23LP.lean:61 | DERIVED (CleanSec23LP.lean; firstPass_3_7_ownBinders) | External 1 core 1 Frozen 2 data 2 | none | hexc discharged by `frozenBrownianOutwardExcursionAtExit_holds`, exact type. Frozen 2: hBG (class (c) cited) and h32 (FrozenDiscreteHolderContinuityCorrected, UNSURE). Rule 1: counted; strict sub-list of `firstPass_3_7_ownBinders` (hexc dropped). Replaces `firstPass_3_7_ownBinders` (OwnBinderRewire.lean:103; Frozen 3). |
| 4.1 | `closed_4_1_lp` | MatedCRT/FirstPass/Closure/CleanSec456LP.lean:30 | DERIVED (CleanSec456LP.lean:30, applies `firstPass_4_1_coneLaw_ownBinders`, MatedCRT/FirstPass/Closure/HLsRewire53.lean:65) | data 2 core 1 Frozen 1 (hBG) | none | Commit a4ac5fc6 (z5). Rule 1: counted; strict sub-list of `firstPass_4_1_coneLaw_ownBinders` (hexc and hcone dropped). Replaces `firstPass_4_1_coneLaw_ownBinders` (data 2 core 1 Frozen 3: hBG, hexc, hcone; cone-law form of `firstPass_4_1_coneLaw_h35c`, H35CorrectedRewire.lean:48, commit e7a5833; lead li 08:20). hexc discharged by `frozenBrownianOutwardExcursionAtExit_holds` (LPBridge/BrownianOutwardExcursion.lean:113); hcone discharged by `hC.frozenConeScaling` (SLERef/Certified.lean:111, CRM conjunct 8, exact type), the option noted in the earlier version of this row, now applied. |
| 4.2 | `closed_4_2_lp` | MatedCRT/FirstPass/Closure/Clean42And5LP.lean:47 | DERIVED (Clean42And5LP.lean:47, applies `closed_4_2_clean`; LP-bridge form) | data 1 (𝒮) External 2 DRAFT 8 paper-own 1 Step 1 HB 10 Frozen 13 (36 binders; hcone FrozenConeScalingLaw, not FrozenConeEnvironmentScaling) | DRAFT:h210, DRAFT:h34, DRAFT:h214, DRAFT:h28, DRAFT:h35c, DRAFT:h218, DRAFT:h23, DRAFT:h33; paper-own:h24c; Step:hND | Rule 1: strict sub-list of `closed_4_2_clean` (Chain42ConeLaw.lean:116, 41 binders; hG, hpc, hsmp, hwmp, hpole dropped), same conclusion. The earlier counted form `closed_4_2_clean` is the COUNTED (proof, cone-law form) row. Lead li 2026-11-11 09:13: row 4.2 DONE. |
| 4.3 | `closed_4_3` | MatedCRT/FirstPass/Closure/Section4.lean:18 | DERIVED (FirstPass/S3S4.lean) | data 1 | none |  |
| 4.4 | `closed_4_4` | MatedCRT/FirstPass/Closure/Section4.lean:22 | DERIVED (FirstPass/S3S4.lean) | data 1 | none |  |
| 4.5 | `closed_4_5` | MatedCRT/FirstPass/Closure/Section4.lean:27 | DERIVED (FirstPass/S3S4.lean) | data 1 | none |  |
| 4.6 | `firstPass_4_6_h35c` | MatedCRT/FirstPass/Closure/H35CorrectedRewire.lean:74 | DERIVED (`firstPass_4_6_corrected`, MatedCRT/FirstPass/S3S4.lean:102, with h28 and the corrected Lemma 3.5 input h35c, commit e7a5833) | DRAFT 5 (h27 h218 h28 h35c h37) External 1 (hm) Frozen 1 (hH) data 2 | DRAFT:h27, DRAFT:h218, DRAFT:h28, DRAFT:h35c, DRAFT:h37 | h28 (CellSizeEstimateStmt) is the bridge input added in e7a5833; the DRAFT binders are open (h37 blocked, reports/z12.md). |
| 4.7 | `closed_4_7_ownBinders` | MatedCRT/FirstPass/Closure/OwnBinderRewire.lean:65 | DERIVED (own-binder wrapper of `closed_4_7`) | core 1 Frozen 1 data 2 | none | Own-binder wrapper of closed_4_7 (Closure/Section4.lean:31): h27 supplied. |
| 4.8 | `closed_4_8_lp` | MatedCRT/FirstPass/Closure/CleanSec456LP.lean:38 | DERIVED (CleanSec456LP.lean:38, applies `closed_4_8_corrected_ownBinders`, MatedCRT/FirstPass/Closure/OwnBinderRewire.lean:71) | core 1 Frozen 1 data 2 (hBG) | none | Commit a4ac5fc6 (z5). Rule 1: counted; strict sub-list of `closed_4_8_corrected_ownBinders` (hexc dropped). Replaces `closed_4_8_corrected_ownBinders` (core 1 Frozen 2 data 2; wrapper of closed_4_8_corrected, S4x8.lean:45, h27 supplied). hexc discharged by `frozenBrownianOutwardExcursionAtExit_holds` (LPBridge/BrownianOutwardExcursion.lean:113), exact type. hBG (class (c) cited) remains. |
| 5.1 | `closed_5_1_lp_noSup` | MatedCRT/FirstPass/Closure/LssDerived.lean:353 | DERIVED (LssDerived.lean:353, applies `closed_5_1_lp`, MatedCRT/FirstPass/Closure/Clean42And5LP.lean:79) | data 2 core 1 External 1 Step 1 HB 14 Frozen 11 DRAFT 1 (31 binders) | Step:hND (kept by operator ruling); DRAFT:h27 (MQ-li-4) | Rule 1 (base form, before the MQ-li-4 switch): counted; strict sub-list of `closed_5_1_clean` (Clean51And54.lean:40, 40 binders; hμae, hSB, hU, hexc, hG, hLoc, hpair, hmeasT, hmin dropped), same conclusion. DRAFT 1 (h27 from the MQ-li-4 switch; was 0). Earlier counted form `closed_5_1_clean`: own-binder wrapper of `closed_5_1_ownBinders` (H24cBridge.lean:89): h22 by `closed_2_2_ownBinders` (hBG Frozen, hscale External, hND Step), hG15 by `greenFunctionCrudeBound_of_canonical` from Frozen hcanon (BG20 Lemma 5.6). Lead li 2026-11-11 08:20. Owner z9 (reports/z9.md, commit a1339bd). |
| 5.2 | `closed_5_2_ownBinders` | MatedCRT/FirstPass/Closure/OwnBinderRewire.lean:79 | DERIVED (own-binder wrapper of `closed_5_2`) | core 1 Frozen 1 data 2 | none | Own-binder wrapper of closed_5_2 (Closure/Section5.lean:17): h27 supplied. |
| 5.3 | `closed_5_3_clean` | MatedCRT/FirstPass/Closure/HLsRewire53.lean:109 | COUNTED (proof) | core 1 data 2 External 1 (hscale) Step 1 (hND) Frozen 11 (hBG hE1 hE2 hF3 hfirst hstd hCentre hconf hK hE hFL) HB 11 (hOpen hSup hCons hMono hCompat hBdry hExist hThm11 hProp56 hloc hI2) | Step:hND (kept by operator ruling) | Discharged: hcan and hcl (Closure/Steps42.lean:40, :106); hSC by `frozenClusterStrongCompatibility_of_volumeGrowth hI2` (Closure/HSCDerived.lean:19; class 'derived from hI2, HB exhaustion route; differs from the printed proof of Lemma 5.8'); hcl class 'derived in Lean (S5r/ClosureInside.lean:24)'; hM := hC.mepsScaling; hcone := hC.frozenConeScaling; hF, hmin, hF1, hG, hexc by committed proofs (LPBridge/InRepoProofs.lean:35, LPBridge/MinimumPrinciples.lean:30, LPBridge/UniversalMeasurability.lean:18, HBRewire.lean:40, LPBridge/BrownianOutwardExcursion.lean:113). Predecessor: `closed_5_3_ownBinders` (HLsRewire53.lean:78, ecfbc55). Build of the bb7e1297 form: BUILD OK. hI2 not taken from `lqgVolumeGrowthAllScalesStmt_litI2` (S2VG/Literature.lean:61), which needs five literature inputs. Lead li 2026-11-11 08:58. |
| 5.4 | `closed_5_4_clean` | MatedCRT/FirstPass/Closure/Clean51And54.lean:73 | DERIVED (FirstPass/S5S6S7.lean:42) | core 1 data 2 Frozen 1 | none | DRAFT 0. h215 from hcanon as in 5.1; h216 and h29 are projections of core hC (no counted row for Lemmas 2.9, 2.16). Owner z9 (commit a1339bd). |
| 6.1 | `closed_6_1_lp_noSup` | MatedCRT/FirstPass/Closure/LssDerived.lean:257 | DERIVED (LssDerived.lean:257, applies `closed_6_1_lp`, Clean61And71LP.lean:43, which applies `closed_6_1_clean`) | data 2 core 1 External 1 Step 1 HB 12 Frozen 15 DRAFT 1 (33 binders) | Step:hND (kept by operator ruling); DRAFT:h27 (MQ-li-4) | Rule 1 (base form, before the MQ-li-4 switch): counted; strict sub-list of `closed_6_1_clean` (Clean61And81.lean:31, 44 binders; hμae, hSB, hU, hexc, hpole, hLoc, hpair, hmeasT, hmin, hR, hGB dropped), same conclusion. Earlier counted form `closed_6_1_clean`: Commit 2fb105c. Replaces `firstPass_6_1_corrected` (its DRAFT 3 removed: h610 by `closed_6_10_ownBinders`, h51 by `closed_5_1_clean`, h27 by `volumeGrowthStmt_of_berestyckiGwynne hBG`). 44 binders incl. 𝒮 ν, recounted from the signature. |
| 6.1lp | `closed_6_1_lp_noSup` | MatedCRT/FirstPass/Closure/LssDerived.lean:257 | DERIVED (LssDerived.lean:257, applies `closed_6_1_lp`, Clean61And71LP.lean:43, which applies `closed_6_1_clean`) | data 2 core 1 External 1 Step 1 HB 12 Frozen 15 DRAFT 1 | Step:hND; DRAFT:h27 (MQ-li-4) | Counted form of row 6.1 (same declaration as row 6.1; switched with it, MQ-li-4). Commit 7b19a40a (z5). 11 of 42 non-data binders discharged by committed concluders (hμae hSB hU hexc hpole hLoc hpair hmeasT hmin hR hGB). 33 binders. |
| 6.4 | `closed_6_4_lp` | MatedCRT/FirstPass/Closure/CleanSec456LP.lean:45 | DERIVED (CleanSec456LP.lean:45, applies `firstPass_6_4_uniform`, MatedCRT/FirstPass/S6p.lean:213) | Frozen 3 (h0, h2, hV) | none | Commit a4ac5fc6 (z5). Operator note 05:50 UTC named `firstPass_6_4_uniform` (S6p.lean); rule 1: counted, a strict sub-list of `firstPass_6_4_uniform` (hR dropped; same conclusion). hR (`FPConeMeanZeroRestriction`, Frozen 4 in the base) is discharged by `fpConeMeanZeroRestriction_holds` (LPBridge/ConeMeanZeroRestrictionFinal.lean:144), exact type. |
| 6.5 | `firstPass_6_5_uniform` | MatedCRT/FirstPass/S6q.lean:26 | DERIVED (FirstPass/S6p.lean) | Frozen 3 | none | Confirmed by the lead (p2-ledger-lp-counted-status): the operator's uniform form (tasks/li.md:373). |
| 6.7 | `firstPass_6_7` | MatedCRT/FirstPass/LIClosed68Y.lean:30 | DERIVED (FirstPass/S4S6c/ShellChainCGRCYSqHalf68.lean) | Frozen 1 Proof? 4 Proposed 1 core 1 data 2 | Proof?:hLit, Proof?:hBM, Proof?:hCC, Proof?:hμ | Operator note 22:13 UTC: counted (FAITHFUL) in FirstPass/LIClosed68Y.lean. |
| 6.8 | `firstPass_6_8` | MatedCRT/FirstPass/LIClosed68Y.lean:40 | DERIVED (FirstPass/S4S6c/ShellChainCGRCYSqHalf68.lean) | Frozen 1 Proof? 4 Proposed 1 core 1 data 2 | Proof?:hLit, Proof?:hBM, Proof?:hCC, Proof?:hμ | Operator note 22:13 UTC: counted (FAITHFUL) in FirstPass/LIClosed68Y.lean. |
| 6.9 | `firstPass_6_9` | MatedCRT/FirstPass/LIClosed68Y.lean:51 | DERIVED (FirstPass/S4S6c/ShellChainCGRCYSqHalf68.lean) | Frozen 1 Proof? 4 Proposed 1 core 1 data 2 | Proof?:hLit, Proof?:hBM, Proof?:hCC, Proof?:hμ | Operator note 22:13 UTC: counted (FAITHFUL) in FirstPass/LIClosed68Y.lean. |
| 6.10 | `closed_6_10_lp` | MatedCRT/FirstPass/Closure/CleanSec456LP.lean:52 | DERIVED (CleanSec456LP.lean:52, applies `closed_6_10_ownBinders`, MatedCRT/FirstPass/Closure/OwnBinderRewire.lean:123) | core 1 Frozen 4 data 2 (hBG, h0, h2, hV) | none | Commit a4ac5fc6 (z5). Rule 1: counted; strict sub-list of `closed_6_10_ownBinders` (hR dropped). Replaces `closed_6_10_ownBinders` (core 1 Frozen 5 data 2). h27 by hBG as before; hR discharged by `fpConeMeanZeroRestriction_holds` (LPBridge/ConeMeanZeroRestrictionFinal.lean:144), exact type. |
| 7.1 | `closed_7_1_lp` | MatedCRT/FirstPass/Closure/Clean61And71LP.lean:84 | DERIVED (Clean61And71LP.lean:84, applies `closed_7_1_clean`) | data 2 core 1 External 1 Step 1 HB 11 Frozen 13 (29 binders) | Step:hND (kept by operator ruling) | Rule 1: counted; strict sub-list of `closed_7_1_clean` (Clean71.lean:42, 36 binders; hexc, hR, hU, hmeasT, hmin, hGB, hpole dropped), same conclusion. Earlier counted form `closed_7_1_clean`: Commit 84ed358. Replaces `firstPass_7_1`: all 8 DRAFT binders (hcone h216 h27 h28 h29 h218 hconv hgreen) removed. 36 binders incl. 𝒮 ν. |
| 7.1lp | `closed_7_1_lp` | MatedCRT/FirstPass/Closure/Clean61And71LP.lean:84 | DERIVED (Clean61And71LP.lean:84, applies `closed_7_1_clean`) | data 2 core 1 External 1 Step 1 HB 11 Frozen 13 | Step:hND | Counted form of row 7.1 (rule 1; same declaration). Commit 7b19a40a (z5). 7 of 34 non-data binders discharged (hexc hU hmeasT hmin hGB hpole hR). 29 binders. |
| 7.2 | `closed_7_2` | MatedCRT/FirstPass/Closure/Section7.lean:18 | DERIVED (FirstPass/S5S6S7.lean) | core 1 data 2 | none |  |
| 7.3 | `closed_7_3` | MatedCRT/FirstPass/Closure/Section7.lean:23 | DERIVED (FirstPass/S5S6S7.lean) | data 1 | none |  |
| 8.1 | `closed_8_1_lp_noSup` | MatedCRT/FirstPass/Closure/LssDerived.lean:295 | DERIVED (LssDerived.lean:295, applies `closed_8_1_lp`, Clean81LP.lean:43) | data 2 core 1 External 2 DRAFT 9 paper-own 1 Step 1 HB 12 Frozen 18 (46 binders) | DRAFT:h210, DRAFT:h34, DRAFT:h214, DRAFT:h28, DRAFT:h35c, DRAFT:h218, DRAFT:h23, DRAFT:h33; paper-own:h24c; Step:hND; DRAFT:h27 (MQ-li-4) | Rule 1 (base form, before the MQ-li-4 switch): counted; strict sub-list of `closed_8_1_full` (Clean81Full.lean:19, 59 binders; hG, hpc, hsmp, hmin, hpole, hμae, hSB, hU, hexc, hLoc, hpair, hmeasT, hR dropped), same conclusion. Earlier counted form `closed_8_1_full`: commit a9bd0055. Replaces `firstPass_8_1`: its four DRAFT binders h42, h51, h61, h71 are supplied. Commit message "no DRAFT binder" is not literal: 8 MatedCRT/Draft statements and h24c (FirstPass/S2b.lean:43) remain. 59 binders (recount; archive z12 gave 9 cited, Frozen 29, External 4, data 1). |
| 8.1lp | `closed_8_1_lp_noSup` | MatedCRT/FirstPass/Closure/LssDerived.lean:295 | DERIVED (LssDerived.lean:295, applies `closed_8_1_lp`, Clean81LP.lean:43) | data 2 core 1 External 2 DRAFT 9 paper-own 1 Step 1 HB 12 Frozen 18 | DRAFT (8) and paper-own h24c as in `closed_8_1_full`; Step:hND; DRAFT:h27 (MQ-li-4) | Counted form of row 8.1 (rule 1; same declaration). Commit a04b0cb4 (z12). 13 of the 59 binders of `closed_8_1_full` discharged by committed concluders; 46 binders. |
| 4.2lp | `closed_4_2_lp` | MatedCRT/FirstPass/Closure/Clean42And5LP.lean:47 | DERIVED (Clean42And5LP.lean:47) | data 1 (𝒮) External 2 DRAFT 8 paper-own 1 Step 1 HB 10 Frozen 13 | DRAFT:h210, DRAFT:h34, DRAFT:h214, DRAFT:h28, DRAFT:h35c, DRAFT:h218, DRAFT:h23, DRAFT:h33; paper-own:h24c; Step:hND | Commit e2d3bf22 (z9), LP-bridge form of the 4.2 counted form. 36 binders, no ν. |
| 5.1lp | `closed_5_1_lp_noSup` | MatedCRT/FirstPass/Closure/LssDerived.lean:353 | DERIVED (LssDerived.lean:353, applies `closed_5_1_lp`, MatedCRT/FirstPass/Closure/Clean42And5LP.lean:79) | data 2 core 1 External 1 Step 1 HB 14 Frozen 11 DRAFT 1 | Step:hND; DRAFT:h27 (MQ-li-4) | Counted form of row 5.1 (same declaration as row 5.1; switched with it, MQ-li-4). Commit e2d3bf22 (z9). 31 binders. |
| 5.3lp | `closed_5_3_lp` | MatedCRT/FirstPass/Closure/Clean42And5LP.lean:108 | DERIVED (Clean42And5LP.lean:108) | data 2 core 1 External 1 Step 1 HB 11 Frozen 11 | Step:hND | Alias of row 5.3 (rule 1: identical binder list and conclusion; DUPLICATES.md D11). Commit e2d3bf22 (z9). 27 binders. |
| 5.4lp | `closed_5_4_lp` | MatedCRT/FirstPass/Closure/Clean42And5LP.lean:130 | DERIVED (Clean42And5LP.lean:130) | data 2 core 1 Frozen 1 | none | Alias of row 5.4 (rule 1: identical binder list and conclusion; DUPLICATES.md D11). Commit e2d3bf22 (z9). 4 binders. |
| A.1 | `discreteDivergenceTheorem` | MatedCRT/Proofs/SecA/DiscreteDivergence.lean:54 | COUNTED (proof) |  | none |  |
| A.2 | `discreteBasicPropertiesGeneral` | MatedCRT/Proofs/SecA/Statements.lean:62 | DERIVED (Steps/SecA/DiscreteObstacle.lean) |  | none | Name not verified; located by the generator. |
| A.3 | `discreteLaplacianBoundGeneral` | MatedCRT/Proofs/SecA/Statements.lean:66 | DERIVED (Steps/SecA/DiscreteObstacle.lean) |  | none | Name not verified; located by the generator. |
| A.4 | `discreteConservationOfMassGeneral` | MatedCRT/Proofs/SecA/Statements.lean:71 | DERIVED (Steps/SecA/DiscreteObstacle.lean) |  | none |  |
| B6 | `firstPassMain_1_4_full_noSup` | MatedCRT/FirstPass/Closure/LssDerived.lean:136 | DERIVED (LssDerived.lean:136, applies `firstPassMain_1_4_full`, FirstPass/Main.lean:112; chain FirstPass/Closure/Final14Full.lean) | External 4 Frozen 29 DRAFT 1 HB 13 Proposed 1 Step 1 core 1 data 2 | Step:hND; DRAFT:h27 (MQ-li-4) |  |
| B6 | `firstPassMain_1_6_full_noSup` | MatedCRT/FirstPass/Closure/LssDerived.lean:193 | DERIVED (LssDerived.lean:193, applies `firstPassMain_1_6_full`, FirstPass/Main.lean:172; chain FirstPass/Closure/Final14Full.lean) | External 4 Frozen 29 DRAFT 1 HB 13 Proposed 1 Step 1 core 1 data 2 | Step:hND; DRAFT:h27 (MQ-li-4) |  |
| m1 | `closed_2_13_cellRewire` | MatedCRT/FirstPass/Closure/CellRewire.lean:21 | DERIVED (FirstPass/Closure/Section2.lean) | data 1 | none |  |
| m1 | `closed_5_1_cellRewire_noSup` | MatedCRT/FirstPass/Closure/LssDerived.lean:396 | DERIVED (LssDerived.lean:396, applies `closed_5_1_cellRewire`, FirstPass/Closure/CellRewire.lean:30; chain FirstPass/Closure/Prop51.lean) | DRAFT 3 External 1 Frozen 18 HB 14 Proof? 1 core 1 data 2 | DRAFT:h27, DRAFT:h22, Proof?:h24c, DRAFT:hG15 (hsup dropped, MQ-li-4) |  |

## Appendix B rows (audit M13; outside the inventory)

The Appendix B occupation identity (`frozenLBMGreenOccupationRescaled_*`, `MatedCRT/Proofs/Sec3/KilledOccupation/`) has no row in INVENTORY.tsv. These rows track it for audit M13 (B5). Binder counts come from the signatures (added 2026-11-11, p2-ledger-rows-and-inventory-refresh). Inline `∀` Props are not classed, since no file defines them. `hS0` is cited (MQ-li-8e). `hlaw` is the named input `ConeUnitDiskGFFLaw` (MQ-li-12).

| Form | file:line | Commit | Binders | Named inputs and flags | Note |
|---|---|---|---|---|---|
| `frozenLBMGreenOccupationRescaled_closed` | MatedCRT/Proofs/Sec3/KilledOccupation/OccupationClosure.lean:35 | 7a508a1 | 20 = 𝒮, ν, dA + 17 hypotheses: hm0 hWeight hMeas hS6 hBG hGreen hS0 hτ hτmeas hGint hσint hw hVar hνmeas hconvB1 hLjoint hLpath | hS0 (cited, MQ-li-8e) | hExit by `planar_exit_ae_lt_top`; hBase by `baseOccupationIdentity_of_GMC` (its GMC binders named) |
| `frozenLBMGreenOccupationRescaled_closed2` | MatedCRT/Proofs/Sec3/KilledOccupation/OccupationClosure2.lean:32 | 582e360, 6675b36 | 15 = 𝒮, ν, dA + 12 hypotheses: hm0 hWeight hMeas hS6 hBG hS0 hw hVar hνmeas hconvB1 hLjoint hLpath | hS0 (cited, MQ-li-8e) | hGreen by `greenDiskFormula`; hτ hτmeas hGint hσint by `baseOccupationIdentity_of_GMC'` (BaseClockBinders.lean:228); hExit by `planar_exit_ae_lt_top`. The z12 report's "15, plus 𝒮" counts 𝒮 twice; 15 is the total. |
| `frozenLBMGreenOccupationRescaled_closed3` | MatedCRT/Proofs/Sec3/KilledOccupation/OccupationClosure3.lean:68 | 23f4c7e6 | 15 = 𝒮, ν, dA + the 12 hypotheses of closed2 | hS0 (cited, MQ-li-8e) | not in the lead's list; committed after closed2 |
| `frozenLBMGreenOccupationRescaled_closed4` | MatedCRT/Proofs/Sec3/KilledOccupation/OccupationClosure4.lean:76 | d90cbe4e | 17 = 𝒮, ν, dA + 14 hypotheses: hm0 hWeight hMeas hlaw hE hKern hBG hS0 hw hVar hνmeas hconvB1 hLjoint hLpath | hlaw : `ConeUnitDiskGFFLaw` (MQ-li-12); hS0 (cited, MQ-li-8e) | not in the lead's list; committed. hS6 is replaced by `hS6_cone`, with the origin tail moment from `coneOriginTailMoment_of_law` applied to hlaw |
| `frozenLBMGreenOccupationRescaled_closed5` | MatedCRT/Proofs/Sec3/KilledOccupation/OccupationClosure5.lean:19 | d51a926b | 16 = 𝒮, ν, dA + 13 hypotheses: hWeight hMeas hlaw hE hKern hBG hS0 hw hVar hνmeas hconvB1 hLjoint hLpath | hlaw : `ConeUnitDiskGFFLaw` (MQ-li-12); hS0 (cited, MQ-li-8e) | hm0 discharged by MatedCRTEnv.IsValid.m₀_pos (eq:mo; HarmonicPathExit.lean:114; alias MatedCRTEnv.m₀_pos in M0Positive.lean, 793bf5b4) |
| `frozenLBMGreenOccupationRescaled_of_coneGFFLaw` | MatedCRT/Proofs/Sec3/KilledOccupation/OccupationClosureCone.lean:48 | ac2932c7 | 3 = 𝒮 + 2 hypotheses: hlaw hGFF | hlaw : `ConeUnitDiskGFFLaw` (MQ-li-12); hGFF (inline `∀` Prop, not classed; TRUE as typed, MQ-fp-1, confirmed by the independent check) | No binder for the weight identity, the mass bound, hS0 or the GMC clock inputs of closed5. The clock route of MQ-li-17: limit clock along a subsequence with summable gaps (LimClockIdentification.lean, LimClockKernel.lean), chaos limit weighted by the Green function (GmcGreenMeasure.lean), occupation measure of the limit clock (ClockOccupationMeasure.lean), transfer along eq:gff (ConeOccupationTransfer.lean), rescaling (RescaledClockOccupation.lean). hGFF is the occupation identity of the clock of `h^ℂ - γ log|·|`, `h^ℂ` a whole-plane GFF, with an independent planar Brownian motion, for every whole-plane GFF model. |
| `frozenLBMGreenOccupationRescaled_of_fieldLaw` | MatedCRT/FirstPass/Closure/AppendixBRewire.lean:124 | 56d06e72 | 3 = 𝒮 + 2 hypotheses: hFL hGFF | hFL : `FPConeWholePlaneFieldLaw` (Frozen; already a binder of the counted forms of 1.4, 1.6 and 5.1); hGFF as in the row above | hlaw by `coneUnitDiskGFFLaw_of_fieldLaw hFL` (AppendixBRewire.lean:55). This is the form used by `CertifiedReferenceModelCoreNoOccupation.toCore_of_fieldLaw` and `.toModel_of_fieldLaw` (AppendixBRewire.lean:131, :140). |

Binder classification of `frozenLBMGreenOccupationRescaled_closed4` by z11 (reports/z11.md, BINDER LIST; lead li 10:20, item (d)). data 3: 𝒮 (`SpaceFillingSLEModel`), ν and dA (families). Proof? 6: hlaw `ConeUnitDiskGFFLaw` (ConeGFFTransfer.lean:40; TRUE as typed, HIGH, MQ-li-12 (a); the law identity is no longer PENDING TRUTH CHECK), hS0 `KilledBrownianOccupationOnBall` (Potential.lean:275; cited, MQ-li-8e), hBG `BGMassUpperBoundDyadic` (WeightIdentity.lean; eq:occ-BGmass), hWeight `OccWeightIdentity` (MQ-li-10b), hw `circleWeight`, hLpath `clockGapMean` (conditional GMC clock input, as in closure3). Step 8: hE (chi_a-parts convergence, kept named, G1), hKern, hMeas, hVar, hνmeas, hLjoint, hconvB1 (measurability and data class, MQ-li-8g), hm0 (0 < S.m0, eq:mo). Discharged inside, not binders: hGreen (greenDiskFormula), hExit (planar_exit_ae_lt_top), hτ hτmeas hGint hσint (BaseClockBinders textbook binders), hS6 (hS6_cone, ConeClockTransfer.lean:454), hT0cone (coneOriginTailMoment_of_law, ConeOriginTails.lean:284), and the hS0 bridge (brownianOccupationOnBall_of_killed, OccupationClosure4.lean:41). Lead rulings needed on the flagged Step inputs hE, hKern, hMeas, hm0. closed5 (d51a926b) = closed4 with hm0 discharged; the other 13 binders keep the classification above.

## Derived-input forms (proved inputs supplied; 2026-11-11)

Inputs of the counted theorems that are now theorems are supplied in `MatedCRT/FirstPass/Derived/Counted.lean`: for each
counted declaration `T` that binds such an input, `T_derivedInputs` has the same conclusion and the remaining binders
(copied from the signature of `T`). The counted declarations of the Table are unchanged; the binder counts below replace
theirs for the purpose of "what is still an input". Axioms: `MatedCRT/Audit/DerivedCountedAxioms.lean` (each line prints
`propext`, `Classical.choice`, `Quot.sound`).

Proved inputs:

| input | Prop | theorem | proof |
|---|---|---|---|
| disc Green function, centre formula | `FrozenGreenBallCentre` (FirstPass/Frozen/S2g.lean:45) | `frozenGreenBallCentre_holds` (FirstPass/Derived/DiscGreenCentre.lean) | `HarmonicBalls.greenFunction_ball` at the centre |
| disc Green function, nonnegative and continuous off the centre | `FrozenDiskGreenNonnegCont` (FirstPass/Frozen/S1c.lean:38) | `frozenDiskGreenNonnegCont_holds` (same file) | centre formula; `HarmonicBalls.continuousOn_greenFunction_ball` |

Inputs supplied from other inputs of the same counted theorem (2026-11-11). Seven statements of the Harmonic-Balls paper
(arXiv:2208.11795) that the counted theorems bind are, in the Harmonic-Balls package, theorems whose only hypotheses are
other Harmonic-Balls statements which the same counted theorems bind as well. They are supplied by those theorems, so
the binders disappear and none is added. In every counted theorem concerned, the volume-growth input is the binder of
type `LQGVolumeGrowthAllScalesStmt.{0}` (or its copy `FrozenLQGVolumeGrowthAllScales`), and the existence and uniqueness
inputs are the binders of types `ExistenceHarmonicBallsStmt.{0}` and `UniquenessHarmonicBallsStmt.{0}`.

| input (HB result) | Prop | Harmonic-Balls theorem | from |
|---|---|---|---|
| least supersolution (3.1) | `LeastSupersolutionMemStmt.{0}` | `HarmonicBalls.leastSupersolutionMem_proved` (Proofs/Sec3/Basic.lean:204) | volume growth (I2) |
| open cluster, Laplacian (3.2) | `ClusterOpenLaplacianStmt.{0}` | `HarmonicBalls.clusterOpenLaplacian_proved` (Proofs/Sec3/OpenLaplacian.lean:25) | volume growth |
| monotonicity (3.3) | `ClusterMonotoneStmt.{0}` | `HarmonicBalls.clusterMonotone_proved` (Proofs/Sec3/Basic.lean:209) | volume growth |
| conservation of mass (3.4) | `ClusterConservationOfMassStmt.{0}` | `HarmonicBalls.clusterConservationOfMass_proved` (Proofs/Sec3/ConservationOfMassLemma.lean:30) | volume growth |
| compatibility (3.5) | `ClusterCompatibilityStmt.{0}` | `HarmonicBalls.clusterCompatibility_proved` (Proofs/Sec3/ClusterCompatibility.lean:360) | volume growth |
| very good annuli, Harnack-type estimate (6.11) | `VeryGoodAnnulusHarnackTypeStmt.{0}`, `FrozenVeryGoodAnnulusHarnackType` | `HarmonicBalls.Section6.veryGoodAnnulusHarnackTypeStmt_of_volumeGrowth_only` (Proofs/Sec6/VolumeGrowthConsequences.lean:19) | volume growth |
| existence and uniqueness (1.1) | `ExistenceUniquenessHarmonicBallsStmt.{0}` | `HarmonicBalls.existenceUniquenessHarmonicBallsStmt_of_sec5` (Assembly/ExistenceUniqueness.lean:39) | existence (5.5) and uniqueness (5.6) |

Third pass (2026-11-11): the search is mechanical. For each counted theorem a Lean script lists the hypotheses which
follow from the other hypotheses of the same theorem by theorems of this repository and of the Harmonic-Balls package
(forward chaining on the statements; the generated file `MatedCRT/FirstPass/Derived/Counted.lean` is the check, each
`have` line there is one theorem applied to remaining binders and to earlier lines). Besides the rows above, this
supplies, wherever the needed hypotheses are bound:

* Lemma 2.7 `VolumeGrowthStmt` from the Berestycki-Gwynne cone ball-mass input (`volumeGrowthStmt_of_berestyckiGwynne`);
* the whole-plane model step `WholePlaneLQGModelStep` from the measure-existence input with insertion
  (`FirstPass.S2m.firstPass_wholePlaneLQGModel_of_existence`);
* HB strong compatibility `ClusterStrongCompatibilityStmt` from volume growth
  (`frozenClusterStrongCompatibility_of_volumeGrowth`);
* own results bound as hypotheses, from the hypotheses of their counted proofs: 2.3 `ConeHarmonicBallsStmt`, 2.4
  (corrected) `ConeHarmonicBallsUpToFixedTimeCorrectedStmt`, 3.3 `UniformConvergenceGreenKernelStmt`, 3.4
  `IntegralConvergenceGreenFunctionStmt`, 3.5 (corrected) `DiscreteDirichletProblemCorrectedStmt`;
* consequences of the certified reference model, from the model hypothesis itself: `CellSizeEstimateStmt`,
  `DegreeMeasureConvergenceStmt`, `GreenKernelUpperBoundStmt`, `ExitTimeUpperBoundStmt`, `MepsScalingInput`,
  `FrozenConeScalingLaw`, `DiscreteHolderContinuityCorrectedStep`.

Input binders of the counted 1.4 and 1.6 forms after this: 22 (24 minus the data `𝒮`, `ν`): 5.5 (existence), 2.4
(volume growth) and 1.3 (local set) are the Harmonic-Balls statements still bound.

Fourth pass (2026-11-12): the library proves the existence of the γ-LQG measure of every whole-plane GFF (with an
`α₀`-log singularity, `α₀ < Q`) and its coordinate change under `x ↦ (x - z)/r`. Three inputs are now theorems,
`MatedCRT/FirstPass/Derived/LQGMeasureInputs.lean` (9edd6aa8; axioms propext, Classical.choice, Quot.sound):
`FrozenLQGMeasureExistenceInsertion` (`frozenLQGMeasureExistenceInsertion_holds`), `WholePlaneLQGExistenceStep`
(`wholePlaneLQGExistenceStep_holds`; alias `FPWholePlaneLQGExistence`) and `WholePlaneLQGCoordinateChangeStep`
(`wholePlaneLQGCoordinateChangeStep_holds`; alias `FPWholePlaneLQGCoordinateChange`). The same pass also supplies the
inputs proved meanwhile in `Derived/ConeRadialDivergence.lean` (`FrozenConeRadialDivergenceCorrected`),
`Derived/ConeCircleLawUnique.lean` (`ConeCircleLawUniqueStep`) and `Derived/ConeWholePlaneFieldLaw.lean`
(`FPConeWholePlaneFieldLaw`). Input binders of the 1.4 and 1.6 forms after this: 16 (18 minus the data `𝒮`, `ν`).

Fifth pass (2026-11-12): `FrozenInsertionCoordinateRule` (#33, binder `hK`; the γ-LQG coordinate change rule for
one fixed affine map, Duplantier-Sheffield 2011, Proposition 2.1) is a theorem,
`MatedCRT/FirstPass/Derived/InsertionCoordinateRule.lean` (`frozenInsertionCoordinateRule_holds`; axioms propext,
Classical.choice, Quot.sound), from the library theorem
`LatticeProb.LQG.GaussianMultiplicativeChaos.LQGSingularScaledLimit.ae_isLQGLimit_affine_fieldCircleAverage` through the bridges
`isWholePlaneGFF_iff`, `isLQGMeasureOfField_iff` and `isLQGLimit_iff`. Input binders of the 1.4 and 1.6 forms after
this: 15 (17 minus the data `𝒮`, `ν`).

Derived forms (binders of `T` -> binders of `T_derivedInputs`; 20 forms; binder names as in `T`):

| counted `T` | binders | supplied |
|---|---|---|
| `closed_1_4_lp_noSC_noSup` | 36 -> 17 | h0, h2, hdiv, hF3, h27, hFL, hGBC, hK, hE, hE1, h32, h611, hSup, hCons, hMono, hCompat, hThm11, hBdryHB, hProp56HB |
| `closed_1_6_lp_noSC_noSup` | 36 -> 17 | h0, h2, hdiv, hF3, h27, hFL, hGBC, hK, hE, hE1, h32, h611, hSup, hCons, hMono, hCompat, hThm11, hBdryHB, hProp56HB |
| `closed_2_3_lp` | 23 -> 11 | hGBC, h32, hSup, hCons, hMono, hCompat, hThm11, hProp56HB, hK, hE, hFL, hE1 |
| `closed_2_4_lp` | 18 -> 7 | hCentre, hOpen, hSup, hCons, hMono, hCompat, hThm11, hProp56, hK, hE, hFL |
| `closed_2_5_lp` | 22 -> 10 | hCentre, hOpen, hSup, hCons, hMono, hCompat, hThm11, hProp56, hK, hE, hFL, hE1 |
| `closed_2_6_lp` | 22 -> 10 | hCentre, hOpen, hSup, hCons, hMono, hCompat, hThm11, hProp56, hK, hE, hFL, hE1 |
| `closed_3_6_lp_uniform` | 6 -> 4 | _hm, _h32 |
| `closed_3_7_lp` | 6 -> 4 | hm, h32 |
| `closed_4_2_lp` | 36 -> 21 | h23, h24c, h33, hCentre, hOpen, hSup, hCons, hMono, hCompat, hThm11, hProp56, hK, hE, hFL, hE1 |
| `closed_5_1_lp_noSup` | 31 -> 14 | h27, hmodel, hFL, hGBC, hK, hE, hE1, h32, h611, hSup, hCons, hMono, hCompat, hBdry, hThm11, hProp56, hSC |
| `closed_5_3_clean` | 27 -> 14 | hCentre, hOpen, hSup, hCons, hMono, hCompat, hThm11, hProp56, hK, hE, hFL, hE1, hF3 |
| `closed_6_1_lp_noSup` | 33 -> 15 | h27, hmodel, hFL, hCentre, hK, hE, hE1, hOpen, h611, hSup, hCons, hMono, hCompat, hBdry, hThm11, hProp56, h0, h2 |
| `closed_6_4_lp` | 3 -> 1 | h0, h2 |
| `closed_6_10_lp` | 7 -> 5 | h0, h2 |
| `closed_7_1_lp` | 29 -> 15 | h0, h2, hGBC, h32, hSup, hCons, hMono, hCompat, hThm11, hProp56HB, hK, hE, hFL, hE1 |
| `closed_8_1_lp_noSup` | 46 -> 16 | hm, h210, h34, h214, h28, h35c, h218, hH, hcone, h23, h24c, h33, hCentre, hOpen, hSup, hCons, hMono, hCompat, hBdry, hThm11, hProp56, hK, hE, hFL, hE1, h27, hmodel, h611, h0, h2 |
| `firstPass_6_5_uniform` | 3 -> 1 | h0, h2 |
| `firstPass_6_7` | 9 -> 8 | hB1 |
| `firstPass_6_8` | 9 -> 8 | hB1 |
| `firstPass_6_9` | 9 -> 8 | hB1 |

Sixth pass (2026-11-12): seven more inputs are theorems without hypotheses,
`MatedCRT/FirstPass/Derived/HBBallMassHolds.lean` (axioms propext, Classical.choice, Quot.sound), all from the
whole-plane LQG ball-mass bounds of Ding-Gwynne (library theorem `LatticeProb.LQG.wholePlaneLQGBallMassBoundsLP_holds`,
Harmonic-Balls `wholePlaneLQGBallMassBounds_holds`): `hBG` (#45 `FrozenBerestyckiGwynneConeBallMass`,
`frozenBerestyckiGwynneConeBallMass_holds`), `hconf` (#29 `FrozenHBInitialConfinement`, `frozenHBInitialConfinement_holds`),
`hI2`/`hI2HB` (`frozenLQGVolumeGrowthAllScales_holds`), `h82` (`frozenTypicalPointManyGoodScales_holds`), `hBdry`/`hBdryHB`
(`frozenClusterBoundaryMeasureZero_holds`), `hExist`/`hExistHB` (HB Theorem 1.1 existence, `existenceHarmonicBallsStmt_holds`)
and `hloc`/`hlocHB` (`harmonicBallLocalSetStmt_holds`). Regenerated `Derived/Counted.lean`, `Derived/CountedMinimal.lean`
and `Audit/DerivedCountedAxioms.lean`. The 1.4 and 1.6 forms now bind four inputs: `hcore : CertifiedReferenceModelCore ν 𝒮`,
`hscale : QuantumConeScalingInput`, `hEnvS : ConeEnvironmentScalingUnderSLE 𝒮`, `hG15 : FrozenGreenFunctionCrudeBound 𝒮`.

Ninth pass (2026-11-13): `hEnvS : ConeEnvironmentScalingUnderSLE 𝒮` follows from `hscale` for every model
(Derived/EnvironmentScalingHolds.lean, `coneEnvironmentScalingUnderSLE_of_scaling`). The forms
`closed_1_4_lp_noSC_noSup_derivedInputs_envScaling` and `closed_1_6_lp_noSC_noSup_derivedInputs_envScaling` are the
`_reducedCore` forms (Derived/CoreGffLowerDerived.lean) without the binder `hEnvS`.

Tenth pass (2026-11-13): the Green kernel bounds `h12 : GreenKernelUpperBoundStmt 𝒮` (Lemma 2.15),
`h13 : GreenKernelLowerBoundStmt 𝒮` (Lemma 2.16) and the corrected discrete Hölder estimate
`h15 : FrozenDiscreteHolderContinuityCorrected 𝒮` (Lemma 3.2) follow, for a model with normalized law `ν` and valid
reference environments, from one one-sided mating-rigid set `G` (`hG : MatingRigidLEOn G`) that is full for every
`γ`-correlated two-sided Brownian law (`hGnull`): `greenKernelUpperBoundStmt_of_reference`,
`greenKernelLowerBoundStmt_of_reference`, `frozenDiscreteHolderContinuityCorrected_of_reference` (with
`cellSizeEstimateStmt_holds`). The forms `closed_1_4_lp_noSC_noSup_derivedInputs_envScaling_rigidity` and
`closed_1_6_lp_noSC_noSup_derivedInputs_envScaling_rigidity` (Derived/EnvironmentScalingRigidity.lean) are the
`_envScaling` forms with `h12`, `h13`, `h15` replaced by the pair `(hGnull, hG)`.

Eleventh pass (2026-11-13): the pair `(hGnull, hG)` is supplied for `G := rigiditySet matingTriplePoints`.
`matingRigidLEOn_rigiditySet` proves `hG` with no input (the triple-point straddle lemma for the mating relation), and
`measure_compl_rigiditySet_matingTriplePoints_eq_zero` proves `hGnull` from four almost-sure properties of the
`γ`-correlated two-sided Brownian law: descent on both sides of each rational time (`hdesc`), Lévy's excursion-count
formula at each rational anchor in both time directions (`hexc`), no common weak contour pair (`hNC`), and the
triple-point size bound (`hZ3`: countable or of Hausdorff dimension `< 1/2`). The forms
`closed_1_4_lp_noSC_noSup_derivedInputs_envScaling_rigidityInputs` and
`closed_1_6_lp_noSC_noSup_derivedInputs_envScaling_rigidityInputs` (Derived/MatingRigidityAssembly.lean) are the
`_envScaling_rigidity` forms with `(hGnull, hG)` replaced by `(hdesc, hexc, hNC, hZ3)`.

Eleventh pass (2026-11-13): the lower half `hlow` of (1.8) (`F_ε(c₁ ε⁻¹) < 1/2`, Berestycki-Gwynne (1.8)) follows from
`h12`, `h13` and Berestycki-Gwynne Lemma 6.9 in its printed form (`h632`: `ψ₀` superpolynomial and independent of the
environment; inline hypothesis, no new Prop): `mεCdf_lower_of_lemma69` (Derived/CoreGffLowerOfLemma69.lean), through
the strong Lemma 6.11 (Derived/ExitTimeLowerLemma611Strong.lean) and `mεCdf_lower_of_exitTimeLowerTail`
(Derived/MepsLowerAssembly.lean); Lemma 2.18 is supplied by `exitTimeUpperBoundStmt_of_greenKernelUpper` (from `h12`).
The forms `closed_1_4_lp_noSC_noSup_derivedInputs_lemma69`, `closed_1_6_lp_noSC_noSup_derivedInputs_lemma69` are the
`_envScaling` forms, and `closed_1_4_lp_noSC_noSup_derivedInputs_envScaling_rigidity_lemma69`,
`closed_1_6_lp_noSC_noSup_derivedInputs_envScaling_rigidity_lemma69` (Derived/CoreGffLowerOfLemma69Rigidity.lean) the
`_envScaling_rigidity` forms, with `hlow` replaced by `h632`. Axioms propext, Classical.choice, Quot.sound.

Eleventh pass (2026-11-14): Berestycki-Gwynne Lemma 6.9 (`h632`, estimate (6.32)) follows from the uniform-start
invariance principle for the walk on the mated-CRT map, the named literature input `GMS21UniformStartInput`
([GMS21, Theorem 3.4], S6j/LitUniformStartInvariance.lean): `ExitTimeLowerTail.exitTimeLowerTail_of_uniformStart`
(S6j/ExitTimeLowerTail.lean), through the transfer of the walk event to planar Brownian motion modulo time
parametrization and the Brownian displacement-time bound (6.29) (S6j/ExitTailCombine.lean). The forms
`closed_1_4_lp_noSC_noSup_derivedInputs_envScaling_rigidity_uniformStart`,
`closed_1_6_lp_noSC_noSup_derivedInputs_envScaling_rigidity_uniformStart` (Derived/CoreGffLowerOfUniformStart.lean)
are the `_rigidity_lemma69` forms with `h632` replaced by `hN4 : GMS21UniformStartInput 𝒮`. Axioms propext,
Classical.choice, Quot.sound.

Eleventh pass (2026-11-14): Berestycki-Gwynne Lemma 6.10 (`h636`, estimate (6.36), the binder of the scaling
theorems `hEqLaw_of_scaling`, `hEqPath_of_scaling` and `isTightMeasureSet_data_interpWalkLaw_of_scaling`) follows from
the same named input `GMS21UniformStartInput`: `ExitTimeUpperTail.exitTimeUpperTail_of_uniformStart`
(S6j/ExitTimeUpperTail.lean). The walk side is the chain of successive exits of separation `δ - c`
(S6j/ExitTailUpperWalk.lean), the per-environment step is S6j/ExitTailUpperStep.lean, the Brownian estimate (6.22) is
S6j/ExitTailUpperBrownian.lean, with the displacement-time comparisons of Lattice-Probability
(`ContinuousPathStepTimeChain`, `ContinuousPathStepTimeStay`, `BrownianStayScaled`). The forms
`hEqLaw_of_uniformStart`, `hEqPath_of_uniformStart` and `isTightMeasureSet_data_interpWalkLaw_of_uniformStart`
(Derived/ScalingOfUniformStart.lean) are the scaling theorems with `h632` and `h636` both replaced by
`hN4 : GMS21UniformStartInput 𝒮`. The remaining binders of the scaling theorems are the Section 2 inputs
`h32, h213, h214, h217, h219`, the cone scaling `hEnvS` and the Lemma 6.13 bound `hbd`. Axioms propext,
Classical.choice, Quot.sound.

Eleventh pass (2026-11-14): the two reductions combined. The forms
`closed_1_4_lp_noSC_noSup_derivedInputs_envScaling_rigidityInputs_uniformStart`,
`closed_1_6_lp_noSC_noSup_derivedInputs_envScaling_rigidityInputs_uniformStart`
(Derived/CoreRigidityInputsUniformStart.lean) are the `_rigidityInputs` forms with `hlow` replaced by `hN4`
(equivalently, the `_rigidity_uniformStart` forms with `(hGnull, hG)` replaced by `(hdesc, hexc, hNC, hZ3)`). Binders:
`h1`, `h2`, `hN4`, `h10`, `h11`, `hdesc`, `hexc`, `hNC`, `hZ3`, `hGFF`, `hscale`. Axioms propext, Classical.choice,
Quot.sound.

Eleventh pass (2026-11-14): two of the four almost sure properties of correlated Brownian motion derived. `hdesc`
(descent on both sides of each rational time) is supplied in
`closed_1_4_lp_noSC_noSup_derivedInputs_envScaling_rigidityInputs_uniformStart_ratDescent`,
`closed_1_6_lp_noSC_noSup_derivedInputs_envScaling_rigidityInputs_uniformStart_ratDescent`
(Derived/CoreRigidityInputsRationalDescent.lean, 3b151695). `hexc` (Lévy's excursion-count formula at each rational
anchor in both time directions) holds for every `γ`-correlated two-sided Brownian law: Lattice-Probability
`LatticeProb.CorrelatedBM.ae_excursionCount_lrCoord` (Prob/CorrelatedBMExcursionCount.lean). The forms
`closed_1_4_lp_noSC_noSup_derivedInputs_envScaling_rigidityInputs_uniformStart_ratDescent_excursionCount`,
`closed_1_6_lp_noSC_noSup_derivedInputs_envScaling_rigidityInputs_uniformStart_ratDescent_excursionCount`
(Derived/CoreRigidityInputsExcursionCount.lean) are the `_ratDescent` forms without `hexc`. Binders: `h1`, `h2`,
`hN4`, `h10`, `h11`, `hNC`, `hZ3`, `hGFF`, `hscale`. Axioms propext, Classical.choice, Quot.sound.

Derived forms after the sixth pass (binders of `T` -> binders of `T_derivedInputs`; 31 forms):

| counted `T` | binders | supplied |
|---|---|---|
| `closed_1_4_lp_noSC_noSup` | 36 -> 6 | hBG, h0, h2, hV, hdiv, hF3, h27, hFL, hstd, hGBC, hconf, hK, hE, hE1, hE2, h32, h611, h82, hSup, hCons, hMono, hCompat, hThm11, hrescale, hND, hBdryHB, hExistHB, hProp56HB, hI2HB, hlocHB |
| `closed_1_6_lp_noSC_noSup` | 36 -> 6 | hBG, h0, h2, hV, hdiv, hF3, h27, hFL, hstd, hGBC, hconf, hK, hE, hE1, hE2, h32, h611, h82, hSup, hCons, hMono, hCompat, hThm11, hrescale, hND, hBdryHB, hExistHB, hProp56HB, hI2HB, hlocHB |
| `closed_2_3_lp` | 23 -> 1 | hBG, hND, hstd, hGBC, h32, hSup, hCons, hMono, hCompat, hBdryHB, hExistHB, hThm11, hProp56HB, hconf, hI2HB, hK, hlocHB, hE, hFL, hE1, hE2, hrescale |
| `closed_2_4_lp` | 18 -> 0 | hstd, hCentre, hOpen, hSup, hCons, hMono, hCompat, hBdry, hExist, hThm11, hProp56, hconf, hI2, hK, hloc, hE, hFL, hBG |
| `closed_2_5_lp` | 22 -> 1 | hstd, hCentre, hOpen, hSup, hCons, hMono, hCompat, hBdry, hExist, hThm11, hProp56, hconf, hI2, hK, hloc, hE, hFL, hBG, hE1, hE2, hND |
| `closed_2_6_lp` | 22 -> 1 | hstd, hCentre, hOpen, hSup, hCons, hMono, hCompat, hBdry, hExist, hThm11, hProp56, hconf, hI2, hK, hloc, hE, hFL, hBG, hE1, hE2, hND |
| `closed_2_19_ownBinders` | 4 -> 3 | hBG |
| `closed_3_3_ownBinders` | 4 -> 3 | hBG |
| `closed_3_4_ownBinders` | 4 -> 3 | hBG |
| `closed_3_5_lp` | 4 -> 3 | hBG |
| `closed_3_6_lp_uniform` | 6 -> 4 | _hm, _h32 |
| `closed_3_7_lp` | 6 -> 3 | hBG, hm, h32 |
| `closed_4_1_lp` | 4 -> 3 | hBG |
| `closed_4_2_lp` | 36 -> 11 | h23, h24c, h33, hstd, hCentre, hOpen, hSup, hCons, hMono, hCompat, hBdry, hExist, hThm11, hProp56, hconf, hI2, hK, hloc, hE, hFL, hBG, hE1, hE2, hND, hrescale |
| `closed_4_7_ownBinders` | 4 -> 3 | hBG |
| `closed_4_8_lp` | 4 -> 3 | hBG |
| `closed_5_1_lp_noSup` | 31 -> 5 | h27, hmodel, hFL, hstd, hGBC, hconf, hK, hE, hE1, hE2, hND, h32, h611, h82, hI2, hSup, hCons, hMono, hCompat, hBdry, hEx, hThm11, hProp56, hloc, hSC, hBG |
| `closed_5_2_ownBinders` | 4 -> 3 | hBG |
| `closed_5_3_clean` | 27 -> 5 | hBG, hND, hstd, hCentre, hOpen, hSup, hCons, hMono, hCompat, hBdry, hExist, hThm11, hProp56, hconf, hI2, hK, hloc, hE, hFL, hE1, hE2, hF3 |
| `closed_6_1_lp_noSup` | 33 -> 5 | h27, hmodel, hFL, hstd, hCentre, hconf, hK, hE, hE1, hE2, hND, hOpen, h611, h82, hI2, hSup, hCons, hMono, hCompat, hBdry, hExist, hThm11, hProp56, hloc, hBG, h0, h2, hV |
| `closed_6_4_lp` | 3 -> 0 | h0, h2, hV |
| `closed_6_10_lp` | 7 -> 3 | hBG, h0, h2, hV |
| `closed_7_1_lp` | 29 -> 4 | hBG, h0, h2, hV, hND, hstd, hGBC, h32, hSup, hCons, hMono, hCompat, hBdryHB, hExistHB, hThm11, hProp56HB, hconf, hI2HB, hK, hlocHB, hE, hFL, hE1, hE2, hrescale |
| `closed_8_1_lp_noSup` | 46 -> 5 | hm, h210, h34, h214, h28, h35c, h218, hH, hcone, h23, h24c, h33, hstd, hCentre, hOpen, hSup, hCons, hMono, hCompat, hBdry, hExist, hThm11, hProp56, hconf, hI2, hK, hloc, hE, hFL, hBG, hE1, hE2, hND, hrescale, h27, hmodel, h611, h82, h0, h2, hV |
| `firstPass_2_17_ownBinders` | 1 -> 0 | hBG |
| `firstPass_3_1_faithful` | 5 -> 4 | h27 |
| `firstPass_4_6_h35c` | 8 -> 7 | h27 |
| `firstPass_6_5_uniform` | 3 -> 0 | h0, h2, hV |
| `firstPass_6_7` | 9 -> 6 | hCC, hB1, hBG |
| `firstPass_6_8` | 9 -> 6 | hCC, hB1, hBG |
| `firstPass_6_9` | 9 -> 6 | hCC, hB1, hBG |

### Hypotheses the conclusions do not need (second stage; 2026-11-11)

`MatedCRT/FirstPass/Derived/CountedMinimal.lean` (generated; axiom audit `MatedCRT/Audit/MinimalCountedAxioms.lean`:
propext, Classical.choice, Quot.sound). For a counted theorem `T` (in its form of the table above when it has one),
`T_minimalInputs` states the same conclusion from a proper subset of the hypotheses: the conclusion follows without the
others by theorems already in the repository (search over all compiled theorems of this repository and of the
Harmonic-Balls package; the compiled file is the check). No binder is added and `T` is unchanged. The search finds no
such reduction for the other counted theorems; in particular the forms of 1.4 and 1.6 keep their 17 binders.

| counted `T` | binders | not needed |
|---|---|---|
| `closed_4_2_lp` | 21 -> 20 | hcone (`FrozenConeScalingLaw`) |
| `firstPass_6_7` | 8 -> 6 | hLit, hμ (`LitQuantumConeLQGMeasureExistence`) |
| `firstPass_6_8` | 8 -> 6 | hLit, hμ |
| `firstPass_6_9` | 8 -> 6 | hLit, hμ |

## Appendix B path: forms with the occupation identity or the strong compatibility derived (2026-11-11)

The counted declarations of the Table are unchanged. The forms below have the same conclusions as the counted forms of
their rows. Axioms: `MatedCRT/Audit/AppendixBAxioms.lean` (3c1fada4; 14 lines, each prints `propext`,
`Classical.choice`, `Quot.sound`).

| result | form | file:line | commit | binders | relation to the counted form of the Table |
|---|---|---|---|---|---|
| 5.1 | `closed_5_1_lp_noSup_noSC` | MatedCRT/FirstPass/Closure/Clean51NoSC.lean:24 | 488d5bf2 | 30: data 2 core 1 External 1 Step 1 HB 13 Frozen 11 DRAFT 1 | Strict sub-list of `closed_5_1_lp_noSup` (31 binders), same order: `hSC : ClusterStrongCompatibilityStmt` is supplied by `frozenClusterStrongCompatibility_of_volumeGrowth hI2` (Closure/HSCDerived.lean:19), as in rows 1.4n and 1.6n. Rule 1 applies. The Table row 5.1 is not switched here, because `closed_5_1_lp_noSup_derivedInputs` (previous section) is stated over the Table form. |
| 1.4 | `closed_1_4_derivedOccupation` | MatedCRT/FirstPass/Closure/AppendixBRewire.lean:156 | c4e59c78 | 35 | Not a sub-list of `closed_1_4_lp_noSC_noSup` (36 binders). hF3 and hGBC are supplied (`frozenDiskGreenNonnegCont_holds`, `frozenGreenBallCentre_holds`). `hcore : CertifiedReferenceModelCore ν 𝒮` is replaced by `hcoreB : CertifiedReferenceModelCoreNoOccupation ν 𝒮` (AppendixBRewire.lean:65: the conjuncts of the core other than `FrozenLBMGreenOccupationRescaled 𝒮`; a sub-conjunction, not a new frozen Prop). One binder is added, hGFF. The other 32 binders are those of the counted form. |
| 1.6 | `closed_1_6_derivedOccupation` | MatedCRT/FirstPass/Closure/AppendixBRewire.lean:206 | c4e59c78 | 35 | As row 1.4, over `closed_1_6_lp_noSC_noSup`. |

- **hGFF** is an inline `∀` Prop, written once per file (OccupationClosureCone.lean:49, AppendixBRewire.lean:103); no
  file defines it and it is not printed verbatim in the paper. Statement: for every whole-plane GFF model, every
  strictly increasing sequence of dyadic scales along which the gaps of the regularized clocks of `h^ℂ - γ log|·|`
  satisfy the summable bounds, and every countable family of measurable subsets of the disc `B_r(z)`, almost surely
  the expected occupation measure of the limit clock up to the exit time of the disc is finite and agrees on the
  family with the chaos limit weighted by twice the Green function of the disc. Math desk: TRUE as typed (MQ-fp-1,
  confirmed by the independent check; notes/fp-gaps/MATH-ANSWERS.md); its written reduction uses the convergence of
  the chaos (Berestycki 2017, Theorem 1.1), the occupation formula of killed Brownian motion on a disc and the
  polarity of points. It is a cited input.
- **Whether `closed_1_4_derivedOccupation` and `closed_1_6_derivedOccupation` replace the counted forms of 1.4 and 1.6
  is an operator decision** (rule 1 does not apply: one binder is added).
- The other counted theorems that bind `hC : CertifiedReferenceModel ν 𝒮` lose the Appendix B conjunct in the same way,
  by `hC := hcoreB.toModel_of_fieldLaw hFL hGFF hT` (AppendixBRewire.lean:140); no wrapper is committed for them.

### Appendix B input hGFF: killed occupation identity proved (2026-11-14)

- `KilledBrownianOccupationOnBall z r` (Potential.lean:275; the binder `hS0` of the `closed`-`closed5` forms and the
  binder `hK` of `frozenLBMGreenOccupationRescaled_of_coneGFFLaw_killedOccupation`, LimClockOccupationReduction.lean:130)
  is now a theorem for every `z`, `r`: `killedBrownianOccupationOnBall` (FirstPass/Derived/KilledBrownianOccupationHolds.lean,
  0de6b9d9). Route: Dynkin at the exit time, logarithmic potential, exit averages of the Newtonian kernel on a disc
  (4e7df48f, 59a52c94, 84cb0edb, 8c25244f, 226277ea), smooth-test agreement of the killed occupation measure with
  `2 G(y, x) dx` (8a541e55), and equality of finite measures from smooth compactly supported tests (Lattice-Probability
  `measure_eq_of_forall_integral_contDiff_hasCompactSupport_eq`). Axioms propext, Classical.choice, Quot.sound.
- Derived wrapper `frozenLBMGreenOccupationRescaled_of_coneGFFLaw_killedOccupation_derived` (same file): `hGFF` follows
  from `hlaw` and the two remaining inputs `hU` (uniform integrability of the regularized clock integrals) and `hF0`
  (finiteness of the Green-weighted chaos at the pole 0). No counted form changes.
- `hF0` is now a theorem: `ae_gmcGreenMeasure_ball_lt_top_pole_zero` (FirstPass/Derived/GmcGreenMassAtPole.lean, f1f4b60a):
  for a whole-plane GFF, `0 < γ < 2`, `ρ < ρ₂ < 1` and a disc `B_r(z)` containing 0, almost surely the Green-weighted
  cut-off γ-LQG mass of `B_r(z)` with pole 0 is finite. Route: first moments tilted by `exp(-γ h_τ(0))` on the
  `e`-adic annuli about 0 (574b8b4c, 1aed8eee), Borel-Cantelli on the circle averages at 0 (55f50cda), the dyadic
  Green bound at the pole, no atom at 0, and finiteness on compact sets away from 0. Axioms propext,
  Classical.choice, Quot.sound.
- Derived wrapper `frozenLBMGreenOccupationRescaled_of_coneGFFLaw_killedOccupation_F0_derived`
  (FirstPass/Derived/KilledBrownianOccupationF0Holds.lean): `hGFF` follows from `hlaw` and `hU` alone. The remaining
  input of hGFF is `hU`. No counted form changes.
- `hU` is a theorem: `uniformIntegrable_setLIntegral_regClockMeasure_dyadic`
  (FirstPass/Derived/RegClockUniformIntegrable.lean, 7307943d), with the derived wrapper
  `frozenLBMGreenOccupationRescaled_of_coneGFFLaw_derived` (same file): `hGFF` follows from `hlaw` alone. Route
  (GRV16 Thm 2.7(1), the L¹ Cauchy argument): finite first moments `E T_ε ≤ 2^{γ²} M E[σ]` from the first moment of
  the circle-average density (`lintegral_prod_setLIntegral_regClockMeasure_le`); below the distance from 0 to
  `tsupport g`, `E|T_{2^{-m-1}} - T_{2^{-m}}| ≤ K 2^{-κm}` (U4 near-diagonal occupation moment 804dde9..21aa9827 in
  the library, U5c 6c52328d, U5d fbb148a5); summable L¹ increments give one integrable dominating function (library
  `UniformIntegrableDominated`, 0a7c271), hence uniform integrability along every subsequence. Axioms propext,
  Classical.choice, Quot.sound. No counted form changes.
- `hGFF` is a theorem: `KilledOccupation.ae_mem_occupationAgreementEvent_holds`
  (FirstPass/Derived/RevuzOccupationHolds.lean, 6afaa549), exactly the binder `hGFF` of the counted forms, from
  `ae_mem_occupationAgreementEvent_of_killedOccupation` with its three inputs supplied (`killedBrownianOccupationOnBall`,
  `uniformIntegrable_setLIntegral_regClockMeasure_dyadic`, `ae_gmcGreenMeasure_ball_lt_top_pole_zero`). Same file:
  `coneUnitDiskGFFLaw_holds` (`hlaw` from `coneWholePlaneFieldLawStep_holds`), `frozenLBMGreenOccupationRescaled_holds`
  (conjunct 9 of `CertifiedReferenceModelCore`, no hypothesis), and the counted forms
  `closed_1_{4,6}_lp_noSC_noSup_derivedInputs_envScaling_rigidityInputs_uniformStart_ratDescent_excursionCount_cauchyGHM_revuz`
  = the `_cauchyGHM` forms (CoreRigidityInputsNoContourTriple.lean) with `hGFF` supplied; same conclusions, binders
  h1 h2 hN4 h10 h11 hCP hGHM hscale. Axioms propext, Classical.choice, Quot.sound; 0 warnings.

### Cauchy point polarity supplied (2026-11-14)

`LatticeProb.CorrelatedBM.cauchyPointPolarInput` (Lattice-Probability `Prob/CauchyPointPolar.lean`, 15c01bd) proves
the input `hCP`. Its proof uses first-passage estimates and a grid first-hit decomposition to establish a polarity
estimate, then passes to all levels using left continuity of the passage times.

`FirstPass/Derived/RevuzOccupationCauchyPolar.lean` (5120259b) supplies this theorem in four derived forms of
Theorems 1.4 and 1.6. The `_cauchyGHM_polar` forms retain `hGFF`; the `_cauchyGHM_revuz_polar` forms also supply
`hGFF` via the occupation identity above. The latter forms have the same conclusions as the `_cauchyGHM_revuz`
forms and retain the input hypotheses `h1`, `h2`, `hN4`, `h10`, `h11`, `hGHM`, and `hscale`.

### Uniform-start input: block-exit route (2026-11-19)

Status of `hN4 : GMS21UniformStartInput 𝒮` (the named literature input of the forms above; not yet discharged).
The input is reduced to walk-side block-exit data by new non-counted leaves, none of which removes a counted
hypothesis:
- `FirstPass/Derived/UniformStartGoodSandwich.lean:166` (`goodG`) is the event on which the stopped walk from every
  vertex of the closed ball of radius `ρ` satisfies the all-set inequality against stopped planar Brownian motion.
- `BlockExitSkeletonJoinParameters.lean` and `BlockExitSkeletonJoinParametersDerived.lean`
  (`exists_blockExit_parameters_allSet_le_derived`, the latter with the transfer of a one-sided Prokhorov bound through
  skeletons supplied by `LatticeProb.measure_preimage_le_of_prokhorovLE_of_approx`) choose the block parameters
  `(s, d', δ₀, N)` from `(ρ, R, κ)`, independently of the environment and the mesh, and record the Brownian reach
  bound (`κ/16`) within `N` blocks.
- `BlockExitSkeletonGoodG.lean` (`exists_blockExit_parameters_mem_goodG`, `ae_eventually_mem_goodG_of_blockExit`,
  `gms21UniformStartInput_of_blockExit`): `GMS21UniformStartInput 𝒮` follows from the single walk-side hypothesis
  `hwalk`: for every valid environment, `0 < ρ < R`, `κ > 0`, null mesh `e` and all positive `(s, d', δ₀, N)` at which
  Brownian motion from `closedBall 0 ρ` reaches the far set within `N` blocks outside probability `(κ/2)/16`: almost
  surely eventually in the mesh, at every vertex in `closedBall 0 ρ`, the laws of the block-exit positions of the
  interpolated walk and of planar Brownian motion satisfy `ProkhorovLE` at `(δ₀, (κ/2)/4)` and the walk misses the far
  set within `N` blocks with probability at most `(κ/2)/8`.
- `BlockExitSkeletonGoodGSandwich.lean` (`exists_blockExit_parameters_mem_goodG_sandwich`,
  `ae_eventually_mem_goodG_of_blockExit_sandwich`, `gms21UniformStartInput_of_blockExit_sandwich`): the same with the
  frozen set `farSet (ball 0 R) d'` replaced by `F = ballFrozenSet s (R + d')`
  (`BlockExitGridCellFrozen.lean`: the union of the closed grid cells of mesh `s` missing `ball 0 (R + d')`; measurable,
  grid compatible, and `farSet (ball 0 R) d₁ ⊆ F ⊆ farSet (ball 0 R) d'` for `d' + 2 s ≤ d₁`). The block parameters
  `(s, d', d₁, δ₀, N)` are independent of `F` (`BlockExitSkeletonJoinParametersSandwichDerived.lean`). The walk-side
  hypothesis `hwalk` is then stated for all positive `(s, d', δ₀, N)` and every `d₁ ≥ d' + 2 s`, with the Prokhorov
  bound and the non-reach bound for the walk frozen on `F`, and the Brownian reach guard `(κ/2)/16` at `F`. Its chain
  ingredients are the grid-compatible frozen kernels of `BrownianBlockExitChain.lean`
  (`prokhorovLE_chainSeqLaw_frozenBlockExit_of_gridLineStable`); the walk-side adapter for `F` is not yet written.
- The reach guard is essential: without it `hwalk` is false (`N = 0`, the walk cannot reach the far set).
- Remaining for `hwalk`: the closeness of the one-step block-exit kernels (invariance principle input, `hclose`) and the
  chain from the one-step bound to the `N`-block law (`BlockExitWalk*.lean`), and the walk reach bound.
- `GMS21UniformStartOfHdiag.lean` (`gms21UniformStartInput_of_hdiag`): `GMS21UniformStartInput 𝒮` follows from the
  single diagonal estimate `hdiag`, stated almost surely, eventually in the mesh, along every null sequence. This is the
  form the literature does not give for the `γ`-quantum cone: the convergence of the walk (Gwynne-Miller-Sheffield,
  Tutte embedding of the mated-CRT map, Theorem 3.4) is in probability.
- `UniformStartSubsequence.lean` and `GMS21UniformStartOfHdiagProb.lean` (`gms21UniformStartInput_of_hdiagProb`):
  `GMS21UniformStartInput 𝒮` follows from `hdiagProb`, the diagonal estimate in probability: for every valid
  environment, `s > 0`, `ρ₀` and `δ > 0` there is a scale `θ ∈ (0, s / 2]` with `24 θ / s ≤ δ / 2` such that for every
  `θ' > 0` there is `ε₀ > 0` with, for all `ε ∈ (0, ε₀)`, the outer measure of the set of environments in which some
  point `y` off `ballFrozenSet s ρ₀` and some vertex `u` within `θ` of `y` have the one-step block-exit kernel of the
  walk not `(δ, δ / 2)`-close to the planar Brownian exit law from `u` out of the block of `y`, at most `θ'`. The chain
  of the previous items is rerun along a subsequence of each null sequence (`ae_eventually_mem_goodG_of_blockExit_sandwich_sub`,
  `exists_eps_uniformStart_bound_sub`, `gms21UniformStartInput_of_blockExit_sandwich_sub`). Two general measure-theory
  statements (first Borel-Cantelli along a subsequence for arbitrary sets, reverse Fatou along subsequences) are
  inline hypotheses of `gms21UniformStartInput_of_hdiagProb`; `gms21UniformStartInput_of_hdiagProb_derived`
  (`GMS21UniformStartOfHdiagProbDerived.lean`) supplies both from the library
  (`LatticeProb.exists_strictMono_ae_eventually_notMem_of_tendsto_measure`,
  `LatticeProb.exists_eps_measure_compl_le_of_ae_eventually_subseq`). `hdiagProb` is the remaining content of
  `GMS21UniformStartInput`.
The alternative inner-ball cellwise chain (`UniformStartGoodPackageInner.lean`, `GMS21UniformStartOfCellwiseInner.lean`)
is kept as a second route.

### Brownian-limit input in reference form; time-change inputs proved (2026-11-19)

- `FirstPass/Derived/BG20ReferenceOfEveryEnvironment.lean` (`bg20Reference_of_bg20`): the binder `hBG` of
  `randomWalkToLBMStmt_of_bg20` (Berestycki-Gwynne (2020), Theorem 1.2, in every valid environment) implies, given
  `h1` and `h10`, the binder `hBGref`: one valid environment of a model with law `ν`, with measurable versions of its
  field and curve, along which the convergence holds. So `hBGref` is no stronger than `hBG`.
- `FirstPass/Derived/RandomWalkToLBMStmtOfBG20Reference.lean` (`randomWalkToLBMStmt_of_bg20_reference`,
  `closed_1_4_quantumConeScaling_coneDimension_bg20ref`, `closed_1_6_quantumConeScaling_coneDimension_bg20ref`):
  Theorems 1.4 and 1.6 with binders `h1 h2 hN4 h10 hBGref`. The convergence is transferred from the reference
  environment to every valid environment sharing `ν` (identical joint law of curve and multiplicities,
  `FirstPass/Derived/IdentificationTransfer.lean`).
- The three literature inputs of `External/RevuzTimeChange.lean`, ingredients of the identification of subsequential
  limits as time-changed Brownian motion (Berestycki-Gwynne (2020), Proposition 7.10) inside `hBGref`, are proved;
  none is a counted binder:
  - `RevuzInvariantInput` (`:128`): `revuzInvariantInput_derived` (`FirstPass/Derived/RevuzInvariant.lean`);
  - `TimeChangeInvariantUniqueInput` (`:136`): `timeChangeInvariantUniqueInput_derived`
    (`FirstPass/Derived/TimeChangeInvariantUnique.lean`);
  - `RevuzUniquenessInput` (`:120`): `revuzUniquenessInput_derived` (`FirstPass/Derived/RevuzUniqueness.lean`;
    Fukushima-Oshima-Takeda (2011), Theorem 5.1.4, via localizers of the σ-finite Revuz measure and the dyadic Taylor
    expansion of `log(1 + N²)` for the difference `N` of two window integrals).
  `FirstPass/Derived/MarkovTimeChangeRevuzUniqueDerived.lean`
  (`exists_pathLaw_time_scale_of_isMarkovTCBM_revuzUnique_derived`,
  `exists_measurable_timeScale_of_isMarkovTCBM_revuzUnique_derived`) states the time-change identifications with no
  Revuz hypothesis left. Remaining content of `hBGref` (a description only: no Lean statement isolates these parts,
  and no counted route imports the wrappers above yet): the other parts of the proof of Berestycki-Gwynne (2020),
  Theorem 1.2 (Markov property of subsequential limits, invariance of the LQG measure, the time-change constant being
  deterministic) and the existence of a valid environment realizing the reference construction (`h1`, `h10`).

### Lemma 7.4 (binder `hN5`): the Markov half is proved, the time-change half remains (2026-11-19)

- `FirstPass/Derived/MarkovHalfOfHN5.lean` (`ae_markovAt_of_tendsto_law_interpWalkLaw`): if the interpolated walk
  laws `P̃^{ε_n}` converge in law to `ν₂`, the quenched walk laws are equicontinuous in law and `m_{ε_n} → ∞`, then for
  every `(z₀, t)` the limit `s` satisfies `MarkovAt s z₀ t` for `ν₂`-almost every `s`.
- `FirstPass/Derived/HN5OfDefinesTimeChange.lean` (`hN5_of_defines`): the counted binder `hN5` (conclusion
  `∀ᵐ P ∂ν₂, IsMarkovTCBM P`) follows from `hEnvS`, `hN4`, `h1`, `h10`, `hU` and a binder `hN5a` with the same premises
  and the conclusion `∀ᵐ P ∂ν₂, DefinesTimeChangedBM P`. The equicontinuity in law comes from `hEqLaw_of_uniformStart_holder`
  and `m_{ε_n} → ∞` from `tendsto_mε_atTop_of_uniformStart`, both from `hN4`; the sequence is shifted so that
  `0 < m_{ε_n}` for every `n`.
- `FirstPass/Derived/ConvergenceOfIDLAOfMarkovLimitHN5a.lean` (`randomWalkToLBMStmt_of_markovLimit_derived_hN5a`):
  `randomWalkToLBMStmt_of_markovLimit_derived` with `hN5` replaced by `hN5a`. The counted theorems are unchanged.
- `hN5a` is a conjunct of the conclusion of `hN5`, hence no stronger than `hN5`. Remaining content of Lemma 7.4:
  that every subsequential limit defines a time change of Brownian motion (the part of the argument of
  Berestycki-Gwynne (2020) resting on [GMS21, Theorem 3.4] and Propositions 6.1 and 6.14 and the Skorokhod
  representation theorem); no Lean statement of it is proved yet.

#### Lemma 7.4, continued: no flat intervals, strict monotonicity of the time change (2026-11-19)

- `FirstPass/Derived/NoFlatOfTendstoLaw.lean` (`ae_forall_apply_constantOnInterval_eq_zero_of_tendsto_law_interpWalkLaw`):
  if the interpolated walk laws converge in law to `ν₂` then `ν₂`-almost surely, for every `z`, `P_z` gives mass zero
  to the paths constant on an interval of positive length (Berestycki-Gwynne (2020), Proposition 6.1, last claim),
  from `hEnvS`, `hN4`, `h1`, `h10`, `hU` (the inputs of the window estimate are supplied as in
  `hEqLaw_of_uniformStart_holder`).
- `FirstPass/Derived/HN5OfContinuousTimeChange.lean`: `definesTimeChangedBM_of_monotone_of_noFlat` (a continuous
  nondecreasing time change whose law has no flat interval is strictly increasing) and
  `hN5a_of_continuousTimeChange` (`hN5a` from `hN5b`, the same premises with `Monotone` in place of `StrictMono`).
- `FirstPass/Derived/ConvergenceOfIDLAOfMarkovLimitHN5b.lean` (`randomWalkToLBMStmt_of_markovLimit_derived_hN5b`):
  `randomWalkToLBMStmt_of_markovLimit_derived` with `hN5` replaced by `hN5b`. `hN5b` is implied by `hN5` (strictly
  increasing implies nondecreasing), so it is no stronger. Remaining content of Lemma 7.4: that a subsequential limit
  is a continuous nondecreasing time change of Brownian motion (equality of the laws of the stopped curve classes from
  `hN4`, then a coupling); blueprint `notes/blueprints/d2-11-N5a.md` in the fleet directory.

### Lemma 7.4 (binder `hN5`): discharged (2026-11-19)

- `FirstPass/Derived/HN5Discharged.lean` (`randomWalkToLBMStmt_of_markovLimit_derived_noHN5`):
  `randomWalkToLBMStmt_of_markovLimit_derived_hN5c` with the premise `hN5c` proved. The counted theorems and the frozen
  statements are unchanged. The remaining premises of this wrapper are `h1 h2 hN4 h10 hN8' hN9`; `hN5` and its
  reductions `hN5a`, `hN5b`, `hN5c` no longer occur.
- Chain (Berestycki-Gwynne 2020, proof of Lemma 7.4): finite exit of the limit from every ball, from `hN4`
  (`ExitTailUniformStart`, `ExitTailAllRadii`, `ExitTailClock`, `ExitTailInterpWalkLaw`, `ExitTailLimit`,
  `ExitTailAllRadiiLimit`); identification of the stopped class law at regular radii (`RegularExitMixture`,
  `ClassLawLimitIdentification`, `RegularExitLimitLaws`); lowering of the radius (`ExitClassLowering`); extension from a
  dense countable set of starting points to all `z` (`ClassLawAllStarts`: `ae_forall_map_stoppedExitCurve_eq_of_tendsto_law_interpWalkLaw`,
  for every `z` and every `r > ‖z‖`, stronger than `hN5c`).

### Lemma 7.4 and the Markov limit (binder `hN8'`): discharged relative to `h10` (2026-11-20)

- `FirstPass/Derived/HN8OfRevuzLintegralGlue.lean` (`hN8'_of_hasReferenceEnvironments`,
  `randomWalkToLBMStmt_of_markovLimit_derived_noHN5_noHN8`, `closed_1_4_quantumConeScaling_coneDimension_markovLimit_noHN5_noHN8`,
  `closed_1_6_quantumConeScaling_coneDimension_markovLimit_noHN5_noHN8`): `hN8'` exactly as typed in
  `randomWalkToLBMStmt_of_markovLimit_derived_noHN5` follows from `h10`. The counted theorems and the frozen statements
  are unchanged. The remaining premises of the wrappers (Theorems 1.4 and 1.6 in the Markov limit form, `hN5` and `hN8'`
  both proved) are `h1 h2 hN4 h10 hN9`.
- Chain (Revuz identification of the limiting Liouville clock, desk MQ-fs-22): for every valid environment, almost
  surely every PCAF version of the clock has `∫⁻ f d(revuz planarLaw G) = ∫⁻ f dμ` for each nonnegative continuous
  compactly supported `f` (`ae_lintegral_revuz_eq_of_isValid`, from `lintegral_ofReal_revuz_eq_of_lqgClock`:
  `OccupationBallLaw*.lean` and the LP general leaves; ball-mass bound `ae_approximant_ballBound_of_isValid`);
  rational rectangle tents then identify the Revuz measure with `S.μ ω` (`ae_forall_revuz_eq_of_ratRectTent`), and
  invariance of the law field follows (`HN8OfRevuzTestIdentity.lean`, `HN8OfRevuzIdentification.lean`).
- `hN8'` is discharged only relative to `h10` (the reference environments of the model), as the other premises of the
  wrapper that use the reference environments.

### Lemma 7.18 (binder `hN9`): reduced to the chart forms of Lemmas 7.20 and 7.21 (2026-11-23)

Paths relative to `MatedCRT/FirstPass/Derived/`. Berestycki-Gwynne (2020) = BG20 (arXiv:2003.10320).
- `HN9OfLocalSpeedRecovery.lean`: `BG20LocalSpeedRecoveryInput` (`:92`: on a probability space mapping onto the limit
  law `ν'` of the binder, two independent random elements and measurable real functions of them which equal every
  admissible time-change constant almost surely) implies `hN9` exactly as typed (`hN9_of_bg20LocalSpeedRecovery`,
  `:117`; two independent almost surely equal random variables are almost surely constant), and conversely
  (`bg20LocalSpeedRecoveryInput_of_hN9`, `:165`). Wrappers `..._markovLimit_bg20LocalSpeedRecovery` (`:221`).
- `JointSubsequentialLimit.lean` (`exists_subseq_tendsto_integral_prod_of_tendsto_integral`, `:66`) and
  `HN9OfJointLimitSpeedRecovery.lean`: along a subsequence the joint laws with the curve converge;
  `BG20JointLimitSpeedRecoveryInput` (`:67`) implies `BG20LocalSpeedRecoveryInput` (`:90`).
- `HN9OfChartLaws.lean`: stopping a path at its exit from an open set and then applying a continuous map commutes with
  linear time changes and is Borel, so the chart image of a time-changed Liouville Brownian law is the time change of
  the chart image (`chartLaw_eq_map_timeScalePath`, `:153`: the time-change part of BG20 Lemma 7.20). The time-change
  constant is the ratio of the exit-time medians from the unit disc under the chart Liouville Brownian law and under
  the chart law (`coe_eq_exitMedianRatio_chartLaw`, `:216`). `BG20ChartLawInput` (`:188`) implies
  `BG20LocalSpeedRecoveryInput` (`bg20LocalSpeedRecoveryInput_of_chartLaws`, `:245`).
- `HN9OfJointChartLaws.lean`: on the joint limit `ν''` of (field coordinates, `E`, curve, walk laws), the window of
  times `a < u < b` has the point `η(u)` and the domain `windowDomain` (the connected component of the interior of
  `η([a, b])` containing `η(u)`). `BG20JointChartLawInput` (`:84`) implies `BG20ChartLawInput` (`:112`).
- `LBMPathLawFieldStartExit.lean` (`ae_forall_ae_lbmPathLawField_start_exit`, `:48`): for a valid environment, almost
  surely, for every `z`, almost every path of the rescaled Liouville Brownian law from `z` starts at `z` and leaves
  every ball; the same holds at `η(u)` on the joint limit.
- `HN9OfWindowCharts.lean`: `IsInverseChart` (`:40`: `ψ(η(u)) = 0`, `ψ` injective on the closure of the domain,
  holomorphic on it, onto the unit disc, frontier onto the unit circle). For inverse charts the chart image of the
  Liouville Brownian law starts at `0` and leaves the unit disc almost surely (`ae_windowLBMChartLaw_start_exit`,
  `:93`). `BG20WindowChartInput` (`:125`) implies `BG20JointChartLawInput` (`:152`).
- `HN9OfChartField.lean`: the chart field `h ∘ φ + Q log |φ'|` (`φ = ψ⁻¹`) by its pairings with the test functions on
  the unit disc, `f ↦ ⟨h, (f ∘ ψ) |ψ'|²⟩ + Q ∫ log |φ'| f` (`chartFieldPairing`, `:121`; the transported test function
  is smooth with compact support in the domain, `contDiff_chartTestFun`, `:85`), for the field recovered from the
  coordinates (`windowChartField`, `:129`). `BG20ChartFieldInput` (`:144`) implies `BG20WindowChartInput` (`:170`),
  hence `hN9` (`hN9_of_bg20ChartField`, `:190`). Counted wrappers `randomWalkToLBMStmt_of_markovLimit_bg20ChartField`,
  `closed_1_4_quantumConeScaling_coneDimension_markovLimit_bg20ChartField` (`:216`) and
  `closed_1_6_quantumConeScaling_coneDimension_markovLimit_bg20ChartField`: premises `h1 h2 hN4 h10 hC`, same
  conclusions. The wrappers with `BG20LocalSpeedRecoveryInput`, `BG20JointLimitSpeedRecoveryInput`,
  `BG20ChartLawInput` and `BG20JointChartLawInput` remain; `BG20ChartFieldInput` implies `BG20JointChartLawInput`,
  `BG20ChartLawInput` and `BG20LocalSpeedRecoveryInput` (`bg20LocalSpeedRecoveryInput_of_chartField`, `:181`).
- `InverseChartOfJordan.lean`: a nonempty bounded preconnected open set whose frontier is a Jordan curve has every
  component of its complement unbounded (Jordan curve theorem), and has an inverse chart at each of its points
  (`exists_isInverseChart_of_isJordanCurve`, `:110`: Carathéodory's theorem for Jordan domains, Pommerenke (1992),
  Theorem 2.6, the holomorphic inverse of a univalent map and Tietze's extension theorem, all from Mathlib and LP).
  For windows: `exists_isInverseChart_windowDomain` (`:215`), when `η(u)` is in the interior of `η([a, b])` and the
  frontier of the window domain is a Jordan curve.
- Remaining content of `BG20ChartFieldInput`, for all `a < u < b < a' < u' < b'` on the joint limit:
  (I1) almost surely `ψ` and `ψ'` are inverse charts of the two windows; (I2) the kernel `K`, the chart fields and the
  window chart laws are Borel; (I3) the coordinate change of Liouville Brownian motion (Berestycki, arXiv:1301.3356,
  the conformal invariance theorem of Section 1; cited in BG20 as [Ber15, Theorem 1.3]): almost surely the chart image
  of the Liouville Brownian law from `η(u)`, stopped at the exit from the window domain, is `K` of the chart field;
  (I4) BG20 Lemma 7.21: the pairs (chart field, window chart law) of the two windows are independent (BG20 derive it
  from Duplantier-Miller-Sheffield, Theorem 1.9). For (I1), `η(u)` lies almost surely in the interior of `η([a, b])`
  for the environment (`MatedCRTEnv.IsValid.ae_fixedTime_mem_interior_image`, `ValidCurveFixedTime.lean:25`); the
  Jordan property of the frontier of the window domain (flow-line description of space-filling SLE) and a Borel choice
  of the inverse chart are not formalized.
- Scope. `BG20ChartFieldInput 𝒮`, like `hN9`, quantifies over every valid environment of the model `𝒮`, and in the
  counted forms `𝒮` is an arbitrary model of the law `ν`. Berestycki-Gwynne prove Lemmas 7.20 and 7.21 for the genuine
  law (whole-plane space-filling SLE on a γ-quantum cone) only. For a law `ν` other than the genuine one which is
  realized by valid environments, it is not known whether they hold (as for `hTutteLP`, below).
- Departures from the printed proof of Lemma 7.18. (a) Lemma 7.22 is not used as printed: the constant is recovered as
  the ratio of exit-time medians, a measurable function of (chart field, chart law); the mutual singularity of the two
  laws for each pair `c₁ ≠ c₂` does not by itself give such a function. (b) Lemma 7.20 is split: the time change is
  proved and the coordinate change (I3) is the input. (c) Lemma 7.21 is used for the pairs `(h^D, P^D_0)`; the chart
  curve `η^D` is not needed. (d) The chart field is given by its pairings with test functions on the unit disc.
  (e) The inverse chart is a continuous map of `ℂ` which extends `φ⁻¹` from the closure of the window domain.
  (f) The walk of BG20 runs at the raw speed `ε⁻¹`, `interpWalkLaw` at the median normalization `m_ε`; along a further
  subsequence `ε m_ε` tends to a deterministic positive limit (end of the proof of BG20 Theorem 1.2), and the chart laws
  for the two normalizations differ by the corresponding deterministic time change.

### The uniform-start input (binder `hN4`): reduced to the stopped-curve comparison of GMS21 Theorem 3.4 (2026-11-23)

Paths relative to `MatedCRT/FirstPass/Derived/`. GMS21 = Gwynne-Miller-Sheffield, arXiv:1705.11161.
- `GMS21UniformStartOfReference.lean`: valid environments of models with the same normalized law `ν` have the same law
  of (curve version, edge multiplicities) (`map_curveVersion_mult_eq_of_valid`, from `ReferenceTripleLaw.lean:78`), so
  the failure event of `hN4` is bounded by the mass of the bad data under that law
  (`measure_compl_uniformStartGood_le_map`). `gms21UniformStartInput_of_reference` (`:104`): `hN4` from `h1` and a
  law-level bound on one valid environment of a model with law `ν`.
- `UniformStartDilation.lean` and `GMS21UniformStartOfReciprocalMesh.lean` (`gms21UniformStartInput_of_uniform_reciprocal`,
  `:55`; `gms21UniformStartInput_of_reference_reciprocal`, `:316`): with `h2`, bounds at the cell masses `1/n` suffice.
- `GMS21UniformStartOfSelectedCell.lean`: the walk from the smallest cell containing the start
  (`uniformStartSelectedData`, `:47`) and its form with both paths stopped at the exit from the ball
  (`uniformStartSelectedBallData`, `:168`; the comparison established in the proof of GMS21 Theorem 3.4, case 1);
  `gms21UniformStartInput_of_selected_reference` (`:150`), `gms21UniformStartInput_of_selectedBall_reference` (`:255`).
- `GMS21UniformStartOfSelectedProkhorov.lean`: the same with the Lévy-Prokhorov distance of the laws of the two stopped
  curves (`uniformStartSelectedLPData`, `:43`; `gms21UniformStartInput_of_selectedLP_reference`, `:80`).
- `HN4OfSelectedReferenceCounted.lean`: counted forms
  `closed_1_4/closed_1_6_quantumConeScaling_coneDimension_markovLimit_noHN5_noHN8_tutte` (`:42`, `:71`; premises
  `h1 h2 hTutte h10 hN9`), `..._tutteBall` (`:101`, `:131`) and `..._tutteProkhorov` (`:161`, `:191`; premises
  `h1 h2 hTutteLP h10 hN9`), same conclusions. `hTutteLP`: for each `0 < γ < 2`, some model with law `ν` has a valid
  environment with a measurable version of its curve such that, for all `0 < ρ < R` and `κ, θ > 0` and all large `n`,
  the law of (curve, multiplicities at cell mass `1/n`) gives mass at most `θ` to the complement of
  `uniformStartSelectedLPData (1/n) ρ R κ`. Besides the Prokhorov bound, `uniformStartSelectedLPData` asks that the
  interpolated walk leave `B_R(0)` almost surely from every selected start (`GMS21UniformStartOfSelectedProkhorov.lean:45`);
  GMS21 do not print this clause.
- `ZeroConeRootFiniteExpectation.lean` (`IsMatingOfTreesCoupling.lintegral_rootRatio_mul_conductance_lt_top`, `:310`):
  the finite-expectation hypothesis (1.5) of the invariance principle of Gwynne-Miller-Sheffield (arXiv:1807.07515) for
  the root cell of the shifted zero-cone configuration, from the cell moments of the coupling (the cells meeting the
  root cell are bounded by the inner and outer degrees, `card_le_degInner_add_degOuter`, `:117`; Hölder with an
  exponent below `4/γ²`, `lintegral_diamAreaSup_mul_deg_lt_top`, `:241`). The bound is proved for abstract conductances `m ≤ 2` carried by cells that
  meet the root cell (`:310-317`). Not done: the identification of these conductances with those of the configuration,
  and the encoding of the condition as the LP `FiniteExpectation` on `GMSSpace` (`Theorem116Statement.lean:203`).
- Remaining content of `hTutteLP`. For the genuine law (whole-plane space-filling SLE on a γ-quantum cone) it is the
  stopped-curve comparison established in the proof of GMS21 Theorem 3.4, case 1. LP has the invariance principle of
  arXiv:1807.07515, Theorem 1.16 (`LatticeProb/Walk/ReflectedGMS/GMS/Theorem116.lean:98`), for a single start, under
  mass-transport, ergodicity modulo scaling, finite-expectation and connectedness hypotheses. For the shifted zero-cone
  configuration only the root-cell finite expectation above is formalized; not formalized are the other hypotheses for
  this configuration, the uniformity in the starting cell (arXiv:1807.07515, Theorem 3.10), the isotropy of the limiting
  covariance, GMS21 Lemmas 3.3 and 3.5, and the transfer from the zero cone to the γ-cone.
- The arbitrary model. In the counted forms `ν` is a parameter and `h1` only says that `𝒮` has the normalized law `ν`;
  `hTutteLP` is a property of `ν`. For a law `ν` other than the genuine one which is realized by valid environments, it
  is not known whether `hN4` holds, nor whether the clauses of `IsMatingOfTreesCoupling` force such a law to be the
  genuine one. `hN4` for such a law would follow from the genuine case if, with the Brownian contour shared, the curve
  were the image of the genuine curve under a fixed similarity of the plane (planar Brownian motion is preserved by
  similarities up to a time change, and `hN4` quantifies over all radii and tolerances). No valid law other than the
  genuine one is known; so `hTutteLP` is a premise and is not derived from `h1 h2 h10`.
- The two reductions compose: `closed_1_4_quantumConeScaling_coneDimension_markovLimit_noHN5_noHN8 ν h1 h2
  (gms21UniformStartInput_of_selectedLP_reference h1 h2 hTutteLP) h10 (hN9_of_bg20ChartField hC)` (and the same for
  Theorem 1.6) has the premises `h1 h2 hTutteLP h10 hC`.
- The two reductions compose in named declarations: `closed_1_4_quantumConeScaling_coneDimension_markovLimit_noHN5_noHN8_tutteLP_chartField`
  and `closed_1_6_..._tutteLP_chartField` (`CanonicalCountedFormsOfCoupling.lean:51`, `:70`), premises
  `h1 h2 hTutteLP h10 hC`, same conclusions.

### The model inputs `h1`, `h2` and the reference environments `h10` at the canonical model (2026-11-23)

Paths relative to `MatedCRT/FirstPass/Derived/`. DMS14 = Duplantier-Miller-Sheffield, arXiv:1409.7055.
- The counted forms keep a model `𝒮` and a law family `ν` as parameters. For an arbitrary model, `h10` is not a
  consequence of anything about laws (it fails for the model whose SLE predicate is `False`). At the canonical model
  `ProbeMi.canonicalSLEModel ν` (curve modulo increasing reparametrization, free Lebesgue-area representative) the
  premises `h1`, `h2` and `h10` follow from mating-of-trees couplings whose Lebesgue-parametrized curve has code law
  `ν (16/γ²)` (premise `hcpl`, the record `IsMatingOfTreesCoupling` of LP, sample space `ℝ`) and from the Liouville
  clock of the whole-plane GFF.
- `CanonicalInputsOfCoupling.lean`. `h1` (`hasNormalizedSLELaw_canonicalSLEModel_of_coupling`, `:186`): the
  Lebesgue-parametrized curve of a coupling visits the origin only at time `0` (`ae_eq_zero_of_igCurve_eq_zero_of_coupling`,
  `:71`), from the singleton fibre at a fixed time (LP `ae_fixedTime_singleton_fiber_of_coupling`, from the contour
  relation of the boundary-length Brownian motion and the only-merge clause, DMS14 Lemmas 8.8, 8.9 and 8.14); then
  `hasNormalizedSLELaw_canonicalSLEModel` (`CanonicalNormalizedLaw.lean:159`). `h2`
  (`sleModelClosureInput_canonicalSLEModel_of_coupling`, `:198`): scale invariance of the code law
  (`sleCodeScaleInvariant_of_coupling`, `:132`) from the law of `s⁻¹ ηL(s² ·)` (LP
  `IsMatingOfTreesCoupling.map_curveRescale_sq_of_igMapPositiveRadii`, from the imaginary-geometry clause `igMap`);
  the reparametrization and independence clauses hold for every canonical model. `h10` is
  `Sec1.hasReferenceEnvironments_canonical_of_coupling_wholePlane_fixedStart` (`CanonicalHasReferenceEnvironments.lean:78`)
  from `hcpl`, `hfix` and `hfixsm`. Counted forms `..._noHN5_noHN8_canonical_of_coupling` (`:300`, `:352`).
- `MatingOfTreesCouplingReal.lean`: a coupling on a standard Borel probability space gives one on `ℝ` with the same law
  of the Lebesgue-parametrized curve (`exists_isMatingOfTreesCoupling_real_of_standardBorel`, `:159`): transfer along a
  measurable embedding into `ℝ`, the law clauses by equality of laws and the almost sure clauses, including only-merge,
  pathwise (`isCouplingData_map_of_measurableEmbedding`, `:49`).
- `WholePlaneClockFixedStartOfLocalLimit.lean` (`Sec1.wholePlane_fixedStart_uniformCauchy_of_localLimit`, `:92`):
  `hfix` from the locally uniform limit of the dyadic clocks of the whole-plane GFF of `LatticeProb.Gauss` from every
  start, through the Gaussian representation of the normalized field (`MatedCRT.exists_normalizedGFF_coordinates`) and
  the almost sure agreement of two continuous versions of the circle averages (`Sec1.ae_forall_eq_of_continuousOn_of_ae_eq`,
  `WholePlaneClockStrictMonoOfOneStart.lean:84`).
- `WholePlaneClockStrictMonoOfOneStart.lean` (`Sec1.wholePlane_fixedStart_strictMono_of_oneStart`, `:282`): `hfixsm`
  from `hfix` and the one-start event (positive increments of the dyadic clocks over `[a, b]`, `0 < a < b` rational,
  from the origin; Berestycki 2015, arXiv:1301.3356, Theorem 1.2). The increments are events of the path after time
  `a`; they pass from the origin to almost every start (simple Markov property, and Lebesgue measure is absolutely
  continuous with respect to the heat kernel, `ae_start_of_ae_shift_start`, `:65`) and then to every start.
- `CanonicalCountedFormsOfCoupling.lean`. The one-start event for every `0 < γ < 2` at the insertion `0`
  (`gaussianClock_oneStart`, `:93`) is `HarmonicBalls.ae_forall_rat_ae_dyadicIncrementLiminf_pos_of_lt_two`
  (Harmonic-Balls-LQG, `LQGClockOneStartSubcritical.lean:520`). The locally uniform limit (`gaussianClock_localLimit`,
  `:107`) is `HarmonicBalls.ae_exists_locally_uniform_limit_clock_nonpositive` (`LQGClockExteriorClockConvergence.lean:213`)
  for `γ² < 2`; that theorem assumes `γ² < 2` (its half-disc part uses second moments of pair energies), so for
  `√2 ≤ γ < 2` it is the premise `hlocHigh` (`0 < γ`, `2 ≤ γ²`, `γ < 2`). Counted forms
  `closed_1_4/closed_1_6_quantumConeScaling_coneDimension_markovLimit_canonical_of_coupling_tutteLP_chartField`
  (`:144`, `:188`): premises `hcpl hlocHigh hTutteLP hC` (`hC : BG20ChartFieldInput (ProbeMi.canonicalSLEModel ν)`),
  conclusions at the canonical model.
- Build dependency. `CanonicalCountedFormsOfCoupling.lean` imports Harmonic-Balls-LQG modules
  (`LQGClockOneStartSubcritical`, `LQGClockExteriorClockConvergence`) through the path dependency
  `require «harmonic-balls-lqg» from "../Harmonic-Balls-LQG"` (`lakefile.lean:8`), which is not pinned. IDLA builds only
  next to Harmonic-Balls-LQG at revision 56785bbe or later (`CanonicalCountedFormsOfCouplingClock.lean` imports
  `LQGClockZeroInsertionConvergence`, added there).
- `CanonicalCountedFormsOfCouplingClock.lean`. The locally uniform limit holds for every `0 < γ < 2` at the insertion
  `0` (`HarmonicBalls.ae_exists_locally_uniform_limit_clock_zero`, `LQGClockZeroInsertionConvergence.lean:430`;
  `gaussianClock_localLimit_of_lt_two`, `:36`), and `hlocHigh` is
  `HarmonicBalls.forall_ae_exists_locally_uniform_limit_clock_zero_of_two_le_sq` (`:449` there). Counted forms
  `closed_1_4/closed_1_6_quantumConeScaling_coneDimension_canonical_of_coupling_tutteLP_chartField` (`:54`, `:79`):
  premises `hcpl hTutteLP hC` only, conclusions at the canonical model `ProbeMi.canonicalSLEModel ν`.
- `CanonicalReferenceEnvironmentsOfCoupling.lean` (2026-11-24). The fixed-start clock statements are theorems for every
  `0 < γ < 2`: `hfix` is `wholePlane_fixedStart_uniformCauchy` (`:51`) and `hfixsm` is
  `wholePlane_fixedStart_strictMono` (`:69`). Hence `h10` at the canonical model has the single premise `hcpl`
  (`hasReferenceEnvironments_canonicalSLEModel_of_coupling`, `:88`), and so do `h1`, `h2` and `h10` together
  (`canonicalSLEModel_inputs_of_coupling`, `:102`). From couplings on standard Borel probability spaces with no law
  prescribed for the curve, some family `ν` gives `h1`, `h2` and `h10` at the canonical model
  (`exists_canonical_inputs_of_coupling_standardBorel`, `:163`). The reference model of `SLEReferenceInput ν` and
  `SLEFrozenReferenceInput ν` is the canonical model (`exists_referenceModel_of_coupling`, `:119`;
  `sleReferenceInput_of_coupling`, `:132`; `sleFrozenReferenceInput_of_coupling`, `:146`).
- Remaining content. `hcpl`: the coupling of DMS14 Theorem 1.9 with the clauses of `IsMatingOfTreesCoupling` (sources in
  the record's comments). The clauses free of SLE are realized by LP (`exists_cone_ig_area_standardBorel`); the curves and
  the boundary-length pair are not constructed. `hTutteLP` and `hC` as in the sections on `hN4` and `hN9`. The clock
  statements (`hloc`, `hone`, `hlocHigh`) are theorems of Harmonic-Balls-LQG. Berestycki 2015, Section 2, treats the
  Dirichlet GFF in a domain with the Brownian motion stopped at its exit. The whole-plane form (every start, locally
  uniform in time, continuous limit) is proved in Harmonic-Balls-LQG (`LQGClockZeroInsertionConvergence.lean`) by
  splitting the clock into its half-disc and exterior parts; it is not a localization of Berestycki's proof.
  Departures: none from the printed arguments for `h1` and `h2` (they are properties of the coupling record). The
  one-start event is used in place of the strict monotonicity of the limit clock, which follows from it
  (`Sec1.strictMono_limitAfterPositiveTimes_of_pos_increments`, `WholePlaneClockStrictMonoOfOneStart.lean:104`).

### Theorems 1.4 and 1.6 in the assembly at the canonical model (2026-11-24)

- `MatedCRT/Assembly/Canonical.lean`: the structure `CanonicalHypotheses ν` has the three premises `hcpl`
  (`matingOfTreesCoupling`), `hTutteLP` (`tutteLP`) and `hC` (`chartField`) of the counted forms
  `closed_1_4/closed_1_6_quantumConeScaling_coneDimension_canonical_of_coupling_tutteLP_chartField`
  (`CanonicalCountedFormsOfCouplingClock.lean:54`, `:79`), with the same types. `convergenceOfIDLA_canonical` (`:64`)
  and `convergenceOfDivSandpile_canonical` (`:71`) apply those counted forms, so they have the same conclusions
  `ConvergenceOfIDLAStmt (ProbeMi.canonicalSLEModel ν)` and `ConvergenceOfDivSandpileStmt (ProbeMi.canonicalSLEModel ν)`.
  `MatedCRT/Audit/CanonicalAxioms.lean` prints the axioms of the four declarations.
- The forms `convergenceOfIDLA_conditional` and `convergenceOfDivSandpile_conditional` (`Assembly/Main.lean:363`,
  `:373`) from `MainHypotheses 𝒮` are unchanged; they hold for every model `𝒮`.
- `MatedCRT/Assembly/Remaining.lean`: twenty fields of `MainHypotheses 𝒮` are proved for every model `𝒮`
  (`harmonicBallStrictObstacleGap` (`harmonicBallStrictObstacleGapStep_holds`, Assembly/ProvedSteps.lean, from
  `firstPass_strictObstacleGap` and hypothesis-free inputs), `harmonicBallsDraftInputs` (the hypothesis-free `firstPass_1_1_derivedInputs43` and `closure_*_derivedInputs43` of
  Harmonic-Balls-LQG), `lqgMeasureProperties`, `wholePlaneLogLQGExistence` (`wholePlaneLogLQGExistenceStep_holds`), `coneRestriction`
  (`ConeRestriction.coneRestrictionStep_holds`, Proofs/Sec2/ConeRestriction.lean), `volumeGrowth`, `cellSizeEstimate`, `countingMeasureConvergence`, `greenPotentialHolder`,
  `degreeBound`, `quantumConeScaling`, `brownianOutwardExcursionAtExit`, `lbmPathFunctionalMeasurable`,
  `coneOriginNullMeasurable` (universal measurability of analytic sets, `prestonAnalyticUniversallyMeasurableStmt_holds`
  from Lattice-Probability), `coneMeanZeroRestriction`, `coneWholePlaneWeylComparison`, `wholePlaneLQGExistence`,
  `wholePlaneLQGCoordinateChange`, `wholePlaneUpperVolumeTail`, `greenFunctionCrudeBound`), `coneEnvironmentScaling` and
  `degreeMeasureConvergence` for every model with the SLE closure inputs, and `exitTimeUpperBound` from
  `greenKernelUpperBound`. `RemainingHypotheses 𝒮` has these closure inputs and the other 16 fields (17 in all);
  `RemainingHypotheses.toMainHypotheses` (`:123`) supplies the twenty-three, and `convergenceOfIDLA_of_remaining` (`:183`)
  and `convergenceOfDivSandpile_of_remaining` (`:189`) apply the two conditional forms.
- `MatedCRT/Assembly/Reference.lean`: `ReferenceInputs 𝒮 ν` has the law `ν`, the SLE closure inputs,
  `GMS21UniformStartInput 𝒮`, `HasReferenceEnvironments 𝒮` and `BG20ChartFieldInput 𝒮`; `ReferenceHypotheses 𝒮 ν` extends it
  with no further field. `ReferenceHypotheses.toRemainingHypotheses` proves all seventeen fields of
  `RemainingHypotheses 𝒮`, `sleModelClosure` from the closure inputs and, among the others, `randomWalkToLBM` (`randomWalkToLBMStmt_of_markovLimit_bg20ChartField`),
  `greenKernelUpperBound` and `greenKernelLowerBound` (`greenKernelUpperBoundStmt_of_reference`,
  `greenKernelLowerBoundStmt_of_reference` with `exists_matingRigidLEOn_full_derived`), `mepsScaling`
  (`mepsScalingInput_of_lower`, `mεCdf_lower_of_lemma69`, `exitTimeLowerTail_of_uniformStart`) 
  `discreteHolderContinuityCorrected` (`frozenDiscreteHolderContinuityCorrected_of_reference`),
  `integralConvergenceGreenFunction` (Lemma 3.4, `integralConvergenceGreenFunction_of_walk`: `S3S4c.firstPass_3_4` with
  `frozenLBMGreenOccupationRescaled_holds`) and `meanValueSurplusLower` (`meanValueSurplusLowerStep_of_meps`:
  `firstPass_5_3_step` with the first-hit property `fpFirstHitVisits_holds` and `coneScaleInvarianceCodedStmt_holds`),
  `dirichletInterior` and `dirichletBoundary` (`dirichletInteriorStep_of_draft`, `dirichletBoundaryStep_of_draft`,
  Proofs/Sec3/DiscreteDirichletProblem/StepsOfDraft.lean, from the Draft Lemma 3.5 `ReferenceInputs.discreteDirichletProblem`
  and the uniqueness `eqOn_closedBall_of_hasLaplacian` of the continuum Dirichlet problem), and
  `odometerMeasurableSelection` (`odometerMeasurableSelectionStep_of_prepared` from the prepared Lemma 4.6
  `ReferenceInputs.subsequentialConvergencePrepared`).
  `referenceInputs_canonical` (`:310`) supplies the law, the closure inputs, the reference environments and the
  uniform-start input at the canonical model from `CanonicalHypotheses ν`, and `mainHypotheses_canonical` (`:336`)
  gives `MainHypotheses (ProbeMi.canonicalSLEModel ν)` from `CanonicalHypotheses ν` alone.
  The functional step `coneHalfBallFamilyFunctional` of Lemma 2.5 holds with no hypothesis
  (`ConeFamilyFunctional.coneHalfBallFamilyFunctionalStep_holds`, Proofs/Sec2/ConeFamilyFunctional/Main.lean): `G` is
  the set of circle average processes whose values at the rational points have a vague limit measure with a strictly
  growing family of Lemma 2.4, and `Φ` decodes the family from the Borel local code of that measure on `B̄_1` (the
  Lusin-Souslin section of the graph of the vague limit, LimitMeasure.lean, and the decoder of the obstacle problem,
  Uniqueness.lean). On the canonical quantum cone of the values at rational points and the pairings
  (`isConeField_canon`) the existence of a strict family is a.s. the Borel strict-growth test (StrictTest.lean, from
  Lemma 2.4), and the null sets of the first projection from `DenseCircle × (TestFn → ℝ)` (Hull.lean: measurable sets
  depend on countably many coordinates, analytic sets are null-measurable) make `G` null-measurable.
  The locality step `coneHarmonicBallLocality` of Lemma 2.4 holds with no hypothesis
  (`coneHarmonicBallLocalityStep_holds`, Assembly/Reference.lean): the event of a stopped family of Lemma 2.4 has
  probability one for the quantum cone (Lemma 2.4) and for `h^ℂ - γ log |·|` (HB22 Theorem 1.1, the family stopped at
  `∂B_{1/2}`, `wholePlaneHalfBallFamilyStep_of_hb`), so the set of all restrictions to `B_1` has the property.
  The geometry and margin steps `stoppedInteriorGeometry`, `stoppedInteriorMeasurable` hold for every model
  (`StoppedGeometry.stoppedInteriorGeometryStep_holds`, Proofs/Sec5/StoppedInteriorGeometryProof.lean;
  `StoppedCode.stoppedInteriorMeasurableStep_holds`, Proofs/Sec5/StoppedClusterCode.lean), from the uniqueness in
  Theorem 2.3 (the harmonic balls are a Borel function of the area measure): the Lusin-Souslin decoder of the obstacle problem (`exists_decoder_disk`) applied to a
  field-measurable version of `μ_h` gives a `σ(h)`-measurable code of `w̄_t` in `C(B̄_ρ)`, whose cluster closure is a
  Borel random compact set and whose regularized cluster is `Λ_t` on `{t < T}`; the geometry step adds the cell-size
  estimate of Lemma 2.8 and a countable threshold in the code, positive by compactness and regularity.
  The pole step `stoppedSurplusPole` of Proposition 5.1 is `ReferenceInputs.stoppedSurplusPole`:
  `StoppedInterior.stoppedSurplusPole_of_steps` (Proofs/Sec5/StoppedPoleReduction.lean) joins the logarithmic bound
  at the pole `stoppedPoleLowerBound` (Proofs/Sec5/StoppedPoleBound.lean: Lemmas 2.16, 2.18 and the basic bound
  `w̃ ≥ -q`, on `{𝓜 ≤ n}`) to the annulus bound `stoppedSurplusAnnulus_of_gap` (the annulus half of
  `stoppedSurplusInterior_of_gap`) at the random index `⌈𝓜⌉`, with the logarithmic bound of Lemmas 2.16 and 2.18 at the pole.
  The layer step `stoppedLayerPotential` is `ReferenceInputs.stoppedLayerPotential` from the number of missing sites
  `ReferenceInputs.stoppedMissingSites` (`ε #(V^ε(Λ_t) \ Λ^ε_t) → 0` on `{t < T}`;
  `StoppedMissing.stoppedMissingSites_of_innerBound`, Proofs/Sec5/StoppedMissingSitesProof.lean, from Proposition 4.2,
  the null overlaps of the cells, the cell-size estimate and `μ_h(∂Λ_t) = 0`, the masses near `∂Λ_t` bounded by
  flagged half-open squares of side 1/(n+1), a measurable function of the field):
  `stoppedLayerPotential_of_missingSites` (Proofs/Sec5/StoppedLayerBound.lean) splits `ε ∑_{b ∈ S} g^ε_A(a, b)` by
  the distance to `a`: Lemma 2.15 and the count (5.41) below `ε^{β₂}`, Lemma 2.14 and the cell masses against
  `𝓜(B_{2r})` (Lemma 2.17) up to `r`, and `(C log(1/r) + C) ε #S` beyond. This avoids a bound on the square sum
  `ε ∑_b g^ε_A(a, b)²`; the step is stated on `{t < T}`, where it holds.
  `convergenceOfIDLA_of_referenceInputs` and `convergenceOfDivSandpile_of_referenceInputs` prove Theorems 1.4 and 1.6
  for every model from `ReferenceInputs 𝒮 ν` alone (`closed_1_4_quantumConeScaling_coneDimension`,
  `closed_1_6_quantumConeScaling_coneDimension` with `ReferenceInputs.randomWalkToLBM`).
- `MatedCRT/Assembly/Reference.lean`: `ReferenceInputs.certifiedReferenceModel` proves `CertifiedReferenceModel ν 𝒮`
  from `ReferenceInputs 𝒮 ν` (`CertifiedReferenceModelCore.of_runningMinTail_law_degree_derived` and
  `certifiedReferenceModel_of_core`), and `certifiedReferenceModel_canonical` at the canonical model from
  `CanonicalHypotheses ν`. `ReferenceInputs.oneSidedBoundaryContinuity` proves the input
  `FrozenOneSidedBoundaryContinuityFlooredUniform 𝒮` of row 3.6 (FROZEN-PROVENANCE row 83) from `ReferenceInputs 𝒮 ν`
  (`frozenOneSidedBoundaryContinuityFlooredUniform_of_reference`, FirstPass/Derived/OneSidedBoundaryOfReference.lean:147:
  the floor exponent is that of Lemma 3.11 in `pairEventsReal_of_coupling`, chosen before the radius; the
  deterministic (3.31) is `t15c_boundaryEstimate_of_lemma311Holds` of Lattice-Probability, with the connected
  complement of a bounded simply connected domain `isConnected_compl_of_simplyConnected`), and
  `ReferenceInputs.correctedHarmonicConvergence` gives row 3.6. `MatedCRT/Assembly/ProvedSteps.lean`:
  `frozenBG20GreenCrudeCanonical_holds` (BG20 Lemma
  5.6, canonical killing set, for every model) and `fpFirstHitVisits_holds`.
- `MatedCRT/Assembly/CanonicalResults.lean`: the counted forms of this ledger applied to
  `certifiedReferenceModel_canonical`, with `quantumConeScalingInput_derived`, `frozenBG20GreenCrudeCanonical_holds`
  and `fpFirstHitVisits_holds`: rows 2.19, 3.1 (`firstPass_3_1_faithful_derivedInputs`), 3.3, 3.4, 3.5, 3.7, 4.1, 4.2
  (`closed_4_2_lp_minimalInputs`), 4.6 (`firstPass_4_6_h35c_derivedInputs`, its DRAFT binders `h218`, `h28`, `h35c`,
  `h37` supplied by the certified model and rows 3.5, 3.7), 4.7, 4.8, 5.1, 5.2, 5.3, 6.1, 6.7-6.9 (`_minimalInputs`),
  6.10, 7.1 and 8.1 hold at `ProbeMi.canonicalSLEModel ν` from `CanonicalHypotheses ν` alone, and so does row 3.6
  (`correctedHarmonicConvergence_canonical`, with `oneSidedBoundaryContinuity_canonical`).
  `discreteDirichletProblem_canonical`: the Draft Lemma 3.5 there (`FirstPass35Bridge.discreteDirichletProblem_of_corrected`).
  With no hypothesis: `coneHarmonicBallsStmt_holds` (2.3), `coneHarmonicBallsUpToFixedTimeStmt_holds` (Draft 2.4, from
  `coneCanonicalHalfBallStep_holds` and `coneHalfBallClosureInsideStep_holds`, Assembly/ProvedSteps.lean),
  `coneScaleInvarianceUpToFixedTimeStmt_holds` (Draft 2.5), `coneScaleInvarianceStmt_holds` (2.6),
  `coneFamilyAEMeasurableStep_holds`, `annulusHit_holds` (6.5), `goodAnnulusPrevalence_holds` (6.4). The Section 2
  results are proved without the steps `coneHarmonicBallLocality` (now proved, `coneHarmonicBallLocalityStep_holds`) and
  `coneHalfBallFamilyFunctional` (now proved, `ConeFamilyFunctional.coneHalfBallFamilyFunctionalStep_holds`), and
  `MainHypotheses` (39 fields) has no field for strict growth. The step `ConeHarmonicBallStrictGrowthStep`
  (`cl Λ_s ⊆ Λ_t` for `s < t`; `MatedCRT/Steps/Sec2/ConeHarmonicBallsUpToFixedTime.lean:108`) remains a named step. It is
  unproved and OPEN: it is not known for the quantum-cone LQG measure, and it fails for some general obstacle measures. No
  theorem of `Assembly/Main.lean` or of the canonical route (`convergenceOfIDLA_canonical`, the results of
  `CanonicalResults.lean`, `convergenceOfIDLA_of_referenceInputs`) uses it. Only the step-form theorems of
  `Steps/Sec2/`, `Proofs/Measurability/`, `Proofs/Sec1/` and `Proofs/Sec2/` (for example `convergenceOfIDLA_of_coneSteps`) still take it as a hypothesis.
  Its docstring says it is expected from HB22. The global whole-plane form is Problem 4 of Bou-Rabee and Gwynne,
  arXiv:2208.11795 (see `GAPS-SEC2567A.md`); no equivalence with the cone-local step is claimed.
  `MatedCRT/Audit/MainAxioms.lean` prints the axioms of the declarations of the four files (75 lines).

### The premise `tutteLP` from the zero cone, and the past/future input of the chart forms (2026-11-25)

Paths relative to `MatedCRT/FirstPass/Derived/`. GMS21 = Gwynne-Miller-Sheffield, arXiv:1705.11161.
- `GMS21CanonicalTutteLP.lean`: `tutteLP_canonical_of_zeroConeAnnulusLPForm_localConfig` (:102) gives the field `tutteLP`
  of `CanonicalHypotheses ν`, and `convergenceOfIDLA_canonical_of_zeroCone` (:154),
  `convergenceOfDivSandpile_canonical_of_zeroCone` (:172) give Theorems 1.4 and 1.6 at `ProbeMi.canonicalSLEModel ν`,
  from four premises: `hcpl` (the couplings), `hZ : ZeroConeAnnulusLPForm D hγ` for every coupling
  (`GMS21ZeroConeAnnulusForm.lean:67`, GMS21 Lemma 3.5 on annuli for the phase-shifted zero cone), `h33 :
  CouplingLocalConfigUMAC D hγ` for every coupling (:69, GMS21 Lemma 3.3 for the local configurations near annuli) and
  `hchart : BG20ChartFieldInput`. The transfer from the zero cone to the `γ`-cone (GMS21 Theorem 3.4, case 1) is
  `tendsto_uniformStartSelectedLPData_of_zeroConeAnnulusLPForm` (`GMS21GammaConeAnnulusTransfer.lean:165`).
  `#print axioms convergenceOfIDLA_canonical_of_zeroCone`: propext, Classical.choice, Quot.sound.
- Cited input `DMSPastFutureIndependence` (`MatedCRT/External/DMSPastFutureIndependence.lean:82`; DMS14 Theorem 1.9,
  pp. 26-27, with the stationarity (1.9)), stated for the curve-decorated quantum surfaces of a mating-of-trees coupling;
  pending truth check of the formal form. `dms21PastFutureIndependence_of_external`
  (`DMSPastFutureIndependenceOfExternal.lean:224`) derives `DMS21PastFutureIndependence 𝒮` for every model from it with no
  other premise; its axioms: propext, Classical.choice, Quot.sound. It is the past/future premise of
  `bg20ChartIndependenceInputBG_of_dms21` (`WindowChartBGIndependence.lean:430`), whose three step premises (the field of
  the window chart on either decorated surface, the joint convergence of the windows, the discrete window law) are open.
- Open premises of this route: `hZ` and `h33` (for `tutteLP`), and `hchart` through the chart forms of BG20
  Lemmas 7.20 and 7.21.

### The premise `tutteLP` from Theorem 3.10 and the steps of GMS21 Lemmas 3.3 and 3.5 (2026-11-25)

Paths relative to `MatedCRT/FirstPass/Derived/`. Commit 3f846dba.
- `GMS21CanonicalTutteLPZeroCone.lean`: `tutteLP_canonical_of_theorem310_zeroConeSteps` gives the conclusion of
  `tutteLP_canonical_of_zeroConeAnnulusLPForm_localConfig` (the field `tutteLP` at `ProbeMi.canonicalSLEModel ν`) with
  `hZ` and `h33` discharged. Premises: `hcpl`; `h310 : GMSTheorem310` (arXiv:1807.07515 Theorem 3.10; LP P1);
  `h25 : GMSConditionTwoImpliesFive`; `hA1 : ∀ γ hγ, ZeroConeCircleAverageLemmaA1 γ hγ ∧ IGFieldDilationMixing γ hγ`
  (`ZeroConeLemmaA1PosProof.lean:335`, `:315`; GMS21 Lemma A.1 and Remark A.2 on general probability spaces); for every
  mating-of-trees coupling on `Ω = ℝ` (a standard Borel space): `hP31` = the measurability of the cone field,
  `ZeroConeSpatialAverageInvariance`, `ZeroConeQuantumCurveCovariance`, `ZeroConeCellWeightCode`
  (`ZeroConeConfigCovarianceProof.lean:116`, `:137`), `SpaceFillingSLESimilarityLaw`, `ZeroConeJointLemmaA1`
  (`ZeroConeCurveFactorProof.lean:47`), `ZeroConePhaseFactorStep`; `h35` = `ZeroConeConfigRealizable`,
  `ZeroConeConfigRotationInvariance`, `ZeroConeWeightedMeshScaling`, `ZeroConeWeightedUniformErrorMeasurability`
  (`GMS21ZeroConeAnnulusRepair.lean:124`, `:146`); `h1`-`h3` (the three inputs of GMS21 Lemma 3.3).
  The proved steps it uses: `zeroConeLemmaA1Pos` (398dadd4), `zeroConeConfigCovariance` (e2736e58),
  `zeroConeCurveFactorStep` (5b14bc1d), `zeroConeAnnulusLPForm_of_theorem310Form_code` (9f7d5e5d),
  `zeroConeAnnulusLPForm_of_theorem310_lemmaA1Pos` (this file).
  `#print axioms tutteLP_canonical_of_theorem310_zeroConeSteps`: propext, Classical.choice, Quot.sound (lb OK).
- Also proved: `zeroConePhaseFactorStep` (ac224adc, from `ZeroConeConfigCovariance` and `ZeroConePhasePeriods`) and
  `zeroConeWeightedMeshScaling_of_curveDilationLaw`, `zeroConeWeightedUniformErrorMeasurability_of_superlevelProjection`
  (33d1079c); a counted form using them is not yet stated.
- Sample spaces: the per-coupling premises are needed only for couplings on `ℝ` (the canonical model), which is a
  standard Borel space; steps proved only for standard Borel sample spaces therefore discharge them there, and
  Theorems 1.4 and 1.6 at the canonical model are unaffected.
- Cited input `DMSIntrinsicPastFutureIndependenceLaw ν` (`MatedCRT/External/DMSIntrinsicPastFutureIndependenceLaw.lean:51`,
  6db07a93; DMS14 Theorem 1.9 with the intrinsic decorations of Gwynne-Miller, arXiv:1701.05174, Definition 2.1, (2.6),
  §2.3.3), for the couplings whose Lebesgue-area curve has code law `ν (16/γ²)`.
  `bg20ChartIndependenceInputBG_of_dmsIntrinsicLaw` (`WindowChartBGIntrinsicIndependenceLaw.lean:238`) gives
  `BG20ChartIndependenceInputBG 𝒮` from it, `HasNormalizedSLELaw 𝒮 ν`, the two intrinsic window steps
  (`WindowChartBGIntrinsicIndependence.lean:168`, `:189`) and `JordanDomainExteriorRegularity`; its axioms: propext,
  Classical.choice, Quot.sound.

### The coordinate change of the area measure of the zero cone (2026-11-26)

Paths relative to `MatedCRT/FirstPass/Derived/`. Sheffield-Wang = arXiv:1605.06171.
- `ZeroConeAreaCoordinateChangeProof.lean`: `zeroConeAreaCoordinateChange (γ) (hγ : γ ∈ Ioo 0 2) :
  ZeroConeAreaCoordinateChange γ hγ` (:1331), with no hypothesis (Sheffield-Wang, Theorems 1.1, 1.2 and 1.4). For every
  `0 < γ < 2` there is a Borel map `M` from fields to measures on the plane such that, for the circle-average embedding
  of the `0`-quantum cone built from a whole-plane GFF and two standard Brownian motions, almost surely `M h` is the
  vague limit of the dyadic area approximations of `h`, and for all `C > 0` and `z` simultaneously `M` of the
  coordinate change `h(C · + z) + Q log C` is the image of `M h` by `w ↦ (w - z) / C`. The map is `areaMap γ` (:1198),
  the limit area measure on `goodSet γ` (:1182), the set of scale regular fields (`ScaleRegular`, :440: the mollified
  circle averages extend continuously to the closed scale `s = 0`) whose dyadic area approximations converge vaguely,
  and `0` elsewhere; `measurable_areaMap` (:1217) and `measurableSet_goodSet` (:1184) hold because scale regularity is a
  countable uniform continuity condition and the vague convergence a countable Cauchy condition on a determining
  family. The cone lies in the good set almost surely (`ae_coneField_mem_goodSet`, :1310): the whole-plane GFF part is
  scale regular by the Kolmogorov continuity theorem for its mollified circle-average process, and the radial parts are
  radial, continuous off `0` with a logarithmic singularity at `0`. The independence hypotheses of the statement are
  not used.
- It discharges the premise `hSW : ZeroConeAreaCoordinateChange γ hγ` (`ZeroConeQuantumCurveCovarianceProof.lean:489`) of
  `zeroConeQuantumCurveCovariance` (`ZeroConeQuantumCurveCovarianceProof.lean:509`), which gives
  `ZeroConeQuantumCurveCovariance D hγ` for every coupling `D` and every `0 < γ < 2`: the premise of that name of
  `tutteLP_canonical_of_theorem310_zeroConeSteps` (`GMS21CanonicalTutteLPZeroCone.lean:87`) is proved.
- `#print axioms MatedCRT.zeroConeAreaCoordinateChange` (`MatedCRT/Audit/DerivedCountedAxioms.lean`): the audit requires
  propext, Classical.choice, Quot.sound.

### Lemma A.4 of Gwynne-Miller-Sheffield at uniform roots of dyadic squares (2026-11-26)

Paths relative to `MatedCRT/FirstPass/Derived/`. GMS21 = Gwynne-Miller-Sheffield, arXiv:1705.11161.
- `ZeroConeLemmaA4Proof.lean`: `zeroConeLemmaA4 (γ) (hγ : γ ∈ Ioo 0 2) (hA4 : ZeroConeUniformRootLemmaA4 γ hγ) :
  ZeroConeLemmaA4 γ hγ` (:911). `ZeroConeLemmaA4` (`ZeroConeJointStepsProof.lean:728`) says that for the circle-average
  embedding `h` of the `0`-quantum cone there are an auxiliary probability space, measurable random constants `C_m > 0`
  and measurable points `z_m` such that `h(C_m · + z_m) + Q log C_m` has the law of `h` for every `m` and
  `P(|z_m| ≤ R) → 0` for every `R`. `ZeroConeUniformRootLemmaA4` (:882) is GMS21, (A.2) and Lemma A.4, for the largest
  square of an independent uniform dyadic system that contains `0` and has area mass at most `m`, with a point sampled
  uniformly from it, for every Borel area map that is almost surely the vague limit of the area approximations.
  The proof takes the area map `fieldArea γ` (:630), `rootGen` (:360), the generation of the capped square of the chain
  of dyadic squares at the origin, and the point `corner + side · (u₁ + i u₂)` of that square. The mass of a closed
  square is jointly measurable (`sqMass_eq`, :274); for almost every dyadic system the origin lies on no grid line and
  the square is the capped square (`rootGen_spec`, :499); the generation tends to infinity because every fixed square of
  the chain has finite mass, so the conditional probability that `z_m` lies in a fixed disc tends to `0`
  (`tendsto_nearMass`, :570), and `P(|z_m| ≤ R) → 0` follows by dominated convergence.
- It reduces the premise `hA4 : ZeroConeLemmaA4 γ hγ` of `zeroConeJointLemmaA1` (`ZeroConeJointStepsProof.lean:936`) to
  the literature input `ZeroConeUniformRootLemmaA4`, which remains open. `zeroConeJointLemmaA1` proves
  `ZeroConeJointLemmaA1 D hγ`, a conjunct of the premise `hP31` of `tutteLP_canonical_of_theorem310_zeroConeSteps`, from
  four premises: `hA1 : ZeroConeCircleAverageLemmaA1 γ hγ`, `hlaw : SpaceFillingSLESimilarityLaw D hγ`,
  `hmix : IGFieldDistantCentreMixing γ hγ` and `hA4`. Of these, `hmix` is proved with no hypothesis
  (`igFieldDistantCentreMixing`, `IGFieldDistantCentreMixingProof.lean:1060`), `hA4` reduces to
  `ZeroConeUniformRootLemmaA4` as above, and `hA1` and `hlaw` remain open; both also appear among the premises of
  `tutteLP_canonical_of_theorem310_zeroConeSteps` (in `hA1` and in `hP31`).
- `#print axioms MatedCRT.zeroConeLemmaA4` (`MatedCRT/Audit/DerivedCountedAxioms.lean`): the audit requires propext,
  Classical.choice, Quot.sound.

### The frozen window law comparison (2026-11-26)

Paths relative to `MatedCRT/FirstPass/Derived/`. BG20 = Berestycki-Gwynne (2020), arXiv:2003.10320.
- `BG20FrozenWindowLawComparisonProof.lean`: `bg20FrozenWindowLawComparison : BG20FrozenWindowLawComparison 𝒮` (:295;
  the statement is `WindowChartBGDiscreteLawIntrinsic.lean:547`), BG20, proof of Lemma 7.21. In a valid environment,
  for every sequence of cell sizes tending to `0`, every window `a < u < b` with retained times `p < a`, `b < q` and
  every bounded continuous path functional `g`, the integral of `g` against the frozen window law of the
  multiplicities of the map is close in probability to its integral against the chart law of the window for the
  interpolated walk law. Hypotheses: `hEnvS : ConeEnvironmentScalingStep 𝒮`, `hN4 : GMS21UniformStartInput 𝒮`,
  `hν : HasNormalizedSLELaw 𝒮 ν`, `href : HasReferenceEnvironments 𝒮`, `hU` (a set of paths of full measure for every
  correlated Brownian law on which mating-of-trees rigidity holds), `hN5a` (the time-change half of Lemma 7.4 of BG20),
  `hJF : WindowFrontierJordanInput 𝒮` and `hJ : JordanDomainExteriorRegularity`. Proof: by the subsequence criterion
  and tightness from the uniform-start invariance principle the pairs (curve, interpolated walk law) converge jointly
  in law along a subsequence (`tendsto_prob_abs_sub_of_jointLimit`, :63); the limiting paths cross the frontier of the
  window by the time-change half and the exterior regularity of Jordan domains; the extended continuous mapping theorem
  in probability then applies, with the bad environments of vanishing probability.
- It discharges the premise `hcmp : BG20FrozenWindowLawComparison 𝒮` of
  `bg20DiscreteWindowLawIntrinsicInput_of_cellSideIdentity` (`WindowChartBGDiscreteLawIntrinsic.lean:594`) under the
  hypotheses above; at the canonical model they are supplied in the section on the chart input below.
- `#print axioms MatedCRT.bg20FrozenWindowLawComparison` (`MatedCRT/Audit/DerivedCountedAxioms.lean`): the audit requires
  propext, Classical.choice, Quot.sound.

### The Brownian inputs of the cell-side identity (2026-11-26)

Paths relative to `MatedCRT/FirstPass/Derived/`.
- `MatingOfTreesCellSideInputsProof.lean`: the two inputs of `matingOfTreesCellSideIdentity_of_valid`
  (`MatingOfTreesCellSideIdentityValid.lean:49`) from two named statements of the literature.
  `PlanarBMNoTwoSidedConePoints` (:60): almost surely a two-sided standard planar Brownian motion has no time `t > 0`
  that is a two-sided cone point for a closed wedge of angle less than `π` (Le Gall, *Some properties of planar
  Brownian motion*, Saint-Flour XX (1990), Lecture Notes in Math. 1527, Chapter III, Theorem 3(i), p. 136).
  `CorrelatedBMTraversalTriplePointsNoContinuum` (:147): for almost every correlated Brownian pair there is a
  space-filling SLE traversal of the pair whose points visited three times contain no continuum of positive diameter
  (Duplantier-Miller-Sheffield, arXiv:1409.7055, Theorem 1.9 and Lemmas 8.8-8.15; Gwynne-Holden-Miller-Sun,
  arXiv:1510.04687, Theorem 1.1; Gwynne-Holden-Miller, arXiv:1512.01223, Corollary 6.5).
  - `correlatedBMNoCommonLocalMin (hLG : PlanarBMNoTwoSidedConePoints) : CorrelatedBMNoCommonLocalMin` (:74): for
    `0 < γ < 2` a `γ`-correlated two-sided Brownian pair almost surely has no time that is a local minimum of both
    coordinates. Whitening the pair at the time `-n` gives a standard planar Brownian motion, and nonnegative
    increments of both coordinates are increments in a closed wedge of angle `πγ²/4 < π`.
  - `validEnvTriplePointsNoContinuum (hA : CorrelatedBMTraversalTriplePointsNoContinuum) :
    ValidEnvTriplePointsNoContinuum 𝒮` (:202): in a valid environment, almost surely the points visited at least three
    times by the curve contain no continuum of positive diameter. Two Peanosphere curves of the same pair differ by a
    homeomorphism of the plane (`not_containsNondegenerateContinuum_curveTriplePoints_of_peanosphere`, :160, and
    `ae_forall_peanosphere_not_containsNondegenerateContinuum`, :188), which carries the triple points of one onto those
    of the other.
  - `matingOfTreesCellSideIdentity_of_literature (hLG) (hA) : MatingOfTreesCellSideIdentity 𝒮` (:218) for every model
    `𝒮`. It discharges the premise `hcell` of `bg20DiscreteWindowLawIntrinsicInput_of_cellSideIdentity`
    (`WindowChartBGDiscreteLawIntrinsic.lean:594`) from `hLG` and `hA`; `hLG` is proved in the section on cone points
    below.
- `#print axioms MatedCRT.correlatedBMNoCommonLocalMin`, `MatedCRT.validEnvTriplePointsNoContinuum` and
  `MatedCRT.matingOfTreesCellSideIdentity_of_literature` (`MatedCRT/Audit/DerivedCountedAxioms.lean`): the audit
  requires propext, Classical.choice, Quot.sound.

### The premise `tutteLP` from the quenched unit-scale convergence of the zero cone (2026-11-26)

Paths relative to `MatedCRT/FirstPass/Derived/`. GMS21 = Gwynne-Miller-Sheffield, arXiv:1705.11161; the Theorem 3.10
cited is that of arXiv:1807.07515.
- `GMS21CanonicalTutteLPQuenched.lean`: `tutteLP_canonical_of_theorem310_quenchedZeroCone_edgeCountCode` (:55) gives the
  field `tutteLP` of `CanonicalHypotheses ν` (for every `0 < γ < 2` a valid environment of the canonical model whose
  walk and Brownian motion stopped at their exits from `B_R(0)` are close in Lévy-Prokhorov distance from every
  selected start with probability tending to one), GMS21, proof of Theorem 3.4, case 1, and proof of Lemma 3.5.
  Premises: `hcpl`; `h310 : GMSTheorem310`; `hpoly : ZeroConePolygonalConfiguration
  D hγ` for every coupling on `ℝ` (`GMS21ZeroConeQuenchedPolygonal.lean:275`); `hcode : ZeroConeEdgeCountCode D hγ` for
  every coupling on `ℝ` (`GMS21ZeroConeAnnulusRepairProofs.lean:146`); and `h1 : ConeAnnulusAreaLawEquivalence γ`,
  `h3 : ConeConfigReconstruction γ` for `γ ∈ (0, 2)` (the first and third inputs of GMS21 Lemma 3.3). The form on
  annuli of Lemma 3.5 for the shifted zero-cone configuration follows from the quenched convergence of the unit-scale
  errors, which Theorem 3.10 gives on the law of the polygonal configuration, with the small-cell estimate
  `gmsSmallCellEstimate`; from the scaling law of the weighted cell data (`zeroConeCurveDilationLaw` and the
  dilation-invariant code of the edge counts); and from the measurability of the uniform errors
  (`weightedErrorSuperlevelBorelProjection`); Lemma 3.3 for the local configurations follows from its inputs, of which
  the offset density is proved (`coneOffsetDensity_of_bumpTilt`, `coneAreaBumpTilt`). It is an alternative to
  `tutteLP_canonical_of_theorem310_zeroConeSteps`, with the premises just listed in place of those of that form.
- `tutteLP_canonical_of_theorem310_quenchedZeroCone` (:99): the same, with `hcode` replaced by
  `hcone : CorrelatedBMNoCommonLocalMin` and `htriple : CorrelatedBMPeanosphereTriplePointsNoContinuum`
  (`ZeroConeEdgeCountCodeProof.lean:69`: for almost every correlated Brownian pair the points visited three times by
  every Peanosphere curve of the pair contain no continuum), through `zeroConeEdgeCountCode`
  (`ZeroConeEdgeCountCodeProof.lean:492`).
- `GMS21CanonicalTutteLPQuenchedLiterature.lean`: `tutteLP_canonical_of_theorem310_quenchedZeroCone_literature` (:49):
  the same, with `hcone` and `htriple` replaced by `hLG : PlanarBMNoTwoSidedConePoints` and
  `hA : CorrelatedBMTraversalTriplePointsNoContinuum` (previous section), through `correlatedBMNoCommonLocalMin` and
  `ae_forall_peanosphere_not_containsNondegenerateContinuum`. The premise `hLG` is proved in the section on cone points
  below.
- The measurable-space and Borel instances on the dilation curve space in `ZeroConeLemma35StepsProof.lean` have
  explicit names so that this module and the modules of `GMS21CanonicalTutteLPQuenched.lean` can be imported together.
- `#print axioms MatedCRT.tutteLP_canonical_of_theorem310_quenchedZeroCone_edgeCountCode`,
  `MatedCRT.tutteLP_canonical_of_theorem310_quenchedZeroCone` and
  `MatedCRT.tutteLP_canonical_of_theorem310_quenchedZeroCone_literature` (`MatedCRT/Audit/DerivedCountedAxioms.lean`): the
  audit requires propext, Classical.choice, Quot.sound.

### The chart input at the canonical model, and Theorems 1.4 and 1.6 from the steps of its proof (2026-11-26)

Paths relative to `MatedCRT/FirstPass/Derived/`.
- `CanonicalCountedFormsChartSteps.lean`: `bg20ChartFieldInput_canonical_of_chartSteps` (:78) gives
  `BG20ChartFieldInput (ProbeMi.canonicalSLEModel ν)`, the premise `hC` of the counted forms
  `closed_1_4/closed_1_6_quantumConeScaling_coneDimension_canonical_of_coupling_tutteLP_chartField`
  (`CanonicalCountedFormsOfCouplingClock.lean:54`, `:79`), from `hcpl`, `hTutteLP`, and the premises
  `hLQG : ∀ γ ∈ (0, 2), LQGMeasureChartStmt γ` (the coordinate change of the LQG measure),
  `hG : WindowFrontierJordanInput (ProbeMi.canonicalSLEModel ν)`, `hDMS : DMSIntrinsicPastFutureIndependenceLaw ν`,
  `hLG : PlanarBMNoTwoSidedConePoints`, `hA : CorrelatedBMTraversalTriplePointsNoContinuum` and
  `hB : BrownianBeurlingEstimate`. Steps: Lévy's conformal invariance of planar Brownian motion
  (`levyConformalChartStmt`) and the transported Revuz measure (`chartTransportRevuzStmt_of_levyConformalChart`) with
  `hLQG` give the coordinate change of Liouville Brownian motion
  (`chartFieldLBMLimitStmt_of_lqgMeasureChart_of_chartTransportRevuz`; Berestycki (2015), Theorem 1.3); the independence
  of the windows for the inverse charts, BG20 Lemma 7.21, comes from `hDMS` (Duplantier-Miller-Sheffield, Theorem 1.9)
  through `bg20ChartIndependenceInputBG_of_dmsIntrinsicLaw`, the intrinsic chart field step
  (`bg20WindowFieldIntrinsicInput_of_windowFrontierJordan`, with `hG`), the intrinsic discrete window law step from the
  cell-side identity (`matingOfTreesCellSideIdentity_of_literature`, with `hLG` and `hA`) and the frozen window law
  comparison (`bg20FrozenWindowLawComparison`), and the exterior regularity of Jordan domains
  (`jordanDomainExteriorRegularity`, with `hB`). At the canonical model the inputs of the frozen window law comparison
  are proved from the couplings and `hTutteLP`: the normalized law, the closure properties and the reference
  environments (from the Gaussian Liouville clocks), the uniform-start invariance principle, the scaling of the cone
  environments, mating-of-trees rigidity and the time-change half of BG20 Lemma 7.4 (`hN5a_of_exitClassLaws`, with the
  Brownian class laws of the limit).
- `closed_1_4_quantumConeScaling_coneDimension_canonical_of_coupling_tutteLP_chartSteps` (:150) and
  `closed_1_6_quantumConeScaling_coneDimension_canonical_of_coupling_tutteLP_chartSteps` (:179) conclude
  `ConvergenceOfIDLAStmt (ProbeMi.canonicalSLEModel ν)` and `ConvergenceOfDivSandpileStmt (ProbeMi.canonicalSLEModel ν)`
  from `hcpl`, `hTutteLP`, `hLQG` for `0 < γ < 2`, `hG`, `hDMS`, `hLG`, `hA` and `hB`. They replace the premise `hC`
  of the earlier forms by the six premises `hLQG`, `hG`, `hDMS`, `hLG`, `hA` and `hB`. In the sections below `hLG` and
  `hB` are proved (`planarBMNoTwoSidedConePoints`, `brownianBeurlingEstimate`), and `hG` is reduced to the named input
  `WindowFrontierJordanGenuineCurve` by `windowFrontierJordanInput_of_genuineCurve`.
- `#print axioms MatedCRT.FirstPass.Derived.bg20ChartFieldInput_canonical_of_chartSteps` and the two closed forms
  (`MatedCRT/Audit/CanonicalAxioms.lean`): their axioms: propext, Classical.choice, Quot.sound.

### The Jordan frontier of the windows from one curve per pair (2026-11-28)

Paths relative to `MatedCRT/FirstPass/Derived/`. BG20 = Berestycki-Gwynne (2020), arXiv:2003.10320.
- `WindowFrontierJordanGenuineCurve.lean`: the named input `WindowFrontierJordanGenuineCurve` (:49). For `0 < γ < 2`,
  fixed times `a < u < b` and almost every `γ`-correlated two-sided Brownian pair there is a continuous proper
  surjection `g : ℝ → ℂ` whose fibres are the classes of the equivalence relation generated by the direct
  identifications of the pair, with `g(u)` in the interior of `g([a, b])` and a Jordan curve as frontier of the
  component of that interior containing `g(u)`. The curve is the whole-plane space-filling SLE on the `γ`-quantum cone
  parametrized by area (Duplantier-Miller-Sheffield, arXiv:1409.7055, Theorem 1.9 and (1.8), p. 27, for the correlated
  pair for every `κ' > 4`; Gwynne-Holden-Miller-Sun, arXiv:1510.04687, Theorem 1.1, for `κ' > 8`; fibres: DMS Lemmas 8.9
  and 8.15, pp. 143-144, 148). The interior point is BG20, p. 62; the Jordan frontier is BG20, proof of Lemma 7.21,
  p. 64: for `κ' ≥ 8` the trace of `g([a, b])` has the topology of a closed disc (BG20, Section 2.2.2, p. 16), and for
  `4 < κ' < 8` the interiors of the past and future traces at a fixed time are chains of Jordan domains (Gwynne-Sung,
  Ann. Probab., p. 672, with the stationarity (1.9) of DMS) and a component of the intersection of two Jordan domains
  is a Jordan domain (Kerékjártó, in the form of Bonino, Proc. Amer. Math. Soc., Section 3, before Proposition 3.1).
- `WindowFrontierJordanTransfer.lean`: `windowFrontierJordanInput_of_genuineCurve (hJ : WindowFrontierJordanGenuineCurve)
  (𝒮) : WindowFrontierJordanInput 𝒮` (:61), for every model `𝒮` (`WindowFrontierJordanInput`,
  `WindowInverseChartJointLimit.lean:49`: in a valid environment, for fixed times `a < u < b`, almost surely the
  frontier of the window domain of the curve is a Jordan curve). In a valid environment the curve is almost surely a
  Peanosphere curve of its boundary-length pair, the curve of `hJ` for that pair is another one, and the homeomorphism
  of the plane between them (`LatticeProb.Peanosphere.exists_homeomorph`) carries the window component and its frontier
  (`image_frontier_windowComponent`, :45, and `isJordanCurve_image_homeomorph`, :37). It discharges the premise `hG` of
  `bg20ChartFieldInput_canonical_of_chartSteps` and `hJF` of `bg20FrozenWindowLawComparison`, from
  `WindowFrontierJordanGenuineCurve`.
- `#print axioms MatedCRT.windowFrontierJordanInput_of_genuineCurve` (`MatedCRT/Audit/DerivedCountedAxioms.lean`): the
  audit requires propext, Classical.choice, Quot.sound.

### Planar Brownian motion has no two-sided cone points of angle less than `π` (2026-11-28)

Paths relative to `MatedCRT/FirstPass/Derived/PlanarBMConePoints/`.
- `NoConePoints.lean`: `noTwoSidedConePoints (hμ : IsCorrelatedBM2 (√2) μ)` (:69), Le Gall, *Some properties of planar
  Brownian motion*, Saint-Flour XX (1990), Lecture Notes in Math. 1527, Chapter III, Theorem 3(i), p. 136: for the law
  `μ` of a two-sided standard planar Brownian motion `w`, almost surely there are no time `t > 0`, closed wedge
  `{v | 0 ≤ ⟪a, v⟫, 0 ≤ ⟪b, v⟫}` with linearly independent inward normals `a`, `b` (angle less than `π`) and `ε ∈ (0, t)`
  with `w s - w t` in the wedge for all `s ∈ [t - ε, t + ε]`. The proof reduces to one symmetric wedge of rational
  angle: every such wedge lies, after a rotation by a rational angle, in the closed wedge of a rational angle `θ < π`
  around the positive first axis (`WedgeCover.lean:104`); the rotated path is again a two-sided standard planar
  Brownian motion (`Rotation.lean:101`); and for one such wedge, one radius `2/(j+1)` and one time interval `[-K, K]`
  the cone points form a null event (`FixedWedge.lean:342`, by the modulus of continuity of Brownian motion and the
  independence of the forward and backward increments at the left ends of cells of length `1/n`). Countably many
  null events cover all cone points.
- `Holds.lean`: `planarBMNoTwoSidedConePoints : PlanarBMNoTwoSidedConePoints` (:23), with no hypothesis, so the named
  input of the cell-side identity (`MatingOfTreesCellSideInputsProof.lean:60`) holds; `correlatedBMNoCommonLocalMin_holds :
  CorrelatedBMNoCommonLocalMin` (:28); and `matingOfTreesCellSideIdentity_of_triplePoints (hA :
  CorrelatedBMTraversalTriplePointsNoContinuum) : MatingOfTreesCellSideIdentity 𝒮` (:33), the cell-side identity from the
  statement on the triple points alone. These discharge the premise `hLG` of
  `matingOfTreesCellSideIdentity_of_literature`, of `tutteLP_canonical_of_theorem310_quenchedZeroCone_literature`, of
  `bg20ChartFieldInput_canonical_of_chartSteps` and of the two closed forms `..._chartSteps`, and the premise `hcone` of
  `tutteLP_canonical_of_theorem310_quenchedZeroCone`.
- `#print axioms MatedCRT.PlanarBMConePoints.noTwoSidedConePoints`, `MatedCRT.planarBMNoTwoSidedConePoints`,
  `MatedCRT.correlatedBMNoCommonLocalMin_holds` and `MatedCRT.matingOfTreesCellSideIdentity_of_triplePoints`
  (`MatedCRT/Audit/DerivedCountedAxioms.lean`): their axioms: propext, Classical.choice, Quot.sound.

### The Beurling estimate for planar Brownian motion (2026-11-27)

Paths relative to `MatedCRT/FirstPass/Derived/`.
- `BrownianBeurling/BrownianBeurlingEstimateProof.lean`: `MatedCRT.BrownianBeurling.brownianBeurlingEstimate :
  BrownianBeurlingEstimate` (:127), with no hypothesis (Lawler, *Conformally Invariant Processes in the Plane*, AMS 2005,
  Theorem 3.76; Lawler-Limic, arXiv:math/0403309, Section 1). `BrownianBeurlingEstimate`
  (`JordanDomainExteriorRegularityProof.lean:56`): there is `C ≥ 0` such that for every curve `γ` from `w = γ 0` to a
  point at distance at least `R` from `w`, planar Brownian motion started at `y` with `|y - w| < R` leaves `B(w, R)`
  before hitting `γ` with probability at most `C (|y - w| / R)^{1/2}`. The proof applies the analytic Beurling estimate
  for harmonic majorants of Lattice-Probability (`QuantumZipper.Thm18Asm.LWFar.beurlingHarmStmt_holds`, by Carleman's
  method) to the probability of leaving a disc before hitting the closed `δ`-thickening of the trace of `γ`, and lets
  the thickening tend to `0`. That probability (`avoidanceProb`, `BrownianBeurling/AvoidanceProbability.lean:26`) has
  the mean value property on circles whose closed disc avoids the compact set
  (`circleAverage_avoidanceProb`, `BrownianBeurling/AvoidanceMeanValue.lean:133`, by the strong Markov property at the
  exit of the disc); a bounded measurable function with the circle mean value property is harmonic
  (`harmonicOnNhd_of_forall_circleAverage_eq`, `BrownianBeurling/MeanValueHarmonic.lean:197`); and it tends to `0` at a
  point of the boundary of the thickening that has an exterior disc (`exists_avoidanceProb_le_of_exterior_disc`,
  `BrownianBeurling/ThickeningBarrier.lean:124`).
- It discharges the premise `hB : BrownianBeurlingEstimate` of `jordanDomainExteriorRegularity`
  (`JordanDomainExteriorRegularityProof.lean:208`), of `bg20WindowJointConvergenceInput_proved` (:215) and of
  `bg20ChartFieldInput_canonical_of_chartSteps` and the two closed forms `..._chartSteps`.
- `#print axioms MatedCRT.BrownianBeurling.brownianBeurlingEstimate` (`MatedCRT/Audit/DerivedCountedAxioms.lean`): the
  audit requires propext, Classical.choice, Quot.sound.

### The cell-side identity from the triple points of Peanosphere curves (2026-11-27)

Paths relative to `MatedCRT/FirstPass/Derived/PeanosphereTriplePoints/`.
- `CellSideOfPeanosphere.lean`: `validEnvTriplePointsNoContinuum_of_peanosphere (hT :
  GMS310Transfer.CorrelatedBMPeanosphereTriplePointsNoContinuum) : ValidEnvTriplePointsNoContinuum 𝒮` (:31) and
  `matingOfTreesCellSideIdentity_of_peanosphere (hLG : PlanarBMNoTwoSidedConePoints) (hT) :
  MatingOfTreesCellSideIdentity 𝒮` (:45). They replace `CorrelatedBMTraversalTriplePointsNoContinuum` by the statement
  `CorrelatedBMPeanosphereTriplePointsNoContinuum` (`ZeroConeEdgeCountCodeProof.lean:69`) in the inputs of the cell-side
  identity: the proofs of `validEnvTriplePointsNoContinuum` and `matingOfTreesCellSideIdentity_of_literature` use the
  traversal statement only through the transfer to every Peanosphere curve of the pair. The same statement `hT` is the
  premise `htriple` of `tutteLP_canonical_of_theorem310_quenchedZeroCone`.
- `ContinuumCover.lean`: `not_containsNondegenerateContinuum_of_subset_biUnion` (:55): a subset of the plane covered by
  countably many compact totally disconnected sets contains no continuum of positive diameter (by Baire's theorem on
  the continuum, one member of the cover contains a relatively open part of it, and a clopen neighbourhood in that
  member cuts out a proper clopen subset of the continuum). With `isTotallyDisconnected_of_interior_eq_empty` (:26: a
  subset of the line with empty interior is totally disconnected) and `isTotallyDisconnected_image_of_injOn` (:42: a
  continuous injective image of a compact totally disconnected subset of the line is totally disconnected), it is a
  step of the proof of `CorrelatedBMPeanosphereTriplePointsNoContinuum` (`PeanosphereTriplePointsProof.lean`), which
  holds with no hypothesis by `correlatedBMPeanosphereTriplePointsNoContinuum_holds`
  (`PeanosphereTriplePointsHolds.lean:24`; section on the triple points of the Peanosphere curves below).
- `#print axioms MatedCRT.validEnvTriplePointsNoContinuum_of_peanosphere`,
  `MatedCRT.matingOfTreesCellSideIdentity_of_peanosphere` and
  `MatedCRT.PeanosphereTriplePoints.not_containsNondegenerateContinuum_of_subset_biUnion`
  (`MatedCRT/Audit/DerivedCountedAxioms.lean`): their axioms: propext, Classical.choice, Quot.sound.

### Lemmas 5.4, 7.2 and 7.4 at the canonical model (2026-11-28)

Paths relative to `MatedCRT/Assembly/`.
- `CanonicalWrappers.lean`: `lLowerBound_canonical (ν) (H : CanonicalHypotheses ν) : LLowerBoundStmt
  (ProbeMi.canonicalSLEModel ν)` (:32), Lemma 5.4, from `closed_5_4_clean` with `certifiedReferenceModel_canonical`
  and the canonical crude Green bound of Berestycki–Gwynne, Lemma 5.6 (`frozenBG20GreenCrudeCanonical_holds`);
  `massBoundOdometerAboveScale_canonical (ν) (H)` (:40), Lemma 7.2 in its corrected form above the scale, from
  `closed_7_2`; `crudeUpperBound_canonical (ν)` (:48), Lemma 7.4 with no hypothesis, from `closed_4_4` and the degree
  bound, which hold for every model.
- `#print axioms` of the three (`MatedCRT/Audit/CanonicalAxioms.lean`): the audit requires propext,
  Classical.choice, Quot.sound.

### The local negative regularity of the zero-boundary Gaussian free field on a disc (2026-11-28)

Paths relative to `MatedCRT/FirstPass/Derived/`.
- `LQGMeasureChartInputs.lean`: the statement `ZeroBoundaryGFFLocalRegularity`: almost surely, for every `α < 0` and
  every compact `K` in the disc, the pairings of the zero-boundary GFF with `t⁻² η((· − x)/t)`, `x ∈ K`, `0 < t ≤ t₀`,
  `η` smooth with `|η|, ‖Dη‖ ≤ 1` and support in the unit disc, are at most `C t^α` (De Nitti–Schweiger,
  arXiv:2301.13781v4, Proposition 2.1, in its test-function form). `LQGMeasureChartSmooth.lean` holds the smooth
  approximations of the LQG measure on a disc that the coordinate change of the LQG measure uses.
- `GFFLocalRegularity/Main.lean`: `zeroBoundaryGFFLocalRegularity : ZeroBoundaryGFFLocalRegularity` with no
  hypothesis. For `1 < q < 2` the pairing extends to a bounded map `L^q(D) → L²(P)` with centred Gaussian values
  (`LpExtension.lean`, from the variance formula, Hölder's inequality and the Sobolev inequality, Gilbarg–Trudinger,
  Theorem 7.10, in `DualBound.lean`); Green's representation formula with the gradient of the Newton kernel
  (`NewtonGradient.lean`, Gilbarg–Trudinger, (2.17)) writes the pairing as the integral of a Gaussian field against
  the gradient of the test function (`IdentityFixed.lean`, `IdentityAll.lean`); the field has increments of variance
  at most `C |x − x'|^{2(2/q − 1)}` and so a version that is Hölder on compacts of every exponent below `2/q − 1`
  (`HolderVersion.lean`, the Kolmogorov–Chentsov theorem); and the integral of the gradient of a test function
  vanishes (`RescaledTest.lean`).
- It discharges the hypothesis `hR : ZeroBoundaryGFFLocalRegularity` of the coordinate change of the LQG measure.
- `#print axioms MatedCRT.GFFLocalRegularity.zeroBoundaryGFFLocalRegularity` (`MatedCRT/Audit/DerivedCountedAxioms.lean`):
  propext, Classical.choice, Quot.sound.

### The area measures of the two quantum cones on a bounded annulus (2026-11-28)

Paths relative to `MatedCRT/FirstPass/Derived/`. GMS21 = Gwynne–Miller–Sheffield, arXiv:1705.11161.
- `ConeAnnulusAreaLawEquivalenceHolds.lean`: `coneAnnulusAreaLawEquivalence (γ) : ConeAnnulusAreaLawEquivalence γ`
  (:30) with no hypothesis (the statement is `GMS21Lemma33Cone.lean`): for `0 < γ < 2` and a curve independent of the
  cone data, the laws of `(e, μ_γ|{δ < |z| < M})` and `(e, μ_0|{δ < |z| < M})` for the `γ`-quantum cone and the
  `0`-quantum cone are mutually absolutely continuous for every `0 < δ < M` (GMS21 §2.3.1 and the local absolute
  continuity in the proof of Theorem 3.4, case 1). It is `coneAnnulusAreaLawEquivalence_of_steps` with its four steps
  proved: the locality of the area measure (`ConeAnnulusAreaLawEquivalenceLocal*.lean`, through a law-independent
  measurable decoder of the cut-off dyadic area approximations), the inner radial paths (Brownian motions with
  drifts `γ` and `0` on a bounded time interval, the Cameron–Martin theorem), the outer radial windows (the Markov
  property at a fixed time, the probability `1 - e^{-2 c δ}` that Brownian motion with drift `c > 0` stays above `-δ`,
  and the Cameron–Martin theorem on `[0, N]`) and the law of the lateral part.
- It discharges the premise `h1 : ∀ γ ∈ Ioo 0 2, ConeAnnulusAreaLawEquivalence γ` of
  `tutteLP_canonical_of_theorem310_quenchedZeroCone` and of its `_literature` form.
- `#print axioms MatedCRT.coneAnnulusAreaLawEquivalence` (`MatedCRT/Audit/DerivedCountedAxioms.lean`): the audit
  requires propext, Classical.choice, Quot.sound.

### Theorem 3.10 of Gwynne–Miller–Sheffield (2026-11-28)

Paths relative to `MatedCRT/FirstPass/Derived/`.
- `GMS21Theorem310Bridge.lean`: `gmsTheorem310 : GMSTheorem310` with no hypothesis (arXiv:1807.07515, Theorem 3.10,
  the invariance principle uniform in the starting point). It is `ReflectedGMS.GMS.theorem3_10` of Lattice-Probability
  (`LatticeProb/Walk/ReflectedGMS/GMS/Theorem310.lean:413`, in the pinned version d6a62a31 of the `idla/phase2`
  line); `GMSTheorem310` (`GMS21Theorem310Form.lean:113`) copies its statement file `Theorem310Statement.lean`, which
  is unchanged there, so the two statements agree by unfolding. This discharges the premise `h310` of
  `tutteLP_canonical_of_theorem310_zeroConeSteps`, `tutteLP_canonical_of_theorem310_quenchedZeroCone`,
  `tutteLP_canonical_of_theorem310_quenchedZeroCone_literature` and of the zero-cone annulus forms that take it.
- `#print axioms MatedCRT.gmsTheorem310` (`MatedCRT/Audit/DerivedCountedAxioms.lean`): propext, Classical.choice,
  Quot.sound.

### The coordinate change of the LQG measure for all inverse charts (2026-11-28)

Paths relative to `MatedCRT/FirstPass/Derived/`. SW = Sheffield–Wang, arXiv:1605.06171v2.
- `LQGMeasureChartMain.lean`: `lqgMeasureChartStmt_of_envelope (hE : SheffieldWangEnvelope) (γ) (h0 : 0 < γ)
  (h2 : γ < 2) : LQGMeasureChartStmt γ` (:40) and `lqgMeasureChartStmt_of_inputs (hE) (hR :
  ZeroBoundaryGFFLocalRegularity)` (:32). `LQGMeasureChartStmt γ` (`ChartFieldLBM.lean`) is the coordinate change of
  the LQG measure simultaneously for all inverse charts: a Borel map `M` from fields on the unit disc to measures such
  that in every valid environment, almost surely, for all bounded open sets `U` and inverse charts `ψ` of `U`, `M` of
  the chart field `h ∘ φ + Q log |φ'|` is the image under `ψ` of `μ_h` restricted to `U`. The disc step,
  the simultaneous fixed-scale coordinate change on a disc (the conclusion of SW Theorem 1.4), is
  `sheffieldWangDiscConformal_of_inputs` (`LQGMeasureChartSheffieldWang.lean:46`); the global step patches the
  disc statements by the Markov property of the field on discs, a finite partition of unity and the rooting of the
  cone at `0`.
- `SheffieldWangEnvelope` (`LQGMeasureChartInputs.lean`) is the one printed input: SW Theorem 1.1 and the envelope
  statement at the end of the proof of Theorem 1.2 (pp. 10–11). The regularity input `hR` is proved
  (`MatedCRT.GFFLocalRegularity.zeroBoundaryGFFLocalRegularity`), which gives the `_envelope` form.
- It reduces the premise `hLQG : ∀ γ, 0 < γ → γ < 2 → LQGMeasureChartStmt γ` of the canonical counted forms of
  Theorems 1.4 and 1.6 to `SheffieldWangEnvelope`.
- `#print axioms MatedCRT.lqgMeasureChartStmt_of_envelope` (`MatedCRT/Audit/DerivedCountedAxioms.lean`): the audit
  requires propext, Classical.choice, Quot.sound.

### The triple points of the Peanosphere curves of the correlated Brownian pair (2026-11-28)

Paths relative to `MatedCRT/FirstPass/Derived/PeanosphereTriplePoints/`.
- `PeanosphereTriplePointsHolds.lean`: `correlatedBMPeanosphereTriplePointsNoContinuum_holds :
  GMS310Transfer.CorrelatedBMPeanosphereTriplePointsNoContinuum` (:24) with no hypothesis: for almost every
  `γ`-correlated Brownian pair, `0 < γ < 2`, the points visited at least three times by any Peanosphere curve of the
  pair contain no continuum of positive diameter. It follows from Shimura's theorem for the pair in both orders
  (`correlatedBMPeanosphereTriplePointsNoContinuum_of_shimuraSteps`), whose four steps are proved: the localization
  (`shimuraLocalization_holds`), the summation (`shimuraSummation_holds`), the bound for a cell
  (`shimuraCellBounds_holds`) and the occupation of a later cell (`shimuraOccupancy_holds`); the departures of these
  steps from the written argument are stated in the module docstrings of `ShimuraLemmaTwoProof.lean` and
  `ShimuraOccupancyProof.lean`.
- It discharges the hypothesis `hT` of `validEnvTriplePointsNoContinuum_of_peanosphere` and
  `matingOfTreesCellSideIdentity_of_peanosphere` (`CellSideOfPeanosphere.lean`), so that with
  `planarBMNoTwoSidedConePoints` the cell-side identity holds for every space-filling SLE model.
- `#print axioms MatedCRT.PeanosphereTriplePoints.correlatedBMPeanosphereTriplePointsNoContinuum_holds`
  (`MatedCRT/Audit/DerivedCountedAxioms.lean`): their axioms: propext, Classical.choice, Quot.sound.

### Theorems 1.4 and 1.6 at the canonical model with the Brownian inputs proved (2026-11-28)

Paths relative to `MatedCRT/FirstPass/Derived/`.
- `CanonicalCountedFormsBrownianInputs.lean`: `closed_1_4_quantumConeScaling_coneDimension_canonical_of_coupling_tutteLP_genuineCurve`
  and `closed_1_6_..._genuineCurve` conclude `ConvergenceOfIDLAStmt` and `ConvergenceOfDivSandpileStmt` at
  `ProbeMi.canonicalSLEModel ν` from `hcpl`, `hTutteLP`, `hLQG`, `hJ : WindowFrontierJordanGenuineCurve`,
  `hDMS : DMSIntrinsicPastFutureIndependenceLaw ν` and `hA : CorrelatedBMTraversalTriplePointsNoContinuum`. They are the
  `_chartSteps` forms with the window geometry `hG` from `windowFrontierJordanInput_of_genuineCurve hJ`, the cone points
  `hLG` from `planarBMNoTwoSidedConePoints` and the Beurling estimate `hB` from `brownianBeurlingEstimate`.
- `#print axioms` of the two forms (`MatedCRT/Audit/CanonicalAxioms.lean`): the audit requires propext,
  Classical.choice, Quot.sound.

### Theorems 1.4 and 1.6 at the canonical model from five premises (2026-11-28)

Paths relative to `MatedCRT/FirstPass/Derived/`.
- `CanonicalCountedFormsEnvelopePolygonal.lean`: `closed_1_4_quantumConeScaling_coneDimension_canonical_of_coupling_envelope_polygonal`
  (:54) and `closed_1_6_..._envelope_polygonal` (:80) conclude `ConvergenceOfIDLAStmt` and `ConvergenceOfDivSandpileStmt` at
  `ProbeMi.canonicalSLEModel ν` from `hcpl` (the mating-of-trees couplings), `hpoly` (`ZeroConePolygonalConfiguration`
  for every coupling), `hE : SheffieldWangEnvelope`, `hJ : WindowFrontierJordanGenuineCurve` and
  `hDMS : DMSIntrinsicPastFutureIndependenceLaw ν`. The other inputs are proved: Theorem 3.10 (`gmsTheorem310`), the cone
  points (`planarBMNoTwoSidedConePoints`), the triple points of the Peanosphere curves
  (`PeanosphereTriplePoints.correlatedBMPeanosphereTriplePointsNoContinuum_holds`), the annulus area laws
  (`coneAnnulusAreaLawEquivalence`), the configuration reconstruction (`coneConfigReconstruction_of_peanosphereTriplePoints`),
  the coordinate change of the LQG measure from `hE` (`lqgMeasureChartStmt_of_envelope`), the window geometry from `hJ`
  (`windowFrontierJordanInput_of_genuineCurve`), the cell-side identity (`matingOfTreesCellSideIdentity_of_peanosphere`) and
  the Beurling estimate (`MatedCRT.BrownianBeurling.brownianBeurlingEstimate`).
- `CanonicalCountedFormsChartSteps.lean`: `bg20ChartFieldInput_canonical_of_chartSteps_cellSide`, the chart input with the
  cell-side identity as a premise; `bg20ChartFieldInput_canonical_of_chartSteps` is derived from it (statement unchanged).
- `#print axioms` of the two forms (`MatedCRT/Audit/CanonicalAxioms.lean`): their axioms: propext, Classical.choice,
  Quot.sound.

### Theorems 1.4 and 1.6 at the canonical model from three premises (2026-11-29)

Paths relative to `MatedCRT/FirstPass/Derived/`.
- `CanonicalCountedFormsCouplingJordan.lean`: `closed_1_4_quantumConeScaling_coneDimension_canonical_of_coupling_jordan_pastFuture`
  (:43) and `closed_1_6_..._jordan_pastFuture` (:58) conclude `ConvergenceOfIDLAStmt` and `ConvergenceOfDivSandpileStmt` at
  `ProbeMi.canonicalSLEModel ν` from `hcpl` (the mating-of-trees couplings), `hJ : WindowFrontierJordanGenuineCurve` and
  `hDMS : DMSIntrinsicPastFutureIndependenceLaw ν`, all of package P1. They are the `_envelope_polygonal` forms with
  `hpoly` and `hE` proved.
- `hpoly`: `ZeroConePolygonalConfigurationHolds.lean`: `ZeroConePolygonal.zeroConePolygonalConfiguration_of_lemmaA4Law
  (D) (hγ) (hLaw : ZeroConeUniformRootLemmaA4Law γ hγ) : ZeroConePolygonalConfiguration D hγ`, from
  `zeroConePolygonalConfiguration_of_inputs` with the phase periods `zeroConePolygonalPhasePeriods_of_lemmaA4Law`
  (`ZeroConePolygonalPhasePeriodsHolds.lean`; the `ZeroConePolygonalPhase*.lean` files), and the law clause of
  Gwynne–Miller–Sheffield (arXiv:1705.11161), Lemma A.4, `zeroConeUniformRootLemmaA4Law_holds`
  (`ZeroConeLemmaA4LawFinal.lean`; the `ZeroConeLemmaA4Law*.lean` files), with no hypothesis.
- `hE`: `SheffieldWangEnvelopeHolds.lean`: `sheffieldWangEnvelope_holds : SheffieldWangEnvelope`, with no hypothesis
  (Sheffield–Wang (2016), proof of Theorem 1.2, pp. 10-11), from the whole-plane statement
  `SheffieldWang.wholePlaneWindowLimits_holds` and the transfer to the disc
  `SheffieldWang.sheffieldWangEnvelope_of_windowLimits` (the `SheffieldWang*.lean` files). Four files adapted, in whole
  or in part, from Leonardo Bonanno's lean-formalizations carry credit headers (`SheffieldWangConstants.lean`,
  `SheffieldWangConstantsPos.lean`, `SheffieldWangDoob.lean`, `SheffieldWangPathLaw.lean`).
- `#print axioms` of the two forms (`MatedCRT/Audit/CanonicalAxioms.lean`) and of `sheffieldWangEnvelope_holds`,
  `zeroConeUniformRootLemmaA4Law_holds` and `ZeroConePolygonal.zeroConePolygonalConfiguration_of_lemmaA4Law`
  (`MatedCRT/Audit/DerivedCountedAxioms.lean`): the audit requires propext, Classical.choice, Quot.sound.

### The canonical hypotheses from three premises and the main hypotheses without three steps (2026-11-29)

Paths relative to `MatedCRT/FirstPass/Derived/`.
- `CanonicalHypothesesOfCouplingJordan.lean`: `canonicalHypotheses_of_coupling_jordan_pastFuture` (:40) concludes
  `CanonicalHypotheses ν` from `hcpl` (the mating-of-trees couplings), `hJ : WindowFrontierJordanGenuineCurve` and
  `hDMS : DMSIntrinsicPastFutureIndependenceLaw ν`, the premises of the `_jordan_pastFuture` forms of Theorems 1.4 and 1.6.
  The field `tutteLP` comes from `tutteLP_canonical_of_theorem310_quenchedZeroCone` with
  `ZeroConePolygonal.zeroConePolygonalConfiguration_holds`, and the chart field from
  `bg20ChartFieldInput_canonical_of_chartSteps_cellSide` with `sheffieldWangEnvelope_holds` (through
  `lqgMeasureChartStmt_of_envelope`). So every result that takes `CanonicalHypotheses ν` holds from the same three premises.
- `ZeroConePolygonalConfigurationOfCoupling.lean`: `ZeroConePolygonal.zeroConePolygonalConfiguration_holds` (:32) gives
  `ZeroConePolygonalConfiguration D hγ` for every mating-of-trees coupling `D` and every `γ ∈ (0, 2)`, from
  `zeroConePolygonalConfiguration_of_lemmaA4Law` and `zeroConeUniformRootLemmaA4Law_holds`, with no further hypothesis.
- `MatedCRT/Assembly/Hypotheses.lean` and `Remaining.lean`: `MainHypotheses` has 39 fields (it had 42) and
  `RemainingHypotheses` has 17 (it had 20). The three fields removed are the strict growth of the cone harmonic balls and two
  odometer steps. `OpenStepHypotheses` is gone, and `ReferenceHypotheses` extends `ReferenceInputs` with no field.
  Lemma 4.6 in `Assembly/Main.lean` is `subsequentialConvergencePrepared` (the prepared corrected form).
- `#print axioms` of `canonicalHypotheses_of_coupling_jordan_pastFuture` (`MatedCRT/Audit/CanonicalAxioms.lean:41`) and of
  `ZeroConePolygonal.zeroConePolygonalConfiguration_holds` (`MatedCRT/Audit/DerivedCountedAxioms.lean:133`): the audit requires
  propext, Classical.choice, Quot.sound. The CI audit has 283 reports.

### Theorems 1.4 and 1.6 from the interior interval input (2026-12-04)

Paths relative to `MatedCRT/FirstPass/Derived/`. The departure from the frozen statements is recorded in
FROZEN-PROVENANCE.md; the entries above that name `hJ : WindowFrontierJordanGenuineCurve` for the two main theorems and for
`canonicalHypotheses_of_coupling_jordan_pastFuture` describe the state before this date.
- `WindowInteriorIntervalInput.lean`: the approved input `WindowInteriorIntervalInput 𝒮` (with `InteriorMeshCode`,
  `interiorWindowTimes`, `interiorWindowMark`, `interiorWindowGood`, `interiorIntervalObs`, `InteriorWindowOnHalf`).
- `InteriorInterval*.lean`: the open chart of a window marked at two interior visits, its Borel and re-embedding
  invariant chart field (`InteriorIntervalMarkedField.lean`), the subdisc chart and its field
  (`InteriorIntervalSubdiskChart.lean`), the kernel identity of the chart Liouville Brownian law on the subdisc
  (`InteriorIntervalSubdiskKernel.lean`), the median-ratio decoder of the time-change constant from the exit-time law of
  the subdisc (`InteriorIntervalSubdiskDecoder.lean`), the comparison in probability of the recorded exit law with the grid
  exit law of the interpolated walk (`InteriorIntervalExitLawComparison*.lean`), the joint convergence of the subdisc
  coordinates of two windows (`InteriorIntervalSubdiskJoint.lean`), their independence on the joint limit
  (`InteriorIntervalSubdiskIndependence.lean`), and `bg20LocalSpeedRecoveryInput_canonical_of_interval`
  (`InteriorIntervalCanonicalBridge.lean`): `BG20LocalSpeedRecoveryInput (ProbeMi.canonicalSLEModel ν)` from `hcpl`, `hI`
  and `hDMS`.
- `CanonicalCountedFormsLocalSpeed.lean`: `tutteLP_canonical_of_coupling` and the counted forms through
  `BG20LocalSpeedRecoveryInput` (`hN9_of_bg20LocalSpeedRecovery` in place of `hN9_of_bg20ChartField`).
- `CanonicalCountedFormsCouplingJordan.lean`: the two main theorems take `hI` in place of `hJ`.
- `CanonicalHypothesesOfCouplingJordan.lean`, `MatedCRT/Assembly/Canonical.lean`, `MatedCRT/Assembly/Reference.lean`,
  `GMS21CanonicalHypothesesOfZeroCone.lean` and the comparator pair: the third field or binder is the local speed recovery.
- `#print axioms` of the two main theorems (`MatedCRT/Audit/CanonicalAxioms.lean`) and of the bridge, of
  `tutteLP_canonical_of_coupling` and of the six new counted forms (`MatedCRT/Audit/DerivedCountedAxioms.lean`): the audit
  requires propext, Classical.choice, Quot.sound. The CI audit has 294 reports.
