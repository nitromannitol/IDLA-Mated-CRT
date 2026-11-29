import MatedCRT.FirstPass.Derived.ZeroConePolygonalCovariance
import MatedCRT.FirstPass.Derived.ZeroConePolygonalQuarterTurnBase
import MatedCRT.FirstPass.Derived.ZeroConeConfigCovarianceProof
import MatedCRT.FirstPass.Derived.ZeroConePolygonalEdgeCode

/-!
# Covariance of the polygonal construction under positive similarities

The polygonal cell configuration of a unit-mesh datum `w = (η, m)` (`polygonalConfig`) is built from choices that
commute with the positive similarities `S x = s (x − u)`, `s > 0`, of the plane: the Voronoi tiles, their vertices
and shared pieces are carried by `S`, the dyadic levels and the exponents of the core scales are unchanged, the core
scales, the scale function and its minima on the time cells are multiplied by `s`, and the weights are unchanged, so
the owners of the tiles are unchanged. This is the covariance of the construction under the coordinate changes used
for the law of the polygonal configuration in the proof of Lemma 3.5 of Gwynne–Miller–Sheffield (arXiv:1705.11161v5,
p. 26), together with the coordinate change of the curve and its cells in the proof of Proposition 3.1 there
(pp. 22-23, (3.2)).

* `image_tile_psim`, `image_tileVertices_psim`, `image_shared_psim`: the tiles, their vertices and shared pieces.
* `coreIndex_psim`, `coreScale_psim`, `scaleFun_psim`, `weight_psim`, `dyadicSites_psim`: the choices of the
  construction.
* `PolygonalInput.mapSim`, `PolygonalInput.cellConfig_mapSim`: the image of a polygonal input; its GMS configuration
  is the similarity image `C (H − z)` of the GMS configuration.
* `simDatum`, `unitMeshValid_mapSim_iff`, `isSimilar_polygonalConfig_simDatum`: for a datum carried by `S`, validity
  is preserved and the polygonal configuration is the similarity image of the polygonal configuration (`IsSimilar`).
* `isSimilar_polygonalConfig_curveCode`: for the polygonal configuration `curveConfig H₀ q` of a curve `q` with the
  frontier-side multiplicities read off the curve (arXiv:1705.11161v5, §2.5 and Proposition 2.2, pp. 20-21), the
  configuration of the curve `t ↦ C⁻¹ (q(t + k) − z)` is `C⁻¹ (H − z)` for `H` the configuration of `q`, for every
  integer `k`.
-/

set_option autoImplicit false

open MeasureTheory Set Metric Filter Topology Relation
open scoped Pointwise

noncomputable section

namespace MatedCRT.ZeroConePolygonal

open ReflectedGMS ReflectedGMS.GMS

/-! ## The positive similarity `x ↦ s (x − u)` -/

/-- The positive similarity `x ↦ s (x − u)` as an affine map of the plane. -/
def psimAffine (s : ℝ) (u : Plane) : Plane →ᵃ[ℝ] Plane where
  toFun x := s • (x - u)
  linear := s • LinearMap.id
  map_vadd' p v := by
    simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_apply]
    rw [add_sub_assoc, smul_add]

/-- A bijective affine map of the plane carries the extreme points of a set to those of its image. -/
theorem image_extremePoints_of_bijective (f : Plane →ᵃ[ℝ] Plane) (hf : Function.Bijective f) (A : Set Plane) :
    f '' A.extremePoints ℝ = (f '' A).extremePoints ℝ := by
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [mem_extremePoints] at ha ⊢
    refine ⟨mem_image_of_mem f ha.1, ?_⟩
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hseg
    rw [← image_openSegment ℝ f, hf.1.mem_set_image] at hseg
    obtain ⟨h1, h2⟩ := ha.2 x₁ hx₁ x₂ hx₂ hseg
    exact ⟨congrArg f h1, congrArg f h2⟩
  · intro hb
    rw [mem_extremePoints] at hb
    obtain ⟨⟨a, ha, rfl⟩, hext⟩ := hb
    refine ⟨a, ?_, rfl⟩
    rw [mem_extremePoints]
    refine ⟨ha, fun x₁ hx₁ x₂ hx₂ hseg => ?_⟩
    have h := hext (f x₁) (mem_image_of_mem f hx₁) (f x₂) (mem_image_of_mem f hx₂)
      (by rw [← image_openSegment ℝ f]; exact mem_image_of_mem f hseg)
    exact ⟨hf.1 h.1, hf.1 h.2⟩

theorem isometry_sub_plane (u : Plane) : Isometry fun x : Plane => x - u :=
  Isometry.of_dist_eq fun x y => dist_sub_right x y u

theorem infDist_sub_plane (u x : Plane) (A : Set Plane) :
    infDist (x - u) ((fun y => y - u) '' A) = infDist x A :=
  Metric.infDist_image (isometry_sub_plane u)

theorem volume_image_sub_plane (u : Plane) (A : Set Plane) : volume ((fun x => x - u) '' A) = volume A := by
  have h : (fun x => x - u) '' A = (fun x => u + x) ⁻¹' A := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      show u + (y - u) ∈ A
      rwa [add_sub_cancel]
    · intro hx
      exact ⟨u + x, hx, add_sub_cancel_left u x⟩
  rw [h]
  exact measure_preimage_add volume u A

section Psim

variable {s : ℝ} {u : Plane} (hs : 0 < s)

local notation "ψ" => positiveSimilarityHomeomorph s u hs

theorem psim_apply (x : Plane) : ψ x = s • (x - u) := rfl

theorem dist_psim (x y : Plane) : dist (ψ x) (ψ y) = s * dist x y := by
  rw [psim_apply, psim_apply, dist_smul₀, dist_sub_right, Real.norm_of_nonneg hs.le]

theorem image_psim (A : Set Plane) : ψ '' A = s • ((fun x => x - u) '' A) :=
  (Set.image_image (fun x : Plane => s • x) (fun x => x - u) A).symm.trans Set.image_smul

theorem diam_image_psim (A : Set Plane) : diam (ψ '' A) = s * diam A := by
  rw [image_psim, diam_smul₀, (isometry_sub_plane u).diam_image, Real.norm_of_nonneg hs.le]

theorem infDist_psim (x : Plane) (A : Set Plane) : infDist (ψ x) (ψ '' A) = s * infDist x A := by
  rw [image_psim, psim_apply, infDist_smul₀ hs.ne', infDist_sub_plane, Real.norm_of_nonneg hs.le]

theorem volume_image_psim (A : Set Plane) : volume (ψ '' A) = ENNReal.ofReal (s ^ 2) * volume A := by
  rw [image_psim, Measure.addHaar_smul, volume_image_sub_plane, finrank_euclideanSpace_fin,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ s ^ 2)]

theorem image_segment_psim (a b : Plane) : ψ '' segment ℝ a b = segment ℝ (ψ a) (ψ b) :=
  image_segment ℝ (psimAffine s u) a b

theorem image_extremePoints_psim (A : Set Plane) : ψ '' A.extremePoints ℝ = (ψ '' A).extremePoints ℝ :=
  image_extremePoints_of_bijective (psimAffine s u) (positiveSimilarityHomeomorph s u hs).bijective A

/-! ### Tiles -/

/-- **A positive similarity carries the Voronoi tiles.** -/
theorem image_tile_psim (V : Set Plane) (p : Plane) : ψ '' tile V p = tile (ψ '' V) (ψ p) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ _ ⟨q, hq, rfl⟩
    rw [dist_psim hs, dist_psim hs]
    exact mul_le_mul_of_nonneg_left (hx q hq) hs.le
  · intro hy
    refine ⟨(positiveSimilarityHomeomorph s u hs).symm y, fun q hq => ?_,
      (positiveSimilarityHomeomorph s u hs).apply_symm_apply y⟩
    have h := hy (ψ q) (mem_image_of_mem _ hq)
    rw [← (positiveSimilarityHomeomorph s u hs).apply_symm_apply y, dist_psim hs, dist_psim hs] at h
    exact le_of_mul_le_mul_left h hs

theorem image_tileVertices_psim (V : Set Plane) (p : Plane) :
    ψ '' tileVertices V p = tileVertices (ψ '' V) (ψ p) := by
  rw [tileVertices, tileVertices, ← image_tile_psim hs]
  exact image_extremePoints_psim hs (tile V p)

/-- **A positive similarity carries the shared pieces of the tiles.** -/
theorem image_shared_psim (V : Set Plane) (p : Plane) : ψ '' shared V p = shared (ψ '' V) (ψ p) := by
  rw [shared, shared, image_union, image_iUnion₂, ← image_tileVertices_psim hs, biUnion_image,
    ← image_tile_psim hs]
  congr 1
  · exact (positiveSimilarityHomeomorph s u hs).image_frontier (tile V p)
  · exact iUnion₂_congr fun v _ => image_segment_psim hs p v

/-! ### The old cells -/

theorem otherCells_psim (K : ℤ → Set Plane) (j : ℤ) :
    otherCells (fun i => ψ '' K i) j = ψ '' otherCells K j := by
  rw [otherCells, otherCells, image_iUnion₂]

theorem coreSet_psim (K : ℤ → Set Plane) (j : ℤ) (δ : ℝ) :
    coreSet (fun i => ψ '' K i) j (s * δ) = ψ '' coreSet K j δ := by
  ext y
  obtain ⟨x, rfl⟩ := (positiveSimilarityHomeomorph s u hs).surjective y
  rw [(positiveSimilarityHomeomorph s u hs).injective.mem_set_image]
  show ψ x ∈ ψ '' K j ∧ s * δ < infDist (ψ x) (otherCells (fun i => ψ '' K i) j) ↔
    x ∈ K j ∧ δ < infDist x (otherCells K j)
  rw [(positiveSimilarityHomeomorph s u hs).injective.mem_set_image, otherCells_psim hs, infDist_psim hs,
    mul_lt_mul_iff_right₀ hs]

/-- **The exponents of the core scales are unchanged by a positive similarity.** -/
theorem coreIndex_psim (K : ℤ → Set Plane) (j : ℤ) : coreIndex (fun i => ψ '' K i) j = coreIndex K j := by
  have hc0 : ENNReal.ofReal (s ^ 2) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hct : ENNReal.ofReal (s ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  unfold coreIndex
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq]
  rw [diam_image_psim hs, mul_div_assoc, coreSet_psim hs, volume_image_psim hs, volume_image_psim hs,
    mul_div_assoc, ENNReal.mul_le_mul_iff_right hc0 hct]

/-- **The core scales are multiplied by `s`.** -/
theorem coreScale_psim (K : ℤ → Set Plane) (j : ℤ) : coreScale (fun i => ψ '' K i) j = s * coreScale K j := by
  simp only [coreScale, diam_image_psim hs, coreIndex_psim hs]
  rw [mul_div_assoc]

/-- **The scale function is multiplied by `s`**: `r_{S K}(z) = s r_K(S⁻¹ z)`. -/
theorem scaleFun_psim (K : ℤ → Set Plane) (m : ℤ → ℤ → ℕ) (z : Plane) :
    scaleFun (fun i => ψ '' K i) m z = s * scaleFun K m ((positiveSimilarityHomeomorph s u hs).symm z) := by
  simp only [scaleFun, coreScale_psim hs]
  rw [Real.mul_iInf_of_nonneg hs.le]
  refine iInf_congr fun j => ?_
  have h : infDist z (ψ '' K j) = s * infDist ((positiveSimilarityHomeomorph s u hs).symm z) (K j) := by
    conv_lhs => rw [← (positiveSimilarityHomeomorph s u hs).apply_symm_apply z]
    exact infDist_psim hs _ _
  rw [h, mul_add]

/-- **The weights are unchanged by a positive similarity.** -/
theorem weight_psim (K : ℤ → Set Plane) (m : ℤ → ℤ → ℕ) : weight (fun i => ψ '' K i) m = weight K m := by
  funext j
  have hs2 : (0 : ℝ) ≤ s ^ 2 := by positivity
  simp only [weight, diam_image_psim hs, volume_image_psim hs, ENNReal.toReal_mul, ENNReal.toReal_ofReal hs2]
  rw [mul_pow, mul_div_mul_left _ _ (by positivity : s ^ 2 ≠ 0)]

/-! ### The dyadic sites -/

theorem timeCell_psim (q : ℝ → Plane) (j : ℤ) : timeCell (fun t => ψ (q t)) j = ψ '' timeCell q j := by
  rw [timeCell, timeCell, image_image]

theorem scaleMin_psim (q : ℝ → Plane) (r : Plane → ℝ) (j : ℤ) :
    scaleMin (fun t => ψ (q t)) (fun z => s * r ((positiveSimilarityHomeomorph s u hs).symm z)) j =
      s * scaleMin q r j := by
  rw [scaleMin, scaleMin, timeCell_psim hs, image_image]
  simp only [Homeomorph.symm_apply_apply]
  rw [show (fun x => s * r x) '' timeCell q j = s • (r '' timeCell q j) from
    (Set.image_image (fun x : ℝ => s • x) r (timeCell q j)).symm.trans Set.image_smul]
  rw [Real.sInf_smul_of_nonneg hs.le, smul_eq_mul]

theorem diam_image_comp_psim (q : ℝ → Plane) (S : Set ℝ) :
    diam ((fun t => ψ (q t)) '' S) = s * diam (q '' S) := by
  rw [← image_image (positiveSimilarityHomeomorph s u hs) q S, diam_image_psim hs]

theorem dyadicFine_psim (q : ℝ → Plane) (r : Plane → ℝ) (j : ℤ) (n : ℕ) :
    DyadicFine (fun t => ψ (q t)) (fun z => s * r ((positiveSimilarityHomeomorph s u hs).symm z)) j n =
      DyadicFine q r j n := by
  simp only [DyadicFine, diam_image_comp_psim hs, scaleMin_psim hs, mul_div_assoc, mul_le_mul_iff_right₀ hs]

theorem dyadicLevel_psim (q : ℝ → Plane) (r : Plane → ℝ) (j : ℤ) :
    dyadicLevel (fun t => ψ (q t)) (fun z => s * r ((positiveSimilarityHomeomorph s u hs).symm z)) j =
      dyadicLevel q r j := by
  simp only [dyadicLevel, dyadicFine_psim hs]

theorem cellSites_psim (q : ℝ → Plane) (r : Plane → ℝ) (j : ℤ) :
    cellSites (fun t => ψ (q t)) (fun z => s * r ((positiveSimilarityHomeomorph s u hs).symm z)) j =
      ψ '' cellSites q r j := by
  rw [cellSites, cellSites, dyadicLevel_psim hs, image_image]

/-- **A positive similarity carries the dyadic sites of a curve.** -/
theorem dyadicSites_psim (q : ℝ → Plane) (r : Plane → ℝ) :
    dyadicSites (fun t => ψ (q t)) (fun z => s * r ((positiveSimilarityHomeomorph s u hs).symm z)) =
      ψ '' dyadicSites q r := by
  rw [dyadicSites, dyadicSites, image_iUnion]
  exact iUnion_congr fun j => cellSites_psim hs q r j

end Psim

/-! ## The polygonal input under a positive similarity -/

namespace PolygonalInput

/-- **The image of a polygonal input under the positive similarity `S x = s (x − u)`**: old cells, vertices and sites
carried by `S`, the scale function `s r(S⁻¹ ·)`, the same counts and weights. -/
def mapSim (s : ℝ) (u : Plane) (hs : 0 < s) (I : PolygonalInput) : PolygonalInput where
  K j := positiveSimilarityHomeomorph s u hs '' I.K j
  m := I.m
  v j := positiveSimilarityHomeomorph s u hs (I.v j)
  V := positiveSimilarityHomeomorph s u hs '' I.V
  r z := s * I.r ((positiveSimilarityHomeomorph s u hs).symm z)
  e := I.e

variable {s : ℝ} {u : Plane} (hs : 0 < s) (I : PolygonalInput)

local notation "ψ" => positiveSimilarityHomeomorph s u hs

theorem labels_mapSim (p : Plane) : (I.mapSim s u hs).labels (ψ p) = I.labels p := by
  ext j
  show (ψ '' I.K j ∩ tile (ψ '' I.V) (ψ p)).Nonempty ↔ (I.K j ∩ tile I.V p).Nonempty
  rw [← image_tile_psim hs, ← image_inter (positiveSimilarityHomeomorph s u hs).injective, image_nonempty]

theorem isOwner_mapSim (p : Plane) : (I.mapSim s u hs).IsOwner (ψ p) = I.IsOwner p := by
  funext j
  show (j ∈ (I.mapSim s u hs).labels (ψ p) ∧
      ∀ i ∈ (I.mapSim s u hs).labels (ψ p), toLex (I.e j, j) ≤ toLex (I.e i, i)) =
    (j ∈ I.labels p ∧ ∀ i ∈ I.labels p, toLex (I.e j, j) ≤ toLex (I.e i, i))
  rw [labels_mapSim]

/-- **The owner of a tile is unchanged by a positive similarity.** -/
theorem owner_mapSim (p : Plane) : (I.mapSim s u hs).owner (ψ p) = I.owner p := by
  rw [owner, owner, isOwner_mapSim]

theorem piece_mapSim (p : Plane) (j : ℤ) : (I.mapSim s u hs).piece (ψ p) j = ψ '' I.piece p j := by
  unfold piece
  rw [owner_mapSim]
  split_ifs
  · exact (image_tile_psim hs I.V p).symm
  · exact (image_shared_psim hs I.V p).symm

theorem sitesOf_mapSim (j : ℤ) : (I.mapSim s u hs).sitesOf j = ψ '' I.sitesOf j := by
  ext y
  obtain ⟨x, rfl⟩ := (positiveSimilarityHomeomorph s u hs).surjective y
  rw [(positiveSimilarityHomeomorph s u hs).injective.mem_set_image]
  show ψ x ∈ ψ '' I.V ∧ j ∈ (I.mapSim s u hs).labels (ψ x) ↔ x ∈ I.V ∧ j ∈ I.labels x
  rw [(positiveSimilarityHomeomorph s u hs).injective.mem_set_image, labels_mapSim]

/-- **A positive similarity carries the polygonal cells.** -/
theorem cell_mapSim (j : ℤ) : (I.mapSim s u hs).cell j = ψ '' I.cell j := by
  rw [cell, cell, sitesOf_mapSim, biUnion_image, image_iUnion₂]
  exact iUnion₂_congr fun p _ => piece_mapSim hs I p j

variable {hs I}

theorem cellNC_mapSim (hI : I.IsValid) (hI' : (I.mapSim s u hs).IsValid) (j : ℤ) :
    (I.mapSim s u hs).cellNC j = transformCell s u hs (I.cellNC j) := by
  apply SetLike.coe_injective
  rw [hI'.coe_cellNC, coe_transformCell, hI.coe_cellNC, cell_mapSim]
  rfl

/-- **The GMS configuration of the image input is the similarity image `s (H − u)` of the GMS configuration.** -/
theorem cellConfig_mapSim (hI : I.IsValid) (hI' : (I.mapSim s u hs).IsValid) :
    (I.mapSim s u hs).cellConfig = I.cellConfig.similarity s u hs := by
  have hnc := cellNC_mapSim hI hI'
  have htc : ∀ L : Cell, transformCell s u hs L = CellConfig.mapCell (positiveSimilarityHomeomorph s u hs) L :=
    fun _ => rfl
  have hmem : ∀ L : Cell, L ∈ range (I.mapSim s u hs).cellNC ↔
      CellConfig.mapCell (positiveSimilarityHomeomorph s u hs).symm L ∈ range I.cellNC := by
    intro L
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j, by rw [hnc, htc, CellConfig.mapCell_symm_mapCell]⟩
    · rintro ⟨j, hj⟩
      exact ⟨j, by rw [hnc, hj, htc, CellConfig.mapCell_mapCell_symm]⟩
  refine cellConfig_eq_of ?_ ?_
  · show range (I.mapSim s u hs).cellNC = transformCell s u hs '' range I.cellNC
    rw [← range_comp]
    exact congrArg range (funext hnc)
  · funext K K'
    show (I.mapSim s u hs).cellConfig.c K K' =
      I.cellConfig.c (CellConfig.mapCell (positiveSimilarityHomeomorph s u hs).symm K)
        (CellConfig.mapCell (positiveSimilarityHomeomorph s u hs).symm K')
    by_cases h : K ∈ range (I.mapSim s u hs).cellNC ∧ K' ∈ range (I.mapSim s u hs).cellNC
    · obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := h
      rw [hI'.cellConfig_c, hnc, hnc, htc, htc,
        CellConfig.mapCell_symm_mapCell, CellConfig.mapCell_symm_mapCell, hI.cellConfig_c]
      rfl
    · have h' : ¬ (CellConfig.mapCell (positiveSimilarityHomeomorph s u hs).symm K ∈ range I.cellNC ∧
          CellConfig.mapCell (positiveSimilarityHomeomorph s u hs).symm K' ∈ range I.cellNC) := by
        rwa [← hmem, ← hmem]
      rw [cellConfig_c_of_not_mem h, cellConfig_c_of_not_mem h']

end PolygonalInput

/-! ## The datum under a positive similarity -/

section SimDatum

/-- **The image of a unit-mesh datum under the positive similarity `S x = s (x − u)`**: the curve is carried by `S`
in the complex coordinate and the edge counts are unchanged. -/
def simDatum (s : ℝ) (u : Plane) (hs : 0 < s) (w : C(ℝ, ℂ) × (ℤ → ℤ → ℕ)) : C(ℝ, ℂ) × (ℤ → ℤ → ℕ) :=
  (⟨fun t => Complex.orthonormalBasisOneI.repr.symm
      (positiveSimilarityHomeomorph s u hs (Complex.orthonormalBasisOneI.repr (w.1 t))),
    Complex.orthonormalBasisOneI.repr.symm.continuous.comp ((positiveSimilarityHomeomorph s u hs).continuous.comp
      (Complex.orthonormalBasisOneI.repr.continuous.comp w.1.continuous))⟩, w.2)

variable {s : ℝ} {u : Plane} (hs : 0 < s) (w : C(ℝ, ℂ) × (ℤ → ℤ → ℕ))

local notation "ψ" => positiveSimilarityHomeomorph s u hs

theorem curvePlane_simDatum : curvePlane (simDatum s u hs w) = fun t => ψ (curvePlane w t) := by
  funext t
  exact Complex.orthonormalBasisOneI.repr.apply_symm_apply _

theorem unitCell_simDatum (j : ℤ) : unitCell (simDatum s u hs w) j = ψ '' unitCell w j := by
  rw [← timeCell_curvePlane, ← timeCell_curvePlane, curvePlane_simDatum, timeCell_psim]

theorem unitVertex_simDatum (j : ℤ) : unitVertex (simDatum s u hs w) j = ψ (unitVertex w j) := by
  rw [unitVertex_eq, unitVertex_eq, curvePlane_simDatum]

theorem simDatum_inv_simDatum :
    simDatum s⁻¹ (-s • u) (inv_pos.2 hs) (simDatum s u hs w) = w := by
  refine Prod.ext (ContinuousMap.ext fun t => ?_) rfl
  show Complex.orthonormalBasisOneI.repr.symm (positiveSimilarity s⁻¹ (-s • u) (Complex.orthonormalBasisOneI.repr
      (Complex.orthonormalBasisOneI.repr.symm (positiveSimilarity s u (Complex.orthonormalBasisOneI.repr (w.1 t)))))) =
    w.1 t
  rw [LinearIsometryEquiv.apply_symm_apply, positiveSimilarity_inverse_left s u _ hs,
    LinearIsometryEquiv.symm_apply_apply]

theorem scaleFun_unitCell_simDatum :
    scaleFun (unitCell (simDatum s u hs w)) (simDatum s u hs w).2 =
      fun z => s * scaleFun (unitCell w) w.2 ((positiveSimilarityHomeomorph s u hs).symm z) := by
  rw [show unitCell (simDatum s u hs w) = fun i => ψ '' unitCell w i from funext (unitCell_simDatum hs w)]
  funext z
  exact scaleFun_psim hs (unitCell w) w.2 z

/-- **The polygonal input of the image datum is the image of the polygonal input.** -/
theorem polygonalInputOf_simDatum : polygonalInputOf (simDatum s u hs w) = (polygonalInputOf w).mapSim s u hs := by
  refine PolygonalInput.ext' (funext (unitCell_simDatum hs w)) rfl (funext (unitVertex_simDatum hs w)) ?_
    (scaleFun_unitCell_simDatum hs w) ?_
  · show dyadicSites (curvePlane (simDatum s u hs w)) (scaleFun (unitCell (simDatum s u hs w)) (simDatum s u hs w).2) =
      ψ '' dyadicSites (curvePlane w) (scaleFun (unitCell w) w.2)
    rw [scaleFun_unitCell_simDatum, curvePlane_simDatum]
    exact dyadicSites_psim hs (curvePlane w) (scaleFun (unitCell w) w.2)
  · show weight (unitCell (simDatum s u hs w)) w.2 = weight (unitCell w) w.2
    rw [show unitCell (simDatum s u hs w) = fun i => ψ '' unitCell w i from funext (unitCell_simDatum hs w)]
    exact weight_psim hs (unitCell w) w.2

variable {hs w}

/-- **Validity is carried by a positive similarity.** -/
theorem unitMeshValid_simDatum (h : UnitMeshValid w) : UnitMeshValid (simDatum s u hs w) where
  volume_pos j := by
    rw [unitCell_simDatum, volume_image_psim hs]
    have hc : 0 < ENNReal.ofReal (s ^ 2) := ENNReal.ofReal_pos.2 (by positivity)
    exact ENNReal.mul_pos hc.ne' (h.volume_pos j).ne'
  lf A hA := (h.lf _ (hA.image (positiveSimilarityHomeomorph s u hs).symm.continuous)).subset fun j hj => by
    obtain ⟨y, hy, hyA⟩ := hj
    rw [unitCell_simDatum] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hx, ψ x, hyA, (positiveSimilarityHomeomorph s u hs).symm_apply_apply x⟩
  cover z := by
    obtain ⟨j, hj⟩ := h.cover ((positiveSimilarityHomeomorph s u hs).symm z)
    exact ⟨j, by
      rw [unitCell_simDatum]
      exact ⟨_, hj, (positiveSimilarityHomeomorph s u hs).apply_symm_apply z⟩⟩
  volume_inter i j hij := by
    rw [unitCell_simDatum, unitCell_simDatum, ← image_inter (positiveSimilarityHomeomorph s u hs).injective,
      volume_image_psim hs, h.volume_inter i j hij, mul_zero]
  m_symm := h.m_symm
  m_diag := h.m_diag
  m_inter i j hm := by
    rw [unitCell_simDatum, unitCell_simDatum, ← image_inter (positiveSimilarityHomeomorph s u hs).injective,
      image_nonempty]
    exact h.m_inter i j hm
  pt z i j hi hj := by
    have hmem : ∀ a, z ∈ unitCell (simDatum s u hs w) a ↔
        (positiveSimilarityHomeomorph s u hs).symm z ∈ unitCell w a := fun a => by
      rw [unitCell_simDatum]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rwa [Homeomorph.symm_apply_apply]
      · intro hz
        exact ⟨_, hz, (positiveSimilarityHomeomorph s u hs).apply_symm_apply z⟩
    have key : ∀ a b, (0 < w.2 a b ∧ (positiveSimilarityHomeomorph s u hs).symm z ∈ unitCell w a ∧
        (positiveSimilarityHomeomorph s u hs).symm z ∈ unitCell w b) →
        (0 < (simDatum s u hs w).2 a b ∧ z ∈ unitCell (simDatum s u hs w) a ∧ z ∈ unitCell (simDatum s u hs w) b) :=
      fun a b hab => ⟨hab.1, (hmem a).2 hab.2.1, (hmem b).2 hab.2.2⟩
    exact Relation.ReflTransGen.mono (p := fun a b => 0 < (simDatum s u hs w).2 a b ∧
        z ∈ unitCell (simDatum s u hs w) a ∧ z ∈ unitCell (simDatum s u hs w) b)
      key i j (h.pt _ i j ((hmem i).1 hi) ((hmem j).1 hj))

/-- **Validity is invariant under a positive similarity.** -/
theorem unitMeshValid_mapSim_iff : UnitMeshValid (simDatum s u hs w) ↔ UnitMeshValid w :=
  ⟨fun h => by
    have h' := unitMeshValid_simDatum (hs := inv_pos.2 hs) (u := -s • u) h
    rwa [simDatum_inv_simDatum] at h', unitMeshValid_simDatum⟩

/-- **The polygonal configuration of the datum carried by `S x = s (x − u)` is `s (H − u)`** for `H` the polygonal
configuration of the datum (a valid datum, any default points). -/
theorem isSimilar_polygonalConfig_simDatum (h : UnitMeshValid w) (H₀ H₀' : GMSSpace) :
    IsSimilar s u hs (polygonalConfig H₀ w) (polygonalConfig H₀' (simDatum s u hs w)) := by
  have h' : UnitMeshValid (simDatum s u hs w) := unitMeshValid_simDatum h
  have hI' : ((polygonalInputOf w).mapSim s u hs).IsValid :=
    polygonalInputOf_simDatum hs w ▸ isValid_polygonalInputOf h'
  rw [IsSimilar, polygonalConfig_of_valid h', polygonalConfig_of_valid h]
  show (polygonalInputOf (simDatum s u hs w)).cellConfig = (polygonalInputOf w).cellConfig.similarity s u hs
  rw [polygonalInputOf_simDatum]
  exact PolygonalInput.cellConfig_mapSim (isValid_polygonalInputOf h) hI'

end SimDatum

/-! ## The configuration of a curve with its frontier-side multiplicities -/

section CurveCode

/-- The curve `t ↦ C⁻¹ (q(t) − z)` is the curve of the datum carried by the positive similarity
`x ↦ C⁻¹ (x − z)`. -/
theorem simDatum_eq_curveSimilarityPullback {C : ℝ} (hC : 0 < C) (z : ℂ) (q : C(ℝ, ℂ)) (m : ℤ → ℤ → ℕ) :
    simDatum C⁻¹ (Complex.orthonormalBasisOneI.repr z) (inv_pos.2 hC) (q, m) = (curveSimilarityPullback C z q, m) := by
  refine Prod.ext (ContinuousMap.ext fun t => ?_) rfl
  show Complex.orthonormalBasisOneI.repr.symm
      (C⁻¹ • (Complex.orthonormalBasisOneI.repr (q t) - Complex.orthonormalBasisOneI.repr z)) =
    ((C⁻¹ : ℝ) : ℂ) * (q t - z)
  rw [← map_sub, ← map_smul, LinearIsometryEquiv.symm_apply_apply, Complex.real_smul]

/-- **The frontier-side multiplicities of `t ↦ C⁻¹ (q(t) − z)` are those of `q`.** -/
theorem cellSideMult_curveSimilarityPullback {C : ℝ} (hC : 0 < C) (z : ℂ) (q : C(ℝ, ℂ)) (j k : ℤ) :
    cellSideMult 1 ⇑(curveSimilarityPullback C z q) j k = cellSideMult 1 ⇑q j k :=
  cellSideMult_homeomorph ((Homeomorph.subRight z).trans
    (Homeomorph.mulLeft₀ ((C⁻¹ : ℝ) : ℂ) (by exact_mod_cast (inv_pos.2 hC).ne'))) 1 q j k

/-- **The polygonal configuration of a curve with the multiplicities read off the curve is covariant under the
coordinate changes** `q ↦ C⁻¹ (q(· + k) − z)`, `C > 0`, `z ∈ ℂ`, `k ∈ ℤ`: for a valid curve `q` with configuration
`H`, the configuration of the new curve is `C⁻¹ (H − z)`. -/
theorem isSimilar_polygonalConfig_curveCode (H₀ : GMSSpace) {q : C(ℝ, ℂ)}
    (hq : UnitMeshValid (q, fun j k => cellSideMult 1 ⇑q j k)) (k : ℤ) {C : ℝ} (hC : 0 < C) (z : ℂ) :
    IsSimilar C⁻¹ (Complex.orthonormalBasisOneI.repr z) (inv_pos.2 hC) (curveConfig H₀ q)
      (curveConfig H₀ (curveSimilarityPullback C z (curveTimeTranslate k q))) := by
  unfold curveConfig
  have hshift : (curveTimeTranslate k q, fun a b => cellSideMult 1 ⇑(curveTimeTranslate k q) a b) =
      shiftDatum k (q, fun a b => cellSideMult 1 ⇑q a b) :=
    Prod.ext rfl (funext fun a => funext fun b => cellSideMult_comp_add_int q k a b)
  have hcode : (curveSimilarityPullback C z (curveTimeTranslate k q),
      fun a b => cellSideMult 1 ⇑(curveSimilarityPullback C z (curveTimeTranslate k q)) a b) =
      simDatum C⁻¹ (Complex.orthonormalBasisOneI.repr z) (inv_pos.2 hC)
        (shiftDatum k (q, fun a b => cellSideMult 1 ⇑q a b)) := by
    rw [← hshift, simDatum_eq_curveSimilarityPullback hC]
    exact Prod.ext rfl (funext fun a => funext fun b => cellSideMult_curveSimilarityPullback hC z _ a b)
  rw [hcode, ← polygonalConfig_shiftDatum (k := k) (w := (q, fun a b => cellSideMult 1 ⇑q a b)) H₀]
  exact isSimilar_polygonalConfig_simDatum (unitMeshValid_shiftDatum hq) H₀ H₀

end CurveCode

end MatedCRT.ZeroConePolygonal
