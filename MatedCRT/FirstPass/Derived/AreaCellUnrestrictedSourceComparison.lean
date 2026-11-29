import MatedCRT.FirstPass.Derived.AreaCellUnrestrictedContinuousCurveLaw
import LatticeProb.Walk.StoppedCurveLaws.FrontierFiniteSourceContinuousCurveLaw

/-! # Unrestricted area-cell exit-curve comparison -/

set_option autoImplicit false
noncomputable section

namespace MatedCRT

open Set MeasureTheory _root_.HarmonicBalls ReflectedGMS ReflectedGMS.GMS BouRabeeGwynne
open MatedCRTHarmonic.Markov LatticeProb
open MatedCRT.ExitCouplingGlue MatedCRT.ExitDecomposition
open BouRabeeGwynne.FiniteConductanceNetwork
open LatticeProb.ReparamDistanceIsometry LatticeProb.UnboundedRayIntervalIntegrand
open scoped NNReal ENNReal

/-- The unrestricted paper curve has the finite-network source comparison,
with the explicit mesh, frontier, exit-tail and source errors. -/
theorem areaCell_unrestricted_sourceContinuousExitCurve_le
    {Ω : Type} [MeasurableSpace Ω] (S : MatedCRTEnv Ω) (ω : Ω)
    {μ₀ : Measure ℂ} (h : IsAreaParametrized μ₀ (S.η ω))
    {δ : ℝ} (hδ : 0 < δ) (hlf : IsLocallyFiniteMult (S.mult δ ω))
    (hc : (areaCellConfig h hδ (S.mult δ ω)).IsCellConfiguration)

    (hpos : ∀ K, 0 < (areaCellConfig h hδ (S.mult δ ω)).holding K) {a m : ℝ≥0} (ha : 0 < a) (hm : 0 < m)
    {Uc : Set ℂ} (hU : IsOpen Uc) (hconv : Convex ℝ (Complex.orthonormalBasisOneI.repr.symm ⁻¹' Uc))
    (R : Set (areaCellConfig h hδ (S.mult δ ω)).cells) [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    (A : Set R)
    (hAB : ∀ v : R, v ∈ A ↔ (a : ℝ) • (areaCellRepresentative h hδ (S.mult δ ω)) v ∈ (Complex.orthonormalBasisOneI.repr.symm ⁻¹' Uc))
    (hA : ∀ v ∈ A, 0 < (finiteConductanceRestriction
      (fun v w : (areaCellConfig h hδ (S.mult δ ω)).cells => (areaCellConfig h hδ (S.mult δ ω)).c v w) (areaCellConfig_conductance_symm h hδ (S.mult δ ω) (S.mult_symm δ ω))
        (areaCellConfig_conductance_nonneg h hδ (S.mult δ ω))
        (areaCellConfig_conductance_self h hδ (S.mult δ ω) (S.mult_self δ ω)) R).totalConductance v)
    (hretain : ∀ v ∈ A, ∀ w, w ∉ R → (areaCellConfig h hδ (S.mult δ ω)).c v w = 0)
    (hpaths : ∀ v ∈ A, ∃ w : (areaCellConfig h hδ (S.mult δ ω)).cells, (a : ℝ) • (areaCellRepresentative h hδ (S.mult δ ω)) w ∉ (Complex.orthonormalBasisOneI.repr.symm ⁻¹' Uc) ∧
      Relation.ReflTransGen (fun x y : (areaCellConfig h hδ (S.mult δ ω)).cells => 0 < (areaCellConfig h hδ (S.mult δ ω)).c x y) (v : (areaCellConfig h hδ (S.mult δ ω)).cells) w)
    (v : R) (hv : v ∈ A)
    (W : Set Plane) (d : ℝ) (hd : 0 ≤ d)
    (hbuffer : ∀ x ∈ (Complex.orthonormalBasisOneI.repr.symm ⁻¹' Uc), Metric.closedBall x ((a : ℝ) * d) ⊆ W)
    (hmesh : ∀ K : (areaCellConfig h hδ (S.mult δ ω)).cells, (∃ z ∈ (K.1 : Set Plane), (a : ℝ) • z ∈ W) →
      Metric.diam (K.1 : Set Plane) ≤ d)
    (q : R → Plane) (z : Plane) (μ : Measure (BouRabeeGwynne.BrownianPath 2))
    (D : ℝ) (r s : ℝ≥0)
    (hdist : ∀ x : R, dist ((a : ℝ) • (areaCellRepresentative h hδ (S.mult δ ω)) x) (q x) ≤ D) (hdr : D < (r : ℝ))
    (n : ℕ)
    (hbound : ((finiteConductanceRestriction
      (fun v w : (areaCellConfig h hδ (S.mult δ ω)).cells => (areaCellConfig h hδ (S.mult δ ω)).c v w) (areaCellConfig_conductance_symm h hδ (S.mult δ ω) (S.mult_symm δ ω))
        (areaCellConfig_conductance_nonneg h hδ (S.mult δ ω))
        (areaCellConfig_conductance_self h hδ (S.mult δ ω) (S.mult_self δ ω)) R).trajectoryLaw A hA v)
        {ω | (n : WithTop ℕ) ≤ FiniteConductanceNetwork.exitTime (q ⁻¹' (Complex.orthonormalBasisOneI.repr.symm ⁻¹' Uc)) ω} +
      ∑ k ∈ Finset.range n, ((finiteConductanceRestriction
        (fun v w : (areaCellConfig h hδ (S.mult δ ω)).cells => (areaCellConfig h hδ (S.mult δ ω)).c v w) (areaCellConfig_conductance_symm h hδ (S.mult δ ω) (S.mult_symm δ ω))
        (areaCellConfig_conductance_nonneg h hδ (S.mult δ ω))
        (areaCellConfig_conductance_self h hδ (S.mult δ ω) (S.mult_self δ ω)) R).trajectoryLaw A hA v)
        {ω | q (ω k) ∈ Metric.thickening (r : ℝ) (frontier (Complex.orthonormalBasisOneI.repr.symm ⁻¹' Uc))} ≤ (r : ℝ≥0∞))
    (hsource : levyProkhorovEDist
      (((finiteConductanceRestriction
        (fun v w : (areaCellConfig h hδ (S.mult δ ω)).cells => (areaCellConfig h hδ (S.mult δ ω)).c v w) (areaCellConfig_conductance_symm h hδ (S.mult δ ω) (S.mult_symm δ ω))
        (areaCellConfig_conductance_nonneg h hδ (S.mult δ ω))
        (areaCellConfig_conductance_self h hδ (S.mult δ ω) (S.mult_self δ ω)) R).trajectoryLaw A hA v).map
        (stoppedPolygonalCurve q (q ⁻¹' (Complex.orthonormalBasisOneI.repr.symm ⁻¹' Uc)))) (stoppedBrownianLaw (Complex.orthonormalBasisOneI.repr.symm ⁻¹' Uc) z μ) ≤ (s : ℝ≥0∞))
    (hactive : {i : ℤ | ∃ x ∈ A, euclideanCellEquiv h hδ i =
      (x : (areaCellConfig h hδ (S.mult δ ω)).cells)} =
      (fun i => (a : ℝ) • areaCellRepresentative h hδ (S.mult δ ω)
        (euclideanCellEquiv h hδ i)) ⁻¹'
        (Complex.orthonormalBasisOneI.repr.symm ⁻¹' Uc)) :
    levyProkhorovEDist
      ((srwLaw (S.mult δ ω) ((euclideanCellEquiv h hδ).symm v.1)).map
        (fun x => CurveSpaceComparison.isometryEquiv 2
          (normalizedPrefixCurve
            (complexToEuclideanPath ((a : ℝ) • interpPathCM (vertexPoint δ (S.η ω)) hm.le x))
            (pathExitTime Uc ((a : ℝ) • interpPathCM (vertexPoint δ (S.η ω)) hm.le x)).toNNReal)))
      (stoppedBrownianLaw (Complex.orthonormalBasisOneI.repr.symm ⁻¹' Uc) z μ) ≤
      ENNReal.ofReal (4 * ((a : ℝ) * d)) + ((r + s : ℝ≥0) : ℝ≥0∞) := by
  classical
  let C := areaCellConfig h hδ (S.mult δ ω)
  let e := euclideanCellEquiv h hδ
  let : Countable C.cells := Countable.of_equiv ℤ e
  have hb := LatticeProb.CellConfigInterpolation.levyProkhorov_continuousExitCurve_le_of_frontier_finite_source
    C hc
    (areaCellConfig_conductance_symm h hδ (S.mult δ ω) (S.mult_symm δ ω))
    (areaCellConfig_conductance_nonneg h hδ (S.mult δ ω))
    (areaCellConfig_conductance_self h hδ (S.mult δ ω) (S.mult_self δ ω))
    (areaCellRepresentative h hδ (S.mult δ ω))
    (areaCellRepresentative_mem h hδ (S.mult δ ω)) hpos ha hm
    (hU.preimage Complex.orthonormalBasisOneI.repr.symm.continuous) hconv
    R A hAB hA hretain hpaths v hv _ rfl W d hd hbuffer hmesh q z μ D r s
    hdist hdr n hbound hsource
  have heq := areaCell_finite_unrestricted_sourceContinuousExitCurve_law
    S ω h hδ hlf R A hretain hA v (show 0 < (m : ℝ) from hm) (a : ℝ) hU hactive
  dsimp only at heq
  rw [heq] at hb
  exact hb

end MatedCRT
end
