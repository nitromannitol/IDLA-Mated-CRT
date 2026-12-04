import MatedCRT.FirstPass.Derived.OpenDiscMap
import MatedCRT.FirstPass.Derived.WindowChartBGJointConvergence

/-!
# Stability of analytic subdisk images

Uniform convergence on the closed disk preserves compact subsets of the
interior and exterior. Inside the image, a segment from the image of the
original preimage would have to meet the perturbed frontier to leave the image.
-/

set_option autoImplicit false

open Filter Metric Set
open scoped Topology

namespace MatedCRT

private theorem exists_eventually_disjoint_ball_image {ι : Type*} {l : Filter ι}
    {φ : ℂ → ℂ} {f : ι → ℂ → ℂ} {S : Set ℂ} (hS : IsCompact S)
    (hc : ContinuousOn φ S) (ht : TendstoUniformlyOn f φ l S) {z : ℂ}
    (hz : z ∉ φ '' S) :
    ∃ δ > 0, ∀ᶠ n in l, Disjoint (ball z δ) (f n '' S) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    ((hS.image_of_continuousOn hc).isClosed.isOpen_compl.mem_nhds hz)
  refine ⟨ε / 2, half_pos hε, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht (ε / 2) (half_pos hε)] with n hn
  rw [Set.disjoint_left]
  rintro _ hy ⟨w, hw, rfl⟩
  have hdist : dist (φ w) z < ε := by
    calc
      dist (φ w) z ≤ dist (φ w) (f n w) + dist (f n w) z := dist_triangle _ _ _
      _ < ε := by linarith [hn w hw, mem_ball.mp hy]
  exact hball (mem_ball.mpr hdist) (mem_image_of_mem φ hw)

/-- Each interior point has a fixed neighborhood in all sufficiently close disk images. -/
theorem IsDiscMap.eventually_ball_subset_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    {φ : ℂ → ℂ} {f : ι → ℂ → ℂ} {U : Set ℂ} {V : ι → Set ℂ}
    (hφ : IsDiscMap U φ) (hf : ∀ᶠ n in l, IsDiscMap (V n) (f n))
    (ht : TendstoUniformlyOn f φ l (closedBall 0 1)) {z : ℂ} (hz : z ∈ U) :
    ∃ δ > 0, ∀ᶠ n in l, ball z δ ⊆ V n := by
  have hzfr : z ∉ φ '' sphere 0 1 := by
    rw [hφ.image_sphere, hφ.isOpen.frontier_eq]
    exact fun h => h.2 hz
  obtain ⟨δ, hδ, hsep⟩ := exists_eventually_disjoint_ball_image (isCompact_sphere 0 1)
    (hφ.continuousOn.mono sphere_subset_closedBall)
    (ht.mono sphere_subset_closedBall) hzfr
  obtain ⟨w, hw, rfl⟩ := hφ.image_ball.symm ▸ hz
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hf, hsep, Metric.tendstoUniformlyOn_iff.mp ht δ hδ] with n hfn hsep hclose
  have hx : f n w ∈ ball (φ w) δ := by
    rw [mem_ball, dist_comm]
    exact hclose w (ball_subset_closedBall hw)
  have hxV : f n w ∈ V n := hfn.image_ball ▸ mem_image_of_mem (f n) hw
  intro y hy
  by_contra hyV
  obtain ⟨v, hv, hvfr⟩ := exists_mem_segment_frontier hfn.isOpen hxV hyV
  exact Set.disjoint_left.mp hsep ((convex_ball (φ w) δ).segment_subset hx hy hv)
    (hfn.image_sphere.symm ▸ hvfr)

/-- Each exterior point has a fixed neighborhood disjoint from the nearby closed images. -/
theorem IsDiscMap.eventually_ball_disjoint_closure_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    {φ : ℂ → ℂ} {f : ι → ℂ → ℂ} {U : Set ℂ} {V : ι → Set ℂ}
    (hφ : IsDiscMap U φ) (hf : ∀ᶠ n in l, IsDiscMap (V n) (f n))
    (ht : TendstoUniformlyOn f φ l (closedBall 0 1)) {z : ℂ} (hz : z ∉ closure U) :
    ∃ δ > 0, ∀ᶠ n in l, Disjoint (ball z δ) (closure (V n)) := by
  have hz' : z ∉ φ '' closedBall 0 1 := hφ.image_closedBall.symm ▸ hz
  obtain ⟨δ, hδ, hsep⟩ := exists_eventually_disjoint_ball_image (isCompact_closedBall 0 1)
    hφ.continuousOn ht hz'
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hf, hsep] with n hfn hsep
  rwa [← hfn.image_closedBall]

private theorem eventually_subset_of_eventually_ball {ι : Type*} {l : Filter ι}
    {K : Set ℂ} (hK : IsCompact K) {A : ι → Set ℂ}
    (h : ∀ z ∈ K, ∃ δ > 0, ∀ᶠ n in l, ball z δ ⊆ A n) :
    ∀ᶠ n in l, K ⊆ A n := by
  classical
  choose δ hδ hball using fun z : K => h z z.2
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun z : K => ball (z : ℂ) (δ z))
    (fun _ => isOpen_ball) (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hδ ⟨z, hz⟩)⟩)
  filter_upwards [s.eventually_all.mpr (fun z _ => hball z)] with n hn
  intro z hz
  obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp (hs hz)
  exact hn x hx hzx

/-- Compact subsets of the original interior remain in the perturbed interior. -/
theorem IsDiscMap.eventually_subset_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    {φ : ℂ → ℂ} {f : ι → ℂ → ℂ} {U K : Set ℂ} {V : ι → Set ℂ}
    (hφ : IsDiscMap U φ) (hf : ∀ᶠ n in l, IsDiscMap (V n) (f n))
    (ht : TendstoUniformlyOn f φ l (closedBall 0 1)) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∀ᶠ n in l, K ⊆ V n :=
  eventually_subset_of_eventually_ball hK fun _ hz =>
    hφ.eventually_ball_subset_of_tendstoUniformlyOn hf ht (hKU hz)

/-- Compact subsets of the original exterior remain in the perturbed exterior. -/
theorem IsDiscMap.eventually_disjoint_closure_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    {φ : ℂ → ℂ} {f : ι → ℂ → ℂ} {U K : Set ℂ} {V : ι → Set ℂ}
    (hφ : IsDiscMap U φ) (hf : ∀ᶠ n in l, IsDiscMap (V n) (f n))
    (ht : TendstoUniformlyOn f φ l (closedBall 0 1)) (hK : IsCompact K)
    (hKU : Disjoint K (closure U)) :
    ∀ᶠ n in l, Disjoint K (closure (V n)) := by
  simp only [← subset_compl_iff_disjoint_right] at hKU ⊢
  apply eventually_subset_of_eventually_ball hK
  intro z hz
  simpa only [subset_compl_iff_disjoint_right] using
    hφ.eventually_ball_disjoint_closure_of_tendstoUniformlyOn hf ht (hKU hz)

end MatedCRT
