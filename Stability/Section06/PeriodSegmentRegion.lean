import Stability.Section06.PeriodSegmentSiteClear

/-! # Physical gate regions and their upper faces -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment.WireEmbedding
open Set Metric Stack Angle Routing.Cross
open Stability.Period.Section (E)
open Stability.Period.Routing.Chart.Tube (Box)

variable {b : ℕ} {R η : ℝ} {I A : Type} {p : Wire.Block I A}
  {f : Transfer.Letter I A ≃ Letter b}
  (v : WireEmbedding p f R η)

/-- The site coordinates translate the horizontal origin by the vertex label. -/
def atSiteHomeomorph (i : p.Q) : Box ≃ₜ U where
  toFun := v.atSite i
  invFun x := (x 2,![x 0 - (v.label i : ℝ),x 1])
  left_inv := by
    intro z
    refine Prod.ext rfl ?_
    funext k
    fin_cases k
    · exact add_sub_cancel_left (v.label i : ℝ) (z.2 0)
    · rfl
  right_inv := by
    intro x
    funext k
    fin_cases k
    · exact add_sub_cancel (v.label i : ℝ) (x 0)
    · rfl
    · rfl
  continuous_toFun := (v.atSite_smooth i).continuous
  continuous_invFun := by
    refine (continuous_apply 2).prodMk (continuous_pi fun k => ?_)
    fin_cases k <;> simp <;> fun_prop

theorem atSite_open (i : p.Q) : IsOpenMap (v.atSite i) :=
  (v.atSiteHomeomorph i).isOpenMap

theorem atSite_inj (i : p.Q) : Function.Injective (v.atSite i) :=
  (v.atSiteHomeomorph i).injective

def region (i : p.Q) := v.atSite i '' (Ioo (-(1:ℝ)/16) (1/16) ×ˢ square η)

theorem region_open (i : p.Q) : IsOpen (v.region i) :=
  v.atSite_open i _ (isOpen_Ioo.prod isOpen_ball)

theorem region_closure {i : p.Q} {x : U} (hx : x ∈ closure (v.region i)) :
    ∃ z ∈ room η, v.atSite i z = x ∧ z.1 ∈ Icc (-(1:ℝ)/16) (1/16) := by
  change x ∈ closure ((v.atSiteHomeomorph i) '' (Ioo (-(1:ℝ)/16) (1/16) ×ˢ square η)) at hx
  rw [← Homeomorph.image_closure,closure_prod_eq,closure_Ioo (by norm_num)] at hx
  obtain ⟨z,⟨ht,hs⟩,he⟩ := hx
  have hb : ‖z.2‖ ≤ 3*η/4 :=
    mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hs)
  have hz : z ∈ room η :=
    ⟨Icc_subset_Icc (by norm_num) (by norm_num) ht,
      mem_closedBall_zero_iff.mpr (by linarith [norm_nonneg z.2])⟩
  exact ⟨z,hz,he,ht⟩

theorem region_closure_disjoint (hw : Width b R η) (ht : η < 1/4) :
    Pairwise fun i j => Disjoint (closure (v.region i)) (closure (v.region j)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨z,hz,he,_⟩ := v.region_closure hx
  obtain ⟨w,hw',he',_⟩ := v.region_closure hy
  exact hij (v.site_unique hw ht hz hw' (he.trans he'.symm))

theorem region_disjoint (hw : Width b R η) (ht : η < 1/4) :
    Pairwise fun i j => Disjoint (v.region i) (v.region j) :=
  fun _ _ h => (v.region_closure_disjoint hw ht h).mono subset_closure subset_closure

theorem region_frontier {i : p.Q} {x : U} {z : Box}
    (hx : x ∈ frontier (v.region i)) (hp : 0 < x 2)
    (he : x = v.atSite i z) (hz : z.2 ∈ square η) : 1/16 ≤ z.1 := by
  subst x
  change 0 < z.1 at hp
  rw [(v.region_open i).frontier_eq] at hx
  by_contra! h
  exact hx.2 (mem_image_of_mem _ (show z ∈ Ioo (-(1:ℝ)/16) (1/16) ×ˢ square η from
    ⟨⟨by linarith,h⟩,hz⟩))

theorem region_frontier_eq {i : p.Q} {x : U} {z : Box}
    (hx : x ∈ frontier (v.region i)) (hp : 0 < x 2)
    (he : x = v.atSite i z) (hz : z.2 ∈ square η) : z.1 = 1/16 := by
  obtain ⟨w,_,hw,ht⟩ := v.region_closure (frontier_subset_closure hx)
  obtain rfl := v.atSite_inj i (hw.trans he)
  exact le_antisymm ht.2 (v.region_frontier hx hp he hz)

end Stability.Period.Routing.Chart.Segment.WireEmbedding

