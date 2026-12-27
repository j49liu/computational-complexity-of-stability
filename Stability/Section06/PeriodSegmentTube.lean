import Stability.Section06.PeriodSegmentPort

/-! # Exact endpoints for individual passages in Corollary 6.3

A section has one inverse for each pair of words. The collar
identities force both incident passages to use this same point,
even when their transverse parameters differ. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Metric Stack Routing.Cross
open Stability.Period.Section (E Control code)
open Stability.Period.Routing.Chart.Tube (Box Flow)

variable {b : ℕ} {R η : ℝ} {N : Set U} {G : U → U} {e : Move b} {u v : Bool → Word b}

def square (η : ℝ) := ball (0:E) (3*η/4)

theorem section_mem {x : E} (hη : 0 < η) (hx : ‖x‖ < η/2) : x ∈ square η :=
  mem_ball_zero_iff.mpr (hx.trans (by linarith))

/-- A transverse section in a working box. This can also be the
midsection of the idle success edge. -/
structure Site (N : Set U) (R η : ℝ) where
  embed : E → U
  err : Box → E
  time : Set ℝ
  start : 0 ∈ time
  control : Control time (square η) err (radius R η)
  regular : ContinuousOn embed (square η)
  inside : MapsTo embed (square η) N

namespace Site

variable (s : Site N R η) (h : Width b R η)

theorem recover (u : Bool → Word b) (h : Width b R η) :
    ∃ x ∈ square η, code s.err 0 x = encode R u ∧ dist x (encode R u) < radius R η/2 := by
  apply s.control.point s.start
  intro x hx
  have hi : Matches .idle u u := rfl
  exact section_mem h.positive (h.inside _ (h.margin hi hx)).1

def point (h : Width b R η) (u : Bool → Word b) := (s.recover u h).choose

def place (h : Width b R η) (u : Bool → Word b) := s.embed (s.point h u)

theorem at_place {x : E} (hx : x ∈ square η) (hu : code s.err 0 x = encode R u) :
    s.embed x = s.place h u := by
  obtain ⟨ha,hb,_⟩ := (s.recover u h).choose_spec
  exact congrArg s.embed (s.control.unique s.start hx ha (hu.trans hb.symm))

/-- The section also covers an execution of length zero. -/
def interior := s.embed '' closedBall (0:E) (η/2)

theorem compact (hη : 0 < η) : IsCompact s.interior ∧ s.interior ⊆ N := by
  have hs : closedBall (0:E) (η/2) ⊆ square η :=
    fun x hx => mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans_lt (by linarith))
  exact ⟨(isCompact_closedBall _ _).image_of_continuousOn (s.regular.mono hs),
    (s.inside.mono_left hs).image_subset⟩

theorem place_mem : s.place h u ∈ s.interior := by
  have hx := (s.recover u h).choose_spec.2.2
  have hi : Matches .idle u u := rfl
  have hy := h.inside _ (h.margin hi (mem_closedBall.mpr (hx.le.trans
    (half_le_self s.control.radius.le))))
  exact mem_image_of_mem s.embed (mem_closedBall_zero_iff.mpr hy.1.le)

end Site

/-- The two local collar identities use the nominal transfer on physical
coordinates and the same transfer on recovered coordinates. -/
structure Passage (G : U → U) (e : Move b) (s t : Site N R η) where
  embed : Box → U
  err : Box → E
  time : Set ℝ
  field : Box → Box
  speed : ℝ
  control : Control time (port R η e) err (radius R η)
  flow : Flow embed G field time (port R η e) err speed
  /-- Only the compact set carrying the exact lifts has to lie in N.
  The surrounding port is used to continue solutions by uniqueness. -/
  inside : MapsTo embed (Icc (0:ℝ) 1 ×ˢ core R η e) N
  start : ∀ x ∈ port R η e,
    embed (0,x) = s.embed x ∧ code s.err 0 x = code err 0 x
  finish : ∀ x ∈ port R η e,
    embed (1,x) = t.embed (act R e x) ∧ code t.err 0 (act R e x) = act R e (code err 1 x)

namespace Passage
variable {s t : Site N R η} (p : Passage G e s t)

def interior := p.embed '' (Icc (0:ℝ) 1 ×ˢ core R η e)

theorem compact (h : Width b R η) : IsCompact p.interior ∧ p.interior ⊆ N := by
  have hs : Icc (0:ℝ) 1 ×ˢ core R η e ⊆ Icc (0:ℝ) 1 ×ˢ port R η e :=
    fun z hz => ⟨hz.1,h.inside e hz.2⟩
  exact ⟨(isCompact_Icc.prod compact_core).image_of_continuousOn
    (fun z hz => (p.flow.smooth z (hs hz)).continuousAt.continuousWithinAt),
    p.inside.image_subset⟩

theorem lift (h : Width b R η) (hm : Matches e u v) :
    ∃ (D : ℝ) (γ : ℝ → U), 0 < D ∧ D ≤ 1/p.speed ∧
      γ 0 = s.place h u ∧ γ D = t.place h v ∧ ∀ a ∈ Icc 0 D,
        HasDerivAt γ (G (γ a)) a ∧ γ a ∈ p.interior ∧
        ∃ z ∈ Icc (0:ℝ) 1 ×ˢ core R η e, γ a = p.embed z ∧
          code p.err z.1 z.2 = encode R u := by
  have margin := (h.margin hm).trans (h.inside e)
  obtain ⟨x,hx,h₀,_⟩ := p.control.point (p.flow.whole (left_mem_Icc.mpr zero_le_one)) margin
  obtain ⟨y,hy,h₁,_⟩ := p.control.point (p.flow.whole (right_mem_Icc.mpr zero_le_one)) margin
  obtain ⟨D,γ,hD,hb,hs,ht,hγ⟩ := p.flow.traverse p.control margin hx hy h₀ h₁
  obtain ⟨hx',hc⟩ := p.start x hx
  obtain ⟨hy',hd⟩ := p.finish y hy
  refine ⟨D,γ,hD,hb,hs.trans (hx'.trans ?_),ht.trans (hy'.trans ?_),?_⟩
  · exact s.at_place h (section_mem h.positive hx.1) (hc.trans h₀)
  · rw [h₁,step h.large hm] at hd
    exact t.at_place h (section_mem h.positive hy.2) hd
  intro a ha
  obtain ⟨hg,z,hz,hm',htu,he⟩ := hγ a ha
  have hp : z ∈ Icc (0:ℝ) 1 ×ˢ core R η e :=
    ⟨hz.1,h.margin hm (mem_closedBall.mpr (hm'.le.trans (half_le_self p.control.radius.le)))⟩
  exact ⟨hg,⟨z,hp,he.symm⟩,z,hp,he,htu⟩

end Passage
end Stability.Period.Routing.Chart.Segment
