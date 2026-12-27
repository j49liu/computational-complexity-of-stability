import Stability.Section06.PeriodSegmentContinuation

/-! # A nested family of port rectangles

Only the smallest compact rectangle must be inside the active network.
At the forward boundary the physical test allows an open margin. The
recovered pair passes the Admits test despite the error of the inverse. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Metric Stack Routing.Cross
open Stability.Period.Section (E code)
variable {V J : Type} {b : ℕ} {R η : ℝ} {N : Set U} {G : U → U}
  {g : Graph V J b} {p : Network N G R η g} {i : V} {γ : ℝ → U} {A B : ℝ}

variable {e : Move b} {s t : Site N R η} {x y : E}

namespace Width
variable (h : Width b R η)
include h

theorem core_exit (e : Move b) : core R η e ⊆ port R (2*η/5) e := by
  rintro x ⟨hx,hy⟩
  have hs : 3*η/20 < 2*η/5/2 := by linarith [h.positive]
  exact ⟨(mem_closedBall_zero_iff.mp hx).trans_lt hs,
    (mem_closedBall_zero_iff.mp hy).trans_lt hs⟩

theorem perturb {a c : ℝ} (ha : x ∈ port R a e)
    (hd : dist y x ≤ radius R η) (hs : a + η/16 ≤ c) : y ∈ port R c e := by
  have hr : 0 < R := by linarith [h.large]
  have he : R * dist y x ≤ η/32 := by
    linarith [(le_div_iff₀ (show 0 < 32*R by positivity)).mp hd]
  have small {z w : E} (hz : ‖z‖ < a/2) (hd : dist w z ≤ η/32) : ‖w‖ < c/2 := by
    rw [dist_eq_norm] at hd
    linarith [norm_sub_norm_le w z]
  exact ⟨small ha.1 ((le_mul_of_one_le_left dist_nonneg h.large.le).trans he),
    small ha.2 ((stretch h.large e _ _).trans he)⟩

end Width

theorem Passage.admits_of_exit (p : Passage G e s t) (h : Width b R η)
    (hx : x ∈ square η) (hy : y ∈ port R (2*η/5) e)
    (hc : dist (code s.err 0 x) y ≤ radius R η) : p.Admits x := by
  have hk : code s.err 0 x ∈ port R (η/2) e :=
    h.perturb hy hc (by linarith [h.positive])
  have hd : dist x (code s.err 0 x) ≤ radius R η := by
    rw [dist_comm,code,dist_self_add_left]
    exact (s.control.small 0 s.start x hx).le.trans (half_le_self s.control.radius.le)
  have ha : x ∈ port R η e := h.perturb hk hd (by linarith [h.positive])
  exact ⟨ha,(p.start _ ha).2 ▸ hk⟩

end Stability.Period.Routing.Chart.Segment
