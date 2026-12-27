import Stability.Section06.PeriodSegmentUniformCount

/-! One orbit has finitely many hits even when the input set is
infinite. At the intervening midpoints the decoded header is unique.
Its bound is constant, and its counter decreases strictly. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Stack Routing.Cross
open Stability.Period.Section (E)
open Countdown (Devices Header)
open Countdown.Midpoint Panel


open Countdown (Entry)
variable {d : Devices} {x y : Sheet d.m d.H} {L : List (Log d.m d.H)}

theorem drops (hr : Countdown.Midpoint.Run d x L y) (hl : L ≠ []) :
    ∃ g k, Entry d x g ∧ Entry d y k ∧ g.2.1 = k.2.1 ∧
      k.2.2.2 < g.2.2.2 ∧ g.2.2.2 ≤ g.2.1 := by
  induction hr with
  | nil => exact (hl rfl).elim
  | @cons u v z w S he hs ih =>
    obtain ⟨g,hg⟩ := Countdown.Midpoint.forward he
    obtain ⟨ha,hb,_⟩ := hg.good
    rcases eq_or_ne S [] with rfl|h
    · cases hs
      exact ⟨_,_,hg.source,hg.target,rfl,show g.2.2.2-1 < g.2.2.2 by omega,hb⟩
    obtain ⟨k,l,hk,hl,hkl,hlt,_⟩ := ih h
    obtain rfl := hg.target.unique hk
    exact ⟨g,l,hg.source,hl,hkl,hlt.trans_le (Nat.sub_le _ _),hb⟩

theorem finite_of_drop {T : Set ℝ} (w : ℝ → Sheet d.m d.H)
    (h : ∀ x ∈ T, ∀ y ∈ T, x < y → ∃ L, Countdown.Midpoint.Run d (w x) L (w y) ∧ L ≠ []) :
    T.Finite := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
  · exact Set.finite_empty
  let g (x : ℝ) := Classical.epsilon (Entry d (w x))
  have eq {x : ℝ} {k : Header} (h : Entry d (w x) k) : g x = k :=
    Countdown.Entry.unique (Classical.epsilon_spec (p := Entry d (w x)) ⟨k,h⟩) h
  have dec (x) (hx : x ∈ T) (y) (hy : y ∈ T) (hxy : x < y) :
      (g x).2.1 = (g y).2.1 ∧ (g y).2.2.2 < (g x).2.2.2 ∧ (g x).2.2.2 ≤ (g x).2.1 := by
    obtain ⟨_,hL,hl⟩ := h x hx y hy hxy
    obtain ⟨p,q,hp,hq,hd⟩ := drops hL hl
    rw [eq hp,eq hq]
    exact hd
  apply Set.Finite.of_injOn (f := fun x => (g x).2.2.2) _ _ (Set.finite_Iic (max (g a).2.1 (g a).2.2.2))
  · intro x hx
    change (g x).2.2.2 ≤ _
    rcases lt_trichotomy x a with lt|rfl|gt
    · obtain ⟨he,_,hl⟩ := dec _ hx _ ha lt
      exact hl.trans (he.trans_le (le_max_left ..))
    · exact le_max_right ..
    exact (dec _ ha _ hx gt).2.1.le.trans (le_max_right ..)
  intro x hx y hy hxy
  rcases lt_trichotomy x y with lt|rfl|gt
  · exact ((dec _ hx _ hy lt).2.1.ne hxy.symm).elim
  · rfl
  exact ((dec _ hy _ hx gt).2.1.ne hxy).elim


end Stability.Period.Routing.Chart.Segment
