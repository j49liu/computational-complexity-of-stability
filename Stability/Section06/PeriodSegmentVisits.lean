import Stability.Section06.PeriodSegmentContinuation

/-! # Visits to sections during a finite lift

Each edge reaches its destination at a positive time. If a section is
disjoint from all open passages, every visit to it splits the original
run into a prefix and a suffix with the same stack words at the cut. -/

noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Stack Routing.Cross
open Stability.Period.Section (E code)
open Stability.Period.Routing.Chart.Tube (Box)

namespace Network.Trace

variable {V J : Type} {b : ℕ} {R η B D : ℝ} {N : Set U} {G : U → U}
  {g : Graph V J b} {n : Network N G R η g} {h : Width b R η}
  {γ : ℝ → U} {i k q : V} {j : J} {u v w : Bool → Word b} {l a c : List J}

theorem run (t : n.Trace h B γ D i u l k w) : Run g i u l k w := by
  induction t with
  | nil => exact .nil
  | cons hm _ _ _ _ _ _ _ ih => exact .cons hm ih

theorem nonneg (t : n.Trace h B γ D i u l k w) : 0 ≤ D := by
  induction t with
  | nil => exact le_rfl
  | cons _ hd _ _ _ _ _ _ ih => exact add_nonneg hd.le ih

theorem positive (t : n.Trace h B γ D i u l k w) (hl : l ≠ []) : 0 < D := by
  cases t with
  | nil => contradiction
  | cons _ hd _ _ _ _ _ tr => exact add_pos_of_pos_of_nonneg hd tr.nonneg

theorem visits (t : n.Trace h B γ D i u l k w) (hd : l = a ++ j :: c) :
    ∃ d ∈ Ioc 0 D, ∃ v, γ d = (n.site (g.dst j)).place h v ∧
      Run g i u (a ++ [j]) (g.dst j) v ∧ Run g (g.dst j) v c k w ∧
      (c ≠ [] → d < D) := by
  induction t generalizing a with
  | nil => simp at hd
  | @cons γ δ d D e u v w l k hm hp _ _ h₁ _ hs tr ih =>
    cases a with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj hd
      exact ⟨d,⟨hp,le_add_of_nonneg_right tr.nonneg⟩,v,h₁,.cons hm .nil,tr.run,
        fun h => lt_add_of_pos_right _ (tr.positive h)⟩
    | cons e' a =>
      obtain ⟨rfl,hl⟩ := List.cons.inj hd
      obtain ⟨r,hr,z,hz,ha,hc,ht⟩ := ih hl
      exact ⟨d+r,⟨add_pos hp hr.1,add_le_add_right hr.2 d⟩,z,
        (hs r hr.1.le).trans hz,.cons hm ha,hc,fun h => add_lt_add_right (ht h) d⟩

/-- The collar identities identify the exact encoded point at each end.
Only an interior hit requires the separation hypothesis. -/
private theorem endpoint (hd : n.Distinct) (hc : n.Clear q)
    {x : E} (hx : x ∈ square η) (hm : Matches (g.action j) u v)
    {z : Box} (hz : z ∈ Icc (0:ℝ) 1 ×ˢ core R η (g.action j))
    (he : (n.site q).embed x = (n.tube j).embed z)
    (hcode : code (n.tube j).err z.1 z.2 = encode R u) (h : Width b R η) :
    (q = g.src j ∧ x = (n.site (g.src j)).point h u) ∨
    (q = g.dst j ∧ x = (n.site (g.dst j)).point h v) := by
  rcases z with ⟨r,y⟩
  obtain ⟨⟨hr,hr'⟩,hy⟩ := hz
  have hp := h.inside _ hy
  rcases hr.eq_or_lt with e|hr
  · change 0 = r at e
    subst r
    obtain ⟨ha,hb⟩ := (n.tube j).start y hp
    have hu := (n.site (g.src j)).at_place h (section_mem h.positive hp.1) (hb.trans hcode)
    exact Or.inl (hd _ _ _ hx _ ((n.site _).recover u h).choose_spec.1 (he.trans (ha.trans hu)))
  rcases hr'.eq_or_lt with e|hr'
  · change r = 1 at e
    subst r
    obtain ⟨ha,hb⟩ := (n.tube j).finish y hp
    change code (n.tube j).err 1 y = encode R u at hcode
    rw [hcode,step h.large hm] at hb
    have hv := (n.site (g.dst j)).at_place h (section_mem h.positive hp.2) hb
    exact Or.inr (hd _ _ _ hx _ ((n.site _).recover v h).choose_spec.1 (he.trans (ha.trans hv)))
  exact (hc j (r,y) ⟨⟨hr,hr'⟩,hp⟩ _ hx he).elim

variable {d : ℝ} {x : E}

theorem «prefix» (t : n.Trace h B γ D i u l k w) (hd : n.Distinct) (hc : n.Clear q)
    (ht : d ∈ Icc 0 D) (hx : x ∈ square η) (he : γ d = (n.site q).embed x) :
    ∃ a c v, l = a ++ c ∧ γ d = (n.site q).place h v ∧
      Run g i u a q v ∧ Run g q v c k w := by
  induction t generalizing d with
  | @nil γ i u h₀ =>
    obtain rfl : d = 0 := le_antisymm ht.2 ht.1
    obtain ⟨rfl,_⟩ := hd _ i _ hx _ ((n.site i).recover u h).choose_spec.1 (he.symm.trans h₀)
    exact ⟨[],[],u,rfl,h₀,.nil,.nil⟩
  | @cons γ δ a D j u v w l k hm _ _ _ _ hz hs tr ih =>
    rcases le_total d a with ha|ha
    · obtain ⟨z,hz',he',hcode⟩ := hz d ⟨ht.1,ha⟩
      rcases endpoint hd hc hx hm hz' (he.symm.trans he') hcode h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨[],_,u,rfl,he,.nil,.cons hm tr.run⟩
      exact ⟨[j],l,v,rfl,he,.cons hm .nil,tr.run⟩
    have hd' := sub_nonneg.mpr ha
    have he' : δ (d-a) = (n.site q).embed x := by
      rw [← hs _ hd',add_sub_cancel,he]
    obtain ⟨p,c,z,rfl,hu,hp,hc⟩ := ih (d := d-a) ⟨hd',by linarith [ht.2]⟩ he'
    exact ⟨j::p,c,z,rfl,he.trans (he'.symm.trans hu),.cons hm hp,hc⟩

theorem read (t : n.Trace h B γ D i u l k w) (hd : n.Distinct) (hc : n.Clear q)
    (ht : d ∈ Icc 0 D) (hx : x ∈ square η) (he : γ d = (n.site q).embed x) :
    ∃ a c, l = a ++ c ∧ Run g i u a q ((n.site q).read b x) ∧
      Run g q ((n.site q).read b x) c k w := by
  obtain ⟨a,c,v,hl,hv,ha,hc⟩ := t.prefix hd hc ht hx he
  have heq : x = (n.site q).point h v :=
    (hd _ q _ hx _ ((n.site q).recover v h).choose_spec.1 (he.symm.trans hv)).2
  rw [heq,Site.read_point]
  exact ⟨a,c,hl,ha,hc⟩

end Network.Trace
end Stability.Period.Routing.Chart.Segment
