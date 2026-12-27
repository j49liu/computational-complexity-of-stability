import Stability.Section06.PeriodSegmentReturn
import Stability.Section06.PeriodSegmentVisits

/-! # Counting successes between prescribed visits to the entry section

The visits need not be consecutive. Each interval between two selected
visits contributes at least one success. Choosing a coordinate once at
each cut makes the adjacent decoded paths agree exactly. -/
namespace Stability.Period.Routing.Chart.Segment.Network
open Set Routing.Cross
open Stability.Period.Section (E)

variable {V J : Type} {b : ℕ} {R η A B D : ℝ} {g : Graph V J b} {G : U → U}
  {N : Set U} {γ : ℝ → U} {x y : E}

theorem Path.append {n : Network N G R η g} {i j k : V} {z : E} {l m : List J}
    (hp : n.Path γ A i x l B j y) (hq : n.Path γ B j y m D k z) :
    n.Path γ A i x (l ++ m) D k z := by
  induction hp with
  | nil => exact hq
  | cons hc _ ih => exact .cons hc (ih hq)

variable {I C : Type} {p : Wire.Block I C} {f : Transfer.Letter I C ≃ Stack.Letter b}
    {n : Network N G R η (wireGraph p f)} {l : List (WireEdge p)}

theorem Path.success_pos {i : p.Q} (hp : n.Path γ A i x l D p.start y)
    (h : Width b R η) (hlt : A < D) : 0 < l.countP WireEdge.success := by
  rcases List.eq_nil_or_concat l with rfl | ⟨m,j,he⟩
  · exact (hlt.ne hp.nil_time).elim
  rw [List.concat_eq_append] at he
  subst l
  refine List.countP_pos_iff.mpr ⟨j,by simp,?_⟩
  cases hb : j.success with
  | true => rfl
  | false =>
    have hd : p.start = j.dst := hp.last_dst h
    have ho := WireEdge.ordinary hb
    rw [← hd] at ho
    exact (p.first ho).elim

theorem cuts (h : Width b R η)
    (hγ : ∀ t ∈ Icc A D, HasDerivAt γ (G (γ t)) t) (hl : LocallyLipschitz G)
    (hd : n.Distinct) (hs : ∀ j, (n.tube j).Separated) (hc : n.Clear p.start)
    (hm : n.Ports γ A D) {r : ℕ} (time : Fin (r+1) → ℝ) (ht : StrictMono time)
    (ha : time 0 = A) (hd' : time (Fin.last r) = D)
    (he : ∀ i, ∃ x ∈ square η, γ (time i) = (n.site p.start).embed x) :
    ∃ l x y, n.Path γ A p.start x l D p.start y ∧ r ≤ l.countP WireEdge.success := by
  have : Finite (WireEdge p) := WireEdge.finite p f
  choose z hz hvisit using he
  have build (i : Fin (r+1)) : ∃ l,
      n.Path γ (time 0) p.start (z 0) l (time i) p.start (z i) ∧
        i.val ≤ l.countP WireEdge.success := by
    induction i using Fin.induction with
    | zero => exact ⟨[],.nil (hz _) (hvisit _),le_rfl⟩
    | succ i ih =>
      obtain ⟨l,hh,hb⟩ := ih
      have lo : A ≤ time i.castSucc := ha.symm.trans_le (ht.monotone (Fin.zero_le _))
      have hi : time i.succ ≤ D := (ht.monotone (Fin.le_last _)).trans_eq hd'
      have lt : time i.castSucc < time i.succ := ht Fin.castSucc_lt_succ
      have ports : n.Ports γ (time i.castSucc) (time i.succ) :=
        fun t h => hm t ⟨lo.trans h.1,h.2.trans_le hi⟩
      obtain ⟨m,hp,_⟩ := decode h hd hs hl
        (fun t ht => hγ t (Icc_subset_Icc lo hi ht)) ports hc lt.le
        (hz _) (hz _) (hvisit _) (hvisit _)
      refine ⟨l ++ m,hh.append hp,?_⟩
      rw [List.countP_append,Fin.val_succ]
      exact Nat.add_le_add hb (hp.success_pos h lt)
  obtain ⟨l,hp,hb⟩ := build (Fin.last r)
  rw [ha,hd'] at hp
  exact ⟨l,_,_,hp,hb⟩

end Stability.Period.Routing.Chart.Segment.Network
