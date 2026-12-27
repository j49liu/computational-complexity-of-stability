import Stability.AppendixA.TransferReverse
import Stability.AppendixA.TransferDecode

/-! # Closing an epoch on a tape

The exterior is sampled before the transfer block and patched on exit.
The quantified tapes inside the block may have arbitrary columns. -/
noncomputable section
namespace Stability.Unary
open Transfer Logical Counter.Print
variable {m K : ℕ} {A B C H : Type} {c : Padding.Cost}
    {a : Device m A H} {b : Device m B H} {d : Device m C H}
    {x y : Boundary} {i t : ℕ}


theorem faithful : Faithful (contents (I := Option (Slot (Fin (m+1)))) (A := Option Unit ⊕ H)) :=
  fun _ _ _ _ h => h.contents

def memory (x : Medium m H) : Memory m H := project (contents x)

theorem memory_store (u : Memory m H) {n : ℕ} (h : cells u < n) (l r : Exterior m H) :
    memory (Transfer.store u n l r) = u := by
  rw [memory,Transfer.store,contents_frame _ (fun i => (track_le u i).trans_lt h),project_tracks]

def Cycle (a : Device m A H) (b : Device m B H) (d : Device m C H)
    (x y : Boundary) (i : ℕ) :=
  ∃ (u v : Medium m H) (z : Ordered.Data),
    memory u = start m H (enter x) ∧ Completes a b d i u v ∧
    memory v = start m H (label y.1 y.2.1 z) ∧ y.2.2 = patch x.2.2 z

theorem Cycle.project (h : Cycle a b d x y i) (hs : Splits (physical a b d)) :
    ∃ t ≤ i, Epoch (program a b d) x y t := by
  obtain ⟨u,v,z,h₁,hr,h₂,hz⟩ := h
  obtain ⟨t,ht,hr⟩ := reverse_run hs faithful hr
  unfold memory at h₁ h₂
  rw [h₁,h₂] at hr
  exact ⟨t,ht,z,hr,hz⟩

theorem Interpreter.cycle (g : Interpreter a b d K c) (h : Epoch (program a b d) x y t) :
    ∃ i, 0 < i ∧ i ≤ budget K (Padding.clock c x.1 x.2.1) ∧ Cycle a b d x y i := by
  let l : Exterior m H := fun _ => .left
  obtain ⟨_,_,ht,ht',_,hb⟩ := g.account h
  obtain ⟨o,he,hz⟩ := h
  obtain ⟨j,n,z,z',hx',hy',hv,_,_⟩ := g.complete _ _ _ he
  have heq := start_inj m H hy'
  rw [← heq] at hv
  have hj : ((x.1,x.2.1,sample x.2.2) : Job) = (j,n,z) := write_inj hx'
  obtain ⟨hj,hn,_⟩ := (Prod.mk.inj hj).imp_right Prod.mk.inj
  subst j n
  let T := Padding.clock c x.1 x.2.1
  have hx : cells (start m H (enter x)) < width K T :=
    Nat.lt_succ_of_le (hb 0 _ _ .nil)
  have hy : cells (start m H (label y.1 y.2.1 o)) < width K T :=
    Nat.lt_succ_of_le (hb _ _ _ he)
  obtain ⟨i,hi,hk,hr⟩ := hv.transferred (n := width K T)
    (fun i q u hu => Nat.lt_succ_of_le (hb i q u hu)) l l
  exact ⟨i,ht.trans_le hi,budget_le hk ht',_,_,_,memory_store _ hx l l,
    (hr.1 _ _).mpr ⟨rfl,rfl⟩,memory_store _ hy l l,hz⟩

end Stability.Unary
