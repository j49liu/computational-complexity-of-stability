import Stability.AppendixA.WirePlain
import Stability.AppendixA.TransferDecodeStore

/-! Connect the logical compiler to traces. The capacity k is part of
the tape. The finite graph is independent of this capacity. -/
namespace Stability.Wire
open Transfer


variable {I A H Q : Type} [DecidableEq I]
  {g : Transfer.Graph Q I A} {p q : Transfer.State Q I} {x y : Tape I A}
  {w : Trace I A} {n : ℕ}

theorem read_path (h : Path (Erased (Edge g)) p x w q y) : Run g w.length p x q y := by
  induction h with
  | nil => exact .nil
  | cons e a _ ih => cases e with | mk e => exact .cons e a ih

theorem write_path (h : Run g n p x q y) :
    ∃ w, w.length = n ∧ Path (Erased (Edge g)) p x w q y := by
  induction h with
  | nil => exact ⟨[],rfl,.nil⟩
  | cons e a _ ih =>
    obtain ⟨w,rfl,h⟩ := ih
    exact ⟨_,rfl,.cons (.mk e) a h⟩

variable (b : Logical.Block Q I A H)

def program : Plain (Transfer.State Q (Option I)) (Option I) (A ⊕ H) where
  edge := Edge (compile b.edge)
  start := .base b.start
  stop := .base b.stop
  first := fun _ _ => initial b
  last := fun _ _ => terminal b
  split := fun _ _ _ _ _ => branch (compile_branch b.branch)
  join := fun _ _ _ _ _ => merge (compile_merge b)

variable [Fintype Q] [Fintype I]

def machine := (program b).graph

theorem silent_machine : Silent (machine b) := (program b).silent

variable {b} {u v : Logical.Mem I A H} {k j : ℕ}
  {l r : Tail I A H} {z : Media I A H} {a : Trace (Option I) (A ⊕ H)}

theorem project (h : (machine b).Exec (store u k l r) a z) (hu : Fits k u) :
    ∃ v, z = store v k l r ∧ Fits k v ∧
      ∃ j ≤ a.length, a.length ≤ j*(2*k+2) ∧ b.Executes j u v := by
  have h' : Run (compile b.edge) a.length (.base b.start) (store u k l r) (.base b.stop) z :=
    read_path (g := compile b.edge) h
  obtain ⟨v,hv,ht⟩ := (store_iff hu).mp h'
  exact ⟨v,hv,ht.summary⟩

theorem implement (h : b.Executes j u v) (hu : Fits n u) (hk : n+j ≤ k) (l r : Tail I A H) :
    Fits k v ∧ ∃ a, a.length ≤ j*(2*k+2) ∧
      (machine b).Exec (store u k l r) a (store v k l r) := by
  obtain ⟨t,_,_,ht⟩ := lift_path h hu
  have he := ht k hk
  obtain ⟨w,rfl,hw⟩ := write_path (he.run l r)
  obtain ⟨hv,i,_,hi,hi'⟩ := he.summary
  obtain rfl := (Logical.Run.unique_end b.branch b.last hi' h).1
  exact ⟨hv,w,hi,hw⟩


end Stability.Wire

