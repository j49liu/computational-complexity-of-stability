import Stability.AppendixA.Counter

/-! # Prefix separation and the primitive transitions -/
namespace Stability.Counter
open Exchange

variable {N : ℕ}

private theorem different {m n : ℕ} (h : m < n) (x y : Bits) :
    zeros m ++ (true :: x) ≠ zeros n ++ y := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => simp [zeros,List.replicate_succ]
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n => simpa [zeros,List.replicate_succ] using ih (n := n) (by omega)

private theorem length_eq {m n : ℕ} {x y : Bits}
    (h : zeros m ++ true :: x = zeros n ++ true :: y) : m = n := by
  rcases lt_trichotomy m n with he|he|he
  · exact (different he _ _ h).elim
  · exact he
  · exact (different he _ _ h.symm).elim

private theorem memory_eq {i j : Tag N} {x y : Bits}
    (h : memory i ++ x = memory j ++ y) : i = j := by
  simp only [memory,List.cons_append,List.append_assoc,List.cons.injEq] at h
  exact Tag.number_inj (length_eq h.2)

set_option maxHeartbeats 1200000 in
private theorem match_unique (P : Program N) (i j : Inst N) (x y u v : Bits)
    (h : before (table P i) (· ++ ·) x y = before (table P j) (· ++ ·) u v) : i = j := by
  cases i <;> cases j <;> simp [before,table] at h ⊢
  all_goals try exact h.1
  all_goals try exact memory_eq h.1
  · simp [den,zeros,List.replicate_succ] at h
  · simp [den,zeros,List.replicate_succ] at h
  · exact ⟨h.1,h.2.1.1⟩
  · rename_i _ _ m; exact different m.isLt _ _ h.2.2.symm
  · rename_i _ m _; exact different m.isLt _ _ h.2.2
  · exact ⟨h.1,Fin.ext (length_eq h.2.2)⟩

theorem deterministic (P : Program N) : Deterministic (FinStep (table P)) := by
  rintro _ _ _ ⟨i,x,y,rfl,rfl⟩ ⟨j,u,v,h,rfl⟩
  obtain rfl := match_unique P i j x y u v h
  simp [before] at h
  rw [h.1,h.2]

class Stack (S : Type) where
  ap : Bits → S → S
  empty : ∀ s, ap [] s = s
  assoc : ∀ a b s, ap (a ++ b) s = ap a (ap b s)

open Stack (ap)

instance : Stack Bits := ⟨(· ++ ·), fun _ => rfl,List.append_assoc⟩

instance : Stack Tape := ⟨Stream'.appendStream', fun _ => rfl,fun a b s => by simp⟩

variable {S : Type} [Stack S]

def z (m : ℕ) := ap (S := S) (zeros m)
def bit (b : Bool) := ap (S := S) [b]
abbrev one (s : S) := bit true s
abbrev nilbit (s : S) := bit false s
abbrev bar (m : ℕ) (s : S) := z m (one s)

@[simp] theorem z_zero (x : S) : z 0 x = x := Stack.empty x

theorem z_add (m n : ℕ) (x : S) : z m (z n x) = z (m+n) x := by
  simp only [z,zeros,← Stack.assoc,List.replicate_add]

theorem z_succ (n : ℕ) (x : S) : z (n+1) x = nilbit (z n x) := by
  rw [Nat.add_comm,← z_add]
  rfl

theorem saved (t : Tag N) (x : S) :
    ∃ l : S, ap (memory t) x = one l :=
  ⟨ap (zeros t.number ++ true :: zeros (width N - (t.number+2))) x,
    Stack.assoc [true] _ _⟩

abbrev Move (P : Program N) : Pair (State N) S → Pair (State N) S → Prop :=
  Step (table P) ap

abbrev Reach (P : Program N) := Relation.ReflTransGen (Move (S := S) P)

variable (P : Program N)

theorem fire (i : Inst N) (l r : S) :
    Reach P (before (table P i) ap l r) (after (table P i) ap l r) :=
  .single ⟨i,l,r,rfl,rfl⟩

end Stability.Counter

