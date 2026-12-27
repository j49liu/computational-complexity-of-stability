import Stability.AppendixA.TransferInversionScan

/-! # Every return to a base state implements a full logical instruction

The graph may be nondeterministic. No assumptions are made on the two
input streams, even on the presence of a right marker. In particular a
blocked access cannot create a spurious visit to a base state. -/
namespace Stability.Transfer
open Stream' (cons)

variable {Q I A : Type} [DecidableEq I] {g : Graph Q I A}
  {n : ℕ} {q t : Q} {l r : Word I A} {i : I} {p : Bool} {x y : Tape I A}

/-- The time of the instruction includes both visits to the left marker.
The prefix in this definition is the part occupied in the shorter stack. -/
inductive Instruction : Op I A → Tape I A → Tape I A → ℕ → Prop
  | idle {x : Tape I A} : Instruction .idle x x 1
  | push {i : I} {a : A} {xs : List (Col I A)} {c d : Col I A} {l r : Word I A}
      (hx : ∀ w ∈ xs, w i ≠ none) (hc : c i = none) (hd : d i = none) :
      Instruction (.use true i a)
        (l,cons .left (front xs (cons (.col c) (cons (.col d) r))))
        (l,cons .left (front xs (cons (.col (insert c i a)) (cons (.col d) r))))
        (2*xs.length+6)
  | pop {i : I} {a : A} {xs : List (Col I A)} {c d : Col I A} {l r : Word I A}
      (hx : ∀ w ∈ xs, w i ≠ none) (hc : c i = none) (hd : d i = none) :
      Instruction (.use false i a)
        (l,cons .left (front xs (cons (.col (insert c i a)) (cons (.col d) r))))
        (l,cons .left (front xs (cons (.col c) (cons (.col d) r))))
        (2*xs.length+6)

theorem Instruction.physical {u : Op I A} (h : Instruction u x y n) : Physical u x y := by
  cases h with
  | idle => exact rfl
  | push hx hc hd | pop hx hc hd => exact ⟨_,_,_,_,_,hx,hc,hd,rfl,rfl⟩

theorem Instruction.positive {u : Op I A} (h : Instruction u x y n) : 0 < n := by
  cases h <;> omega

/-- The scan has already crossed the left marker and a reversed prefix
of occupied columns. Count those transfers when reconstructing its time. -/
theorem invert_scan {xs : List (Col I A)} (hx : ∀ w ∈ xs, w i ≠ none)
    (h : Run g n (.scan true q i p) (front xs (cons .left l),r) (.base t) y) :
    ∃ u a z k m, n+xs.length+1 = k+m ∧ g q (.use p i a) u ∧
      Instruction (.use p i a) (l,cons .left (front xs.reverse r)) z m ∧
      Run g k (.base u) z (.base t) y := by
  induction n generalizing xs r with
  | zero => cases h
  | succ n ih =>
    cases h with
    | cons e a h =>
      cases e with
      | @next _ _ _ c hc =>
        obtain ⟨s,rfl,rfl⟩ := a.right_inv
        have hxs : ∀ w ∈ c :: xs, w i ≠ none := by
          intro w hw
          rcases List.mem_cons.mp hw with rfl|hw
          · exact hc
          exact hx w hw
        obtain ⟨u,b,z,k,m,hn,he,hi,hp⟩ := ih hxs h
        rw [List.reverse_cons,front_append] at hi
        rw [List.length_cons] at hn
        exact ⟨u,b,z,k,m,by omega,he,hi,hp⟩
      | @push _ _ b u c e hc =>
        obtain ⟨s,rfl,rfl⟩ := a.right_inv
        obtain ⟨d,w,v,hd,rfl,hv,hh⟩ := h.checked
        obtain ⟨k,hk,hp⟩ := Run.finish (xs := insert c i b :: xs) hh
        rw [List.reverse_cons,front_append] at hp
        simp only [List.length_cons] at hk
        refine ⟨u,b,_,k,2*xs.reverse.length+6,?_,e,
          .push (xs := xs.reverse) (fun _ he => hx _ (List.mem_reverse.mp he)) hc hd,hp⟩
        rw [List.length_reverse]
        omega
      | @look _ _ d hd =>
        obtain ⟨s,rfl,rfl⟩ := a.right_inv
        obtain ⟨v,hv,hh⟩ := h.looked
        cases hh with
        | cons ep ap hh =>
          cases ep with
          | @pop _ _ b u c e hc =>
            cases xs with
            | nil =>
              obtain ⟨he,_⟩ := ap.left_inv
              cases he
            | cons w xs =>
              obtain ⟨he,rfl⟩ := ap.left_inv
              obtain rfl := Letter.col.inj he
              obtain ⟨k,hk,hp⟩ := hh.finish
              rw [List.reverse_cons,front_append,List.length_cons]
              have hx' : ∀ z ∈ xs.reverse, z i ≠ none :=
                fun z hz => hx z (List.mem_cons_of_mem _ (List.mem_reverse.mp hz))
              refine ⟨u,b,_,k,2*xs.reverse.length+6,?_,e,.pop hx' hc hd,hp⟩
              rw [List.length_reverse]
              omega

theorem Run.invert_time (h : Run g n (.base q) x (.base t) y) :
    (q = t ∧ x = y ∧ n = 0) ∨ ∃ u c z k m, n = k+m ∧ g q c u ∧
      Instruction c x z m ∧ Run g k (.base u) z (.base t) y := by
  cases h with
  | nil => exact .inl ⟨rfl,rfl,rfl⟩
  | cons e a h =>
    cases e with
    | stay he =>
      cases a
      exact .inr ⟨_,_,_,_,_,rfl,he,.idle,h⟩
    | enter _ =>
      cases a
      obtain ⟨u,b,z,k,m,hk,he,hi,hp⟩ := invert_scan (xs := []) (by simp) h
      exact .inr ⟨u,_,z,k,m,hk,he,hi,hp⟩

theorem Run.invert (h : Run g n (.base q) x (.base t) y) :
    (q = t ∧ x = y ∧ n = 0) ∨
      ∃ u c z k, k < n ∧ g q c u ∧ Physical c x z ∧ Run g k (.base u) z (.base t) y := by
  rcases h.invert_time with h | ⟨u,c,z,k,m,rfl,he,hi,hp⟩
  · exact .inl h
  exact .inr ⟨u,c,z,k,Nat.lt_add_of_pos_right hi.positive,he,hi.physical,hp⟩

theorem Run.splits (g : Graph Q I A) :
    ∀ ⦃n q x t y⦄, Run g n (.base q) x (.base t) y →
      (q = t ∧ x = y) ∨
      ∃ u c z k, k < n ∧ g q c u ∧ Physical c x z ∧ Run g k (.base u) z (.base t) y := by
  intro n q x t y h
  exact h.invert.imp_left (fun h => ⟨h.1,h.2.1⟩)

end Stability.Transfer
