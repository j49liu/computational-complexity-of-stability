import Stability.AppendixA.TransferPhysical

/-! # Decoding one track of an arbitrary physical tape

Read the right stack after its left marker. The first vacancy ends
the track, regardless of other tracks and of everything beyond that
vacancy. If there is no vacancy, return the empty list. The list of
symbols is reversed because the physical track starts at the bottom. -/
noncomputable section
namespace Stability.Transfer
open Stream' (cons)

variable {I A : Type}

namespace Decode

def cell (i : I) : Letter I A → Option A
  | .col c => c i
  | .left | .right => none

def track (i : I) (r : Word I A) : ℕ → Option A := fun k => cell i (r k)

/-- The list includes precisely the cells before the first vacancy. -/
def Initial : List A → (ℕ → Option A) → Prop
  | [], w => w 0 = none
  | a :: xs, w => w 0 = some a ∧ Initial xs (fun k => w (k+1))

theorem Initial.unique {xs ys : List A} {w : ℕ → Option A}
    (h : Initial xs w) (g : Initial ys w) : xs = ys := by
  induction xs generalizing ys w with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b ys =>
      simp only [Initial] at h g
      cases h.symm.trans g.1
  | cons a xs ih =>
    cases ys with
    | nil =>
      simp only [Initial] at h g
      cases g.symm.trans h.1
    | cons b ys =>
      simp only [Initial] at h g
      rw [Option.some.inj (h.1.symm.trans g.1),ih h.2 g.2]

theorem Initial.of_get {xs : List A} {w : ℕ → Option A}
    (h : ∀ k ≤ xs.length, w k = xs[k]?) : Initial xs w := by
  induction xs generalizing w with
  | nil => exact h 0 le_rfl
  | cons a xs ih =>
    rw [Initial]
    exact ⟨h _ (Nat.zero_le _), ih (fun k hk => h (k+1) (Nat.succ_le_succ hk))⟩

def block (w : ℕ → Option A) : List A := by
  classical
  exact if h : ∃ xs, Initial xs w then h.choose else []

theorem Initial.block_eq {xs : List A} {w : ℕ → Option A}
    (h : Initial xs w) : block w = xs := by
  have he : ∃ ys, Initial ys w := ⟨xs,h⟩
  simpa only [block,he,↓reduceDIte] using he.choose_spec.unique h

theorem Initial.has_stop {xs : List A} {w : ℕ → Option A} (h : Initial xs w) :
    w xs.length = none := by
  induction xs generalizing w with
  | nil => exact h
  | cons a xs ih =>
    rw [Initial] at h
    exact ih h.2

theorem block_infinite {w : ℕ → Option A} (h : ∀ k, w k ≠ none) : block w = [] := by
  have hn : ¬ ∃ xs, Initial xs w := fun ⟨xs,hx⟩ => h _ hx.has_stop
  simp [block,hn]

theorem Initial.front_append {i : I} {xs : List (Col I A)} {ys : List A} {r : Word I A}
    (h : Initial ys (track i r)) (hp : ∀ c ∈ xs, c i ≠ none) :
    Initial (xs.filterMap (fun c => c i) ++ ys) (track i (front xs r)) := by
  induction xs with
  | nil => exact h
  | cons c xs ih =>
    obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp (hp c (by simp))
    simp only [List.filterMap_cons,ha,List.cons_append,Initial,front]
    exact ⟨ha,ih (fun d hd => hp d (List.mem_cons_of_mem _ hd))⟩

theorem track_away (xs : List (Col I A)) (r : Word I A) {c d : Col I A} {j : I}
    (he : c j = d j) :
    track j (front xs (cons (.col c) r)) = track j (front xs (cons (.col d) r)) := by
  induction xs with
  | nil =>
    funext k
    cases k
    · exact he
    · rfl
  | cons a xs ih =>
    funext k
    cases k with
    | zero => rfl
    | succ k => exact congrFun ih k

theorem track_front (i : I) (xs : List (Col I A)) (r : Word I A) {k : ℕ} (hk : k < xs.length) :
    track i (front xs r) k = xs[k] i := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons c xs ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih (Nat.lt_of_succ_lt_succ hk)

end Decode

open Decode

def contents (x : Tape I A) (i : I) : List A :=
  match x.2 0 with
  | .left => (block (track i (fun k => x.2 (k+1)))).reverse
  | _ => []

theorem contents_left (l r : Word I A) (i : I) :
    contents (l,cons .left r) i = (block (track i r)).reverse := rfl

theorem contents_frame (s : I → List A) {n : ℕ}
    (hn : ∀ i, (s i).length < n) (l r : Word I A) :
    contents (frame (columns s n) l r) = s := by
  funext i
  have h : Initial (s i).reverse (track i (front (columns s n) (cons .right r))) := by
    apply Initial.of_get
    intro k hk
    rw [List.length_reverse] at hk
    have hk' := lt_of_le_of_lt hk (hn i)
    have hx : k < (columns s n).length := by simpa using hk'
    have he : (columns s n)[k] = row s k := by simp [columns]
    exact (track_front _ _ _ hx).trans (congrArg (fun c => c i) he)
  rw [frame,contents_left,h.block_eq,List.reverse_reverse]

variable [DecidableEq I]

theorem Writes.contents {i : I} {a : A} {x y : Tape I A} (h : Writes i a x y) :
    contents y = Logical.put (contents x) i a := by
  obtain ⟨xs,c,d,l,r,hp,hc,hd,rfl,rfl⟩ := h
  funext j
  by_cases he : j = i
  · subst j
    have hu : Initial [] (track i (cons (.col c) (cons (.col d) r))) := hc
    have hv : Initial [a] (track i (cons (.col (insert c i a)) (cons (.col d) r))) := by
      rw [Initial]
      exact ⟨show insert c i a i = some a from by simp [insert],hd⟩
    rw [Logical.put_at,contents_left,contents_left,(hu.front_append hp).block_eq,
      (hv.front_append hp).block_eq,List.append_nil,List.reverse_append]
    rfl
  rw [Logical.put_away _ he,contents_left,contents_left,
    track_away xs _ (show insert c i a j = c j by simp [insert,he])]

end Stability.Transfer
