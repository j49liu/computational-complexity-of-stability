import Stability.AppendixA.UnarySecond

/-! # Three reversible phases sharing one finite alphabet

The first routine checks the domain before exposing the first length.
The second exposes the padded length. Both leave a copy of the input.
The third overwrites the input and restores the remaining stacks. -/
namespace Stability.Unary
open Logical Counter.Print

abbrev Tag (m : ℕ) (Q : Type) := Token Q (Fin (m+1)) (Option Unit)
abbrev Memory (m : ℕ) (H : Type) := Mem (Slot (Fin (m+1))) (Option Unit) H

def visible (m : ℕ) (H : Type) (x y : ℕ) : Memory m H :=
  (Logical.pack false (data (ports m) (input m x)) (data (ports m) (input m y)) [],[])

theorem visible_value (m x y : ℕ) (H : Type) :
    (visible m H x y).1 (.bank true 0) = word (unary y) := by
  simp [visible,Logical.pack,data,ports,input]

variable {Q R H : Type} {m : ℕ} [Fintype Q] [Fintype R]

theorem clean (u : Algo Q (m+1)) (h : Tag m Q ↪ H) :
    ∃ (S : Type) (_ : Fintype S) (d : Device m S H),
      (∀ x y k, u.Computes (ports m) (input m x) (input m y) k →
        d.Executes (4*k+5*(y+1)+2) (start m H x) (visible m H x y)) ∧
      (∀ x k z, d.Executes k (start m H x) z →
        ∃ l w, u.Runs l (store (m+1) (Counter.loaded x)) w) := by
  obtain ⟨S,hS,d,hd,he⟩ := u.clean false h (ports m) (by simp [ports])
  refine ⟨S,hS,d,fun x y k hxy => ?_,fun x k z hz => ?_⟩
  · rw [← cost_input m y]
    exact hd _ _ _ hxy
  obtain ⟨l,w,hw⟩ := he (input m x) k z hz
  rw [input_store] at hw
  exact ⟨l,w,hw⟩

theorem replace (u : Algo Q (m+1)) (v : Algo R (m+1))
    (h : Tag m Q ↪ H) (h' : Tag m R ↪ H) :
    ∃ (S : Type) (_ : Fintype S) (d : Device m S H), ∀ x y t l,
      u.Computes (ports m) (input m x) (input m y) t →
      v.Computes (ports m) (input m y) (input m x) l →
      d.Executes (4*(t+l)+5*(x+1)+15*(y+1)+7) (start m H x) (start m H y) := by
  obtain ⟨S,hS,a,ha,_⟩ := u.clean false h (ports m) (by simp [ports])
  obtain ⟨T,hT,b,hb,_⟩ := v.clean true h' (ports m) (by simp [ports])
  obtain ⟨Z,hZ,d,hd⟩ := transfer (A := Unit) H (ports m) (by simp [ports])
  refine ⟨(S ⊕ T) ⊕ Z,inferInstance,(a.seq b.reverse).seq d,?_⟩
  intro x y t l he he'
  have hv := hb _ _ _ he'
  rw [show true = !false from rfl,pack_flip,pack_flip] at hv
  have hr := ((ha _ _ _ he).seq hv.reverse).seq (hd (input m y))
  rw [cost_input,cost_input,show 2*(5*(y+1))+1+1+(4*l+5*(x+1)+2+1+
    (4*t+5*(y+1)+2)) = 4*(t+l)+5*(x+1)+15*(y+1)+7 by omega] at hr
  exact hr

def mark (p : Printer) (x : ℕ) :=
  (dispatch p Ordered.forward x).map fun _ => index x

theorem mark_pr {p : Printer} (hp : Primrec₂ p) : Primrec (mark p) :=
  Primrec.option_map (g := fun x _ => index x)
    (dispatch_pr hp Ordered.forward_pr) (index_pr.comp .fst)

def Aligned (p : Printer) := ∀ j n, ∃ N, ∃ M : PortWalk.Tape.Machine (Fin N), p j n = matrix M

theorem labels_bound {p : Printer} (hp : Aligned p) {j n : ℕ} {x y : Ordered.Data}
    (h : Ordered.forward (p j n) x = some y) :
    label j n x ≤ capacity p j n ∧ label j n y ≤ capacity p j n ∧
      dispatch p Ordered.inverse (label j n y) = some (label j n x) := by
  obtain ⟨N,M,he⟩ := hp j n
  obtain ⟨hx,hy⟩ := capacity_bounds M he h
  exact ⟨hx,hy,(dispatch_at _ _ _ _ _ _).mpr (by rw [he,Ordered.inverse_iff,← he]; exact h)⟩

/-- The two exposed lengths and the update for one successful word. -/
def Stages {A B C : Type} (a : Device m A H) (b : Device m B H) (d : Device m C H)
    (K T j x y : ℕ) :=
  x ≤ T ∧ y ≤ T ∧ ∃ i l t, i+l+t ≤ K*(T+1) ∧
    a.Executes i (start m H x) (visible m H x j) ∧
    b.Executes l (start m H x) (visible m H x (j+T)) ∧
    d.Executes t (start m H x) (start m H y)

def Ready {A B C : Type} (a : Device m A H) (b : Device m B H) (d : Device m C H)
    (K : ℕ) (p : Printer) (c : Padding.Cost) :=
  (∀ x k z, a.Executes k (start m H x) z → ∃ y, dispatch p Ordered.forward x = some y) ∧
  ∀ j n x y, Ordered.forward (p j n) x = some y →
    Stages a b d K (Padding.clock c j n) j (label j n x) (label j n y)

end Stability.Unary
