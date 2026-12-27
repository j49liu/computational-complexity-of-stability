import Stability.AppendixA.CounterReduction

/-! # Consecutive state and rule numbers for the compiler

Each state contributes two rows, first for false and then for true.
Each row gives the enable bit, the target state number, the symbol
to write, and the direction. All symbolic labels are resolved before
printing the final table.
-/

namespace Stability.Counter.Print

open PortWalk PortWalk.Tape Rates.Universal

abbrev Transition := Bool × ℕ × Bool × Fin 3

def transition {N : ℕ} (M : Machine (Fin N)) (i : Fin N) (b : Bool) : Transition :=
  (M.enabled (i,b),(M.target (i,b)).val,M.write (i,b),M.move (i,b))

def matrix {N : ℕ} (M : Machine (Fin N)) : List Transition :=
  (List.finRange N).flatMap (fun i => [transition M i false,transition M i true])

theorem matrix_length {N : ℕ} (M : Machine (Fin N)) : (matrix M).length = 2*N := by
  have h : ∀ s : List (Fin N),
      (s.flatMap (fun i => [transition M i false,transition M i true])).length = 2*s.length := by
    intro s
    induction s with
    | nil => rfl
    | cons i s ih => rw [List.flatMap_cons,List.length_append,ih];simp;omega
  simpa [matrix] using h (List.finRange N)

def address (l : List Row) (i n : ℕ) : ℕ :=
  let k := (l.map Prod.fst).idxOf n
  if k < l.length then k else i

def cell (b : Bool) (l : List Row) (i : ℕ) : Transition :=
  let r := l.getD i default
  (r.2.1,address l i (if b then r.2.2.2.2.2.2 else r.2.2.2.2.2.1),
    (if b then r.2.2.2.2.1 else r.2.2.2.1),r.2.2.1)

def serial (l : List Row) : List Transition :=
  (List.range l.length).flatMap (fun i => [cell false l i,cell true l i])

theorem address_eq (l : List Row) (i : Fin l.length) (n : ℕ) :
    address l i n = (resolve l i n).val := by
  unfold address resolve
  dsimp
  split_ifs <;> rfl

theorem cell_eq (b : Bool) (l : List Row) (i : Fin l.length) :
    cell b l i = transition (decode l) i b := by
  have e : l.getD i default = l.get i := by
    simp [List.getD_eq_getElem?_getD,i.isLt]
  unfold cell
  rw [e]
  simp only [address_eq]
  rfl

theorem serial_eq (l : List Row) : serial l = matrix (decode l) := by
  rw [serial,flat_range,matrix]
  simp only [cell_eq]

theorem address_pr {A : Type} [Primcodable A] {l : A → List Row} {i n : A → ℕ}
    (hl : Primrec l) (hi : Primrec i) (hn : Primrec n) :
    Primrec (fun x => address (l x) (i x) (n x)) := by
  have hh := Primrec.list_map (g := fun _ => Prod.fst) hl (Primrec.fst.comp .snd)
  have hk := Primrec.list_idxOf.comp hn hh
  exact Primrec.ite (Primrec.nat_lt.comp hk (Primrec.list_length.comp hl)) hk hi

theorem cell_pr (b : Bool) : Primrec₂ (cell b) := by
  have h : Primrec (fun x : List Row × ℕ => x.1.getD x.2 default) :=
    Primrec.list_getD default
  have ha := Primrec.snd.comp h
  have hd := Primrec.snd.comp ha
  have hw := Primrec.snd.comp hd
  have hw' := Primrec.snd.comp hw
  have ht := Primrec.snd.comp hw'
  have en := Primrec.fst.comp ha
  have dir := Primrec.fst.comp hd
  cases b
  · exact en.pair ((address_pr .fst .snd (Primrec.fst.comp ht)).pair ((Primrec.fst.comp hw).pair dir))
  · exact en.pair ((address_pr .fst .snd (Primrec.snd.comp ht)).pair ((Primrec.fst.comp hw').pair dir))

theorem serial_pr : Primrec serial :=
  Primrec.list_flatMap (g := fun l i => [cell false l i,cell true l i])
    (Primrec.list_range.comp .list_length)
    (Primrec.list_cons.comp (cell_pr false) (Primrec.list_cons.comp (cell_pr true) (.const [])))

/-- The output is the entire transition table in consecutive order, with
two entries per state. The port walk uses this same finite machine. -/
theorem numbered_compiler :
    ∃ C : ℕ → ℕ → List Transition, Primrec₂ C ∧
      ∀ j n, ∃ N : ℕ, 0 < N ∧ ∃ M : Machine (Fin N),
        C j n = matrix M ∧
        ((∃ x, Infinite M.run x) ↔ ¬U j n) ∧
        ((∃ p, TwoSided M.ports.step p) ↔ ¬U j n) := by
  obtain ⟨w,hw,h⟩ := uniform_compiler
  refine ⟨fun j n => serial (w j n),serial_pr.comp hw,fun j n => ?_⟩
  exact ⟨_,(h j n).1,decode (w j n),serial_eq _,(h j n).2⟩

end Stability.Counter.Print
