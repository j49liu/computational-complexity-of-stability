import Stability.Section11.AverageIndex
import Stability.Section11.QEFeasible

/-! Enumerate words of a given length over the coordinate alphabet.
They index the independent real coefficients of a multilinear map. -/
noncomputable section
namespace Stability.Average.Words
open Plane Pad Power
variable {n : ℕ}

abbrev Letter (n : ℕ) := Fin (n+2)
abbrev Word (n : ℕ) := List (Letter n)
abbrev Scalars (n : ℕ) := Word n → ℝ

def step (l : List (Word n)) :=
  (Finset.univ : Finset (Letter n)).toList.flatMap fun i => l.map (i :: ·)

def words (n d : ℕ) : List (Word n) := step^[d] [[]]
def through (n m : ℕ) := (List.range (m+1)).flatMap (words n)

theorem step_pr (n : ℕ) : Primrec (step (n := n)) :=
  Primrec.list_flatMap (g := fun (l : List (Word n)) i => l.map (i :: ·))
    (.const Finset.univ.toList)
    (Primrec.list_map (g := fun z w => z.2 :: w) .fst
      (Primrec.list_cons.comp (Primrec.snd.comp .fst) .snd).to₂).to₂

theorem words_pr (n : ℕ) : Primrec (words n) :=
  Primrec.nat_iterate (h := fun _ => step (n := n)) .id (.const _)
    ((step_pr n).comp .snd).to₂

theorem through_pr (n : ℕ) : Primrec (through n) :=
  Primrec.list_flatMap (g := fun _ => words n) (Primrec.list_range.comp .succ)
    ((words_pr n).comp .snd).to₂

theorem flat_sum {α β : Type} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun i => ((f i).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons i l h => simp [h]

theorem words_sum (d : ℕ) (f : Word n → ℝ) :
    ((words n d).map f).sum = ∑ u : Fin d → Letter n, f (List.ofFn u) := by
  induction d generalizing f with
  | zero => simp [words]
  | succ d ih =>
    have hs : words n (d+1) = step (words n d) := Function.iterate_succ_apply' _ _ _
    rw [hs,step,flat_sum,← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]
    rw [← (Fin.consEquiv (fun _ : Fin (d+1) => Letter n)).sum_comp
      (fun u => f (List.ofFn u)),Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [List.map_map,ih]
    apply Finset.sum_congr rfl
    intro u _
    simp [List.ofFn_succ,Fin.consEquiv_apply]

theorem through_sum (m : ℕ) (f : Word n → ℝ) :
    ((through n m).map f).sum =
      ∑ d ∈ Finset.range (m+1), ∑ u : Fin d → Letter n, f (List.ofFn u) := by
  rw [through,flat_sum,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  exact Finset.sum_congr rfl fun i _ => words_sum i f

end Stability.Average.Words
