import Stability.Section11.AverageWordForms
import Stability.Section11.QEZeros

/-! Coordinates and parameters for the finite Lyapunov inequalities. -/
noncomputable section
namespace Stability.Average.Words
open Plane Pad Power
variable {n : ℕ}

open Endpoint
open QE (Row Env outside point read ind)

abbrev Prefix := ℕ × List ℕ
abbrev Columns (n : ℕ) := Letter n → Row
def order (w : Prefix) := 2*(w.1+1)
def entries (n : ℕ) (w : Prefix) : Poly.Table n :=
  (List.range (cut n (order w+1))).map fun j => (enumerate n j,use n w.2 j)
def columns (n : ℕ) (w : Prefix) : Columns n :=
  fun i => QE.convert (Code.ofTable (entries n w) i)
def state (n : ℕ) (ρ : Env) := sep n (point (n+2) ρ)

theorem order_pr : Primrec order :=
  Primrec.nat_mul.comp (.const 2) (Primrec.succ.comp .fst)

theorem entries_pr (n : ℕ) : Primrec (entries n) :=
  Primrec.list_map (g := fun (w : Prefix) j => (enumerate n j,use n w.2 j))
    (Primrec.list_range.comp ((cut_pr n).comp (Primrec.succ.comp order_pr)))
    (((enumerate_pr n).comp .snd).pair (use_pr n (Primrec.snd.comp .fst) .snd)).to₂

theorem columns_pr (n : ℕ) : Primrec (columns n) :=
  tuple_pr fun i => (QE.convert_pr _).comp
    (Primrec.fin_app.comp ((Code.ofTable_pr n).comp (entries_pr n)) (.const i))

theorem entries_spec (w : Prefix) (x : Space n) : Poly.eval (entries n w) x = table n w x := by
  simp only [Poly.eval,entries,List.map_map,Function.comp_def,
    ← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  rfl

theorem coord_state (ρ : Env) (i : Letter n) : coord i (state n ρ) = ρ i.val := by
  rw [coord_apply,state,(sep n).symm_apply_apply]
  rfl

theorem column_spec (w : Prefix) (ρ : Env) (i : Letter n) :
    QE.read ρ (columns n w i) = coord i (table n w (state n ρ)) := by
  have h := Code.realization (entries n w) (state n ρ) i
  rw [entries_spec] at h
  rw [columns,QE.convert_spec,coord_apply,h]
  simp only [state,(sep n).symm_apply_apply,Code.system]

def slot (w : Word n) := n + 4 + Encodable.encode w
def values (n : ℕ) (ρ : Env) : Scalars n := fun w => ρ (slot w)
def box (n : ℕ) := List.range (n+2)

theorem slot_pr (n : ℕ) : Primrec (slot (n := n)) :=
  Primrec.nat_add.comp (.const _) .encode

theorem assign (c : Scalars n) (a r : ℝ) :
    ∃ ρ : Env, values n ρ = c ∧ ρ (n+2) = a ∧ ρ (n+3) = r := by
  have hi : Function.Injective (slot (n := n)) := by
    intro i j he
    exact Encodable.encode_injective (Nat.add_left_cancel he)
  let g := Function.extend slot c (fun _ => 0)
  refine ⟨fun i => if i = n+2 then a else if i = n+3 then r else g i,?_,by simp,by simp⟩
  funext w
  have he : n+4 ≤ slot w := Nat.le_add_right _ _
  simpa only [values,ite_eq_right (show slot w ≠ n+2 by omega),
    ite_eq_right (show slot w ≠ n+3 by omega)] using hi.extend_apply c (fun _ => 0) w

theorem outside_main {ρ τ : Env} (h : outside (box n) ρ τ) {i : ℕ} (hi : n+2 ≤ i) :
    τ i = ρ i := h i (by simpa [box] using hi)

theorem set_state (ρ : Env) (x : Space n) :
    ∃ τ, outside (box n) ρ τ ∧ state n τ = x := by
  obtain ⟨τ,hτ,he⟩ := QE.extend ρ ((sep n).symm x)
  exact ⟨τ,hτ,by rw [state,he,(sep n).apply_symm_apply]⟩

end Stability.Average.Words
