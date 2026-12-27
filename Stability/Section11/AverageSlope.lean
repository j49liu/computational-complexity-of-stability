import Stability.Section11.AverageInputs

/-! Print a pair of rows for the value and the derivative along
the given polynomial field. Real parameters stay fixed in differentiation. -/
noncomputable section
namespace Stability.Average.Words
open Plane Pad Power
variable {n : ℕ}

open QE (Env Row outside ind mul)

abbrev Pair := Row × Row

def add (p q : Pair) : Pair := (p.1 ++ q.1,p.2 ++ q.2)
def times (p q : Pair) : Pair :=
  (mul p.1 q.1,mul p.1 q.2 ++ mul q.1 p.2)
def letter (G : Columns n) (i : Letter n) : Pair := (ind i.val,G i)
def product (G : Columns n) (l : Word n) : Pair :=
  l.foldr (fun i q => times (letter G i) q) (QE.one,[])
def piece (G : Columns n) (l : Word n) := times (product G l) (ind (slot l),[])
def total (G : Columns n) (l : List (Word n)) : Pair :=
  l.foldr (fun u q => add (piece G u) q) ([],[])
def candidate (n : ℕ) (w : Prefix) := total (columns n w) (through n (order w))

def Correct (ρ : Env) (F : Space n → Space n) (p : Pair) (f : Space n → ℝ) :=
  Differentiable ℝ f ∧ ∀ τ, outside (box n) ρ τ →
    QE.read τ p.1 = f (state n τ) ∧ QE.read τ p.2 = slope f F (state n τ)

variable {ρ : Env} {F : Space n → Space n} {p q : Pair} {f g : Space n → ℝ}

theorem Correct.constant {r : Row} {c : ℝ}
    (h : ∀ τ, outside (box n) ρ τ → QE.read τ r = c) :
    Correct ρ F (r,[]) (fun _ => c) := by
  exact ⟨differentiable_const _,fun τ hτ =>
    ⟨h τ hτ,by simp [slope,fderiv_fun_const,QE.read_nil]⟩⟩

theorem Correct.add (hp : Correct ρ F p f) (hq : Correct ρ F q g) :
    Correct ρ F (add p q) (fun x => f x + g x) := by
  refine ⟨hp.1.add hq.1,fun τ hτ => ?_⟩
  obtain ⟨h,k⟩ := hp.2 τ hτ
  obtain ⟨a,b⟩ := hq.2 τ hτ
  simp only [Words.add,QE.read_add,h,k,a,b,slope,fderiv_fun_add (hp.1 _) (hq.1 _),
    add_apply,and_self]

theorem Correct.times (hp : Correct ρ F p f) (hq : Correct ρ F q g) :
    Correct ρ F (times p q) (fun x => f x * g x) := by
  refine ⟨hp.1.mul hq.1,fun τ hτ => ?_⟩
  obtain ⟨h,k⟩ := hp.2 τ hτ
  obtain ⟨a,b⟩ := hq.2 τ hτ
  simp only [Words.times,QE.read_add,QE.read_mul,h,k,a,b,slope,fderiv_fun_mul (hp.1 _) (hq.1 _),
    add_apply,smul_apply,smul_eq_mul,and_self]

variable (ρ : Env) (w : Prefix)

theorem letter_spec (i : Letter n) :
    Correct ρ (table n w) (letter (columns n w) i) (coord i) := by
  refine ⟨(coord i).differentiable,fun τ _ => ?_⟩
  simp [letter,slope,column_spec,coord_state,ContinuousLinearMap.fderiv]

theorem product_spec (u : Word n) :
    Correct ρ (table n w) (product (columns n w) u) (wordValue u) := by
  induction u with
  | nil =>
    have he : wordValue (n := n) [] = fun _ => (1:ℝ) := by funext x; simp [wordValue]
    rw [he]
    exact Correct.constant (fun _ _ => QE.read_one _)
  | cons i u ih =>
    have he : wordValue (i::u) = fun x => coord i x * wordValue u x := by
      funext x
      simp [wordValue]
    rw [he]
    exact (letter_spec ρ w i).times ih

theorem piece_spec (u : Word n) :
    Correct ρ (table n w) (piece (columns n w) u)
      (fun x => wordValue u x * values n ρ u) := by
  apply (product_spec ρ w u).times
  apply Correct.constant
  intro τ ht
  rw [QE.read_ind,values]
  exact outside_main ht (by unfold slot; omega)

theorem total_spec (l : List (Word n)) :
    Correct ρ (table n w) (total (columns n w) l)
      (fun x => (l.map (fun u => wordValue u x * values n ρ u)).sum) := by
  induction l with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    exact Correct.constant (fun _ _ => QE.read_nil _)
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (piece_spec ρ w i).add ih

theorem candidate_spec (n : ℕ) : Correct ρ (table n w) (candidate n w)
    (expr (values n ρ) (order w)) := total_spec ρ w _

end Stability.Average.Words
