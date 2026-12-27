import Stability.Section09.DiagonalGraph

/-! # A fixed diagonal system for the enumerable relation U -/
noncomputable section
namespace Stability.Reward.Arithmetic
open MvPolynomial
variable {ι J K : Type}

open Rates.Universal OAI.SingleFold

theorem System.zero (p : MvPolynomial ι ℤ) : System (fun x => eval x p = 0) := by
  let j : ι ⊕ Unit := .inr ()
  have h := (Graph.all p _ Sum.inl j).both (System.equation (.input j) (.constant 0))
  apply h.eliminate.congr
  intro x
  change (∃ y : Assignment Unit, y () = eval x p ∧ y () = 0) ↔ eval x p = 0
  exact ⟨fun ⟨_,a,b⟩ => a.symm.trans b,fun hx => ⟨0,hx.symm,rfl⟩⟩

def target : Set (Fin 2 → ℕ) := {p | U (p 0) (p 1)}

theorem enumerable_target : REPred (fun p => p ∈ target) := by
  have h : Primrec (fun p : Fin 2 → ℕ => (p 0,p 1)) :=
    (Primrec.fin_app.comp .id (.const 0)).pair (Primrec.fin_app.comp .id (.const 1))
  have hu : REPred (fun q : ℕ × ℕ => U q.1 q.2) := enumerable
  have h' := Partrec.comp hu h.to_comp
  exact h'

variable {m : ℕ}

abbrev Hidden (m : ℕ) := Fin m × Fin 4

def polynomial (p : MvPolynomial (Fin 2 ⊕ Fin m) ℤ) :
    MvPolynomial (Fin 2 ⊕ Hidden m) ℤ :=
  bind₁ (Sum.elim (fun i => X (Sum.inl i))
    (fun j => ∑ l, X (Sum.inr (j,l)) ^ 2)) p

theorem polynomial_eq (p : MvPolynomial (Fin 2 ⊕ Fin m) ℤ)
    (a : Fin 2 → ℕ) (x : Assignment (Hidden m)) :
    eval (Sum.elim (fun i => (a i : ℤ)) x) (polynomial p) =
      evalNat p a (fun j => Rows.value (fun l => x (j,l))) := by
  let g : Fin 2 ⊕ Fin m → MvPolynomial (Fin 2 ⊕ Hidden m) ℤ :=
    Sum.elim (fun i => X (Sum.inl i)) (fun j => ∑ l, X (Sum.inr (j,l)) ^ 2)
  let z := Sum.elim (fun i => (a i : ℤ)) x
  change eval₂Hom (RingHom.id ℤ) z (bind₁ g p) = _
  rw [eval₂Hom_bind₁]
  change eval (fun i => eval z (g i)) p = eval _ p
  congr 2
  funext i
  rcases i with i|j
  · simp [g,z]
  · simp [Rows.value,g,z]

theorem index_system :
    ∃ P : Assignment (Fin 2) → Prop, System P ∧
      ∀ e j : ℕ, P ![(e:ℤ),j] ↔ U e j := by
  obtain ⟨m,_,p,hp⟩ := OAI.SingleFold.main 2 (by decide) target enumerable_target
  refine ⟨_,(System.zero (polynomial p)).eliminate,fun e j => ?_⟩
  let a : Fin 2 → ℕ := ![e,j]
  have ha : ![(e:ℤ),j] = fun i => (a i : ℤ) := by funext i; fin_cases i <;> rfl
  change (∃ y, eval (Sum.elim ![(e:ℤ),j] y) (polynomial p) = 0) ↔ a ∈ target
  rw [ha,(hp a).1]
  constructor
  · rintro ⟨x,hx⟩
    rw [polynomial_eq] at hx
    exact ⟨_,hx⟩
  rintro ⟨y,hy⟩
  choose x hx using fun j => Rows.onto (y j)
  refine ⟨fun z => x z.1 z.2,?_⟩
  rw [polynomial_eq]
  simpa only [hx] using hy

end Stability.Reward.Arithmetic
