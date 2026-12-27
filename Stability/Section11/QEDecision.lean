import Stability.Section11.QEProjection

/-! A quantified block permits precisely the assignments that agree
outside the selected indices. At the end all free variables can be
evaluated at one. -/
noncomputable section
namespace Stability.QE
open Scalar.Numeric PlanarHgas.Sturm


def outside (l : List ℕ) (ρ τ : Env) := ∀ i, i ∉ l → τ i = ρ i

def every (l : List ℕ) (u : DNF) : DNF := l.foldr universal u
def someOf (l : List ℕ) (u : DNF) := opposite (every l (opposite u))

theorem holds_every (ρ : Env) (l : List ℕ) (u : DNF) :
    holds ρ (every l u) ↔ ∀ τ, outside l ρ τ → holds τ u := by
  induction l generalizing ρ with
  | nil =>
    constructor
    · intro h τ hτ
      have he : τ = ρ := funext (fun i => hτ i (by simp))
      exact he.symm ▸ h
    exact fun h => h ρ (fun _ _ => rfl)
  | cons i l ih =>
    change holds ρ (universal i (every l u)) ↔ _
    simp only [holds_universal,ih]
    constructor
    · intro h τ hτ
      apply h (τ i) τ
      intro j hj
      by_cases he : j = i
      · simp [he]
      rw [Function.update_of_ne he]
      exact hτ j (by simp [he,hj])
    intro h x τ hτ
    apply h τ
    intro j hj
    simp only [List.mem_cons,not_or] at hj
    rw [hτ j hj.2,Function.update_of_ne hj.1]

theorem holds_someOf (ρ : Env) (l : List ℕ) (u : DNF) :
    holds ρ (someOf l u) ↔ ∃ τ, outside l ρ τ ∧ holds τ u := by
  simp only [someOf,holds_opposite,holds_every]
  push Not
  rfl

theorem every_pr : Primrec₂ every :=
  Primrec.list_foldr (h := fun (_ : List ℕ × DNF) (t : ℕ × DNF) => universal t.1 t.2)
    .fst .snd (universal_pr.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂

theorem someOf_pr : Primrec₂ someOf :=
  (opposite_pr.comp (every_pr.comp .fst (opposite_pr.comp .snd))).to₂

def close : Env := fun _ => 1
def total (p : Row) := p.foldr (fun a s => addQ a.2 s) (natQ 0)

theorem total_spec (p : Row) : val (total p) = read close p := by
  induction p with
  | nil => simp [total,read_nil]
  | cons a p ih =>
    change val (addQ a.2 (total p)) = _
    have hx : (a.1.map close).prod = 1 := List.prod_map_one
    simp [ih,mono,hx]

theorem total_pr : Primrec total :=
  Primrec.list_foldr (h := fun (_ : Row) (t : Term × QCode) => addQ t.1.2 t.2)
    .id (.const _) (addQ_pr.comp (Primrec.snd.comp (Primrec.fst.comp .snd))
      (Primrec.snd.comp .snd)).to₂

def signQ (q : QCode) : ℤ :=
  if ltQ q (natQ 0) then -1 else if ltQ (natQ 0) q then 1 else 0

theorem signQ_spec (q : QCode) : signQ q = sgn (val q) := by
  unfold signQ
  rcases lt_trichotomy (val q) 0 with h|h|h
  · simp [ltQ_iff,h,sgn_neg h]
  · simp [ltQ_iff,h]
  · simp [ltQ_iff,h,h.not_gt,sgn_pos h]

theorem signQ_pr : Primrec signQ :=
  Primrec.ite (ltQ_pr.comp .id (.const _)) (.const _)
    (Primrec.ite (ltQ_pr.comp (.const _) .id) (.const _) (.const _))

theorem check_atom : PrimrecPred (fun a : Atom => sgn (read close a.1) = a.2) := by
  apply (Primrec.eq.comp (signQ_pr.comp (total_pr.comp .fst)) .snd).of_eq
  intro a
  rw [signQ_spec,total_spec]

theorem check_clause : PrimrecPred (sat close) := by
  have h : PrimrecRel (fun a : Atom => fun _ : ℕ => sgn (read close a.1) = a.2) :=
    check_atom.comp .fst
  exact h.forall_mem_list.comp .id (.const 0)

theorem check : PrimrecPred (holds close) := by
  have h : PrimrecRel (fun g : Clause => fun _ : ℕ => sat close g) :=
    check_clause.comp .fst
  exact h.exists_mem_list.comp .id (.const 0)

end Stability.QE
