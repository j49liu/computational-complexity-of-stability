import Stability.Section11.QESparse

/-! Isolation and uniqueness of the common zero at the origin.
All polynomial degrees and list lengths can vary with the input. -/
noncomputable section
namespace Stability.QE
open Scalar.Numeric PlanarHgas.Sturm

open Endpoint
variable {m : ℕ}

def sq (m : ℕ) := convert (Code.energyCode m)
def impliesZero (l : Code.Equations m) := opposite (equations l) ++ atom (sq m) 0

def only (l : Code.Equations m) := every (List.range m) (impliesZero l)
def alone (l : Code.Equations m) :=
  project m (meet (atom (ind m) 1)
    (every (List.range m) (opposite (atom (ind m ++ neg (sq m)) 1) ++ impliesZero l)))

theorem sq_spec (ρ : Env) (m : ℕ) :
    read ρ (sq m) = ∑ i, point m ρ i ^ 2 := by
  have he : Code.poly (Code.energyCode m) = energy m := (Code.onto (energy m)).choose_spec
  rw [sq,convert_spec,he,eval_energy]

theorem zero_iff (w : Point m) : (∑ i, w i ^ 2) = 0 ↔ w = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (w i))]
  simp [funext_iff]

theorem impliesZero_spec (ρ : Env) (l : Code.Equations m) :
    holds ρ (impliesZero l) ↔ (Code.Common l (point m ρ) → point m ρ = 0) := by
  rw [impliesZero,holds_union,holds_opposite,equations_spec,holds_atom,sign_zero,sq_spec,
    zero_iff,imp_iff_not_or]

theorem extend (ρ : Env) (w : Point m) :
    ∃ τ, outside (List.range m) ρ τ ∧ point m τ = w := by
  refine ⟨fun i => if h : i < m then w ⟨i,h⟩ else ρ i,?_,?_⟩
  · intro i hi
    exact dite_eq_right (show ¬i < m by simpa using hi)
  funext i
  simp [point,i.isLt]

theorem only_spec (ρ : Env) (l : Code.Equations m) :
    holds ρ (only l) ↔ Code.Only l := by
  simp only [only,holds_every,impliesZero_spec]
  refine ⟨fun h w => ?_,fun h τ _ => h _⟩
  obtain ⟨τ,hτ,rfl⟩ := extend ρ w
  exact h τ hτ

theorem alone_spec (ρ : Env) (l : Code.Equations m) :
    holds ρ (alone l) ↔ Code.Alone l := by
  have ha (τ : Env) :
      holds τ (opposite (atom (ind m ++ neg (sq m)) 1) ++ impliesZero l) ↔
        ((∑ i, point m τ i ^ 2) < τ m → Code.Common l (point m τ) → point m τ = 0) := by
    simp only [holds_union,holds_opposite,holds_atom,read_add,read_ind,read_neg,sq_spec,
      sign_pos,← sub_eq_add_neg,sub_pos,impliesZero_spec]
    exact (imp_iff_not_or).symm
  simp only [alone,holds_project,holds_meet,holds_atom,read_ind,sign_pos,
    Function.update_self,holds_every,ha]
  constructor
  · rintro ⟨b,hb,h⟩
    refine ⟨b,hb,fun w => ?_⟩
    obtain ⟨τ,hτ,rfl⟩ := extend (Function.update ρ m b) w
    have he := hτ m (by simp)
    rw [Function.update_self] at he
    rw [← he]
    exact h τ hτ
  rintro ⟨b,hb,h⟩
  refine ⟨b,hb,fun τ hτ => ?_⟩
  rw [hτ m (by simp),Function.update_self]
  exact h _

theorem impliesZero_pr (m : ℕ) : Primrec (impliesZero (m := m)) :=
  Primrec.list_append.comp (opposite_pr.comp (equations_pr m)) (.const _)

theorem only_pr (m : ℕ) : Primrec (only (m := m)) :=
  every_pr.comp (.const _) (impliesZero_pr m)

theorem alone_pr (m : ℕ) : Primrec (alone (m := m)) :=
  project_pr.comp (.const _) (meet_pr.comp (.const _)
    (every_pr.comp (.const _) (Primrec.list_append.comp (.const _) (impliesZero_pr m))))

theorem alone_decidable (m : ℕ) : PrimrecPred (Code.Alone (m := m)) :=
  (check.comp (alone_pr m)).of_eq (alone_spec close)

theorem only_decidable (m : ℕ) : PrimrecPred (Code.Only (m := m)) :=
  (check.comp (only_pr m)).of_eq (only_spec close)

end Stability.QE
