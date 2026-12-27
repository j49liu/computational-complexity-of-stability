import Stability.Section11.QEFilter

/-! A single primitive-recursive test for a prescribed sign pattern
at the distinct real roots of any univariate polynomial. -/
noncomputable section
namespace Stability.QE
open Scalar.Numeric PlanarHgas.Sturm

open Polynomial
namespace Line

def tally (p : Line) (l : List Line) : Cases ℤ :=
  l.foldr (fun w c => post (fun t => t.1 + t.2) (both (query p w) c)) (ret 0)

def atRoots (p : Line) (l : Pattern) : Cases Bool :=
  post (fun z => decide (z ≠ 0)) (tally p (expand l))

theorem tally_spec (ρ : Env) (p : Line) (l : List Line) :
    Gives ρ (tally p l)
      (fun z => z = 2 * ∑ x ∈ (poly ρ p).roots.toFinset, score ρ x l) := by
  induction l with
  | nil => exact .ret (by simp [score])
  | cons w l ih =>
    unfold tally
    rw [List.foldr_cons]
    apply ((query_spec ρ p w).both ih).post
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    dsimp only at ha hb ⊢
    rw [ha,hb,← mul_add,← Finset.sum_add_distrib]
    simp [score]

def Found (ρ : Env) (p : Line) (l : Pattern) :=
  ∃ x ∈ (poly ρ p).roots.toFinset, matchesAt ρ l x

theorem atRoots_spec (ρ : Env) (p : Line) (l : Pattern) :
    Gives ρ (atRoots p l) (fun b => b = true ↔ Found ρ p l) := by
  apply (tally_spec ρ p (expand l)).post
  rintro _ rfl
  rw [decide_eq_true_eq,mul_ne_zero_iff,and_iff_right (by decide : (2 : ℤ) ≠ 0)]
  have hs (x : ℝ) : 0 ≤ score ρ x (expand l) := by
    rw [expand_spec]
    split <;> positivity
  have ht (x : ℝ) : 0 < score ρ x (expand l) ↔ matchesAt ρ l x := by
    rw [expand_spec]
    split
    · exact iff_of_true (by positivity) (by assumption)
    · simp_all
  have hv := fun x (_ : x ∈ (poly ρ p).roots.toFinset) => hs x
  rw [← (Finset.sum_nonneg hv).lt_iff_ne',Finset.sum_pos_iff_of_nonneg hv]
  simp only [ht,Found]

theorem tally_pr : Primrec₂ tally := by
  apply Primrec.list_foldr (h := fun (z : Line × List Line) (a : Line × Cases ℤ) =>
    post (fun t => t.1 + t.2) (both (query z.1 a.1) a.2)) .snd (.const _)
  exact (post_pr (f := fun _ (t : ℤ × ℤ) => t.1 + t.2)
    (plus_pr.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂
    (both_pr.comp (query_pr.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd))
      (Primrec.snd.comp .snd))).to₂

theorem atRoots_pr : Primrec₂ atRoots :=
  post_pr (f := fun _ z => decide (z ≠ (0:ℤ)))
    (Primrec.eq.comp .snd (.const 0)).not.decide.to₂
    (tally_pr.comp .fst (expand_pr.comp .snd))

end Line

end Stability.QE
