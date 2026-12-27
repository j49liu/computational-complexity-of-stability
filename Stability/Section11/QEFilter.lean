import Stability.Section11.QEQuery

/-! Encode a conjunction of signs by a sum of signs of products.
At a matching point it is a power of two. Everywhere else it vanishes. -/
noncomputable section
namespace Stability.QE
open Scalar.Numeric PlanarHgas.Sturm

open Polynomial
namespace Line

abbrev Request := Line × ℤ
abbrev Pattern := List Request

def matchesAt (ρ : Env) (l : Pattern) (x : ℝ) :=
  ∀ a ∈ l, sgn ((poly ρ a.1).eval x) = a.2

def flip (p : Line) := times (single 0 (neg QE.one)) p

def selector (a : Request) : List Line :=
  let u := times a.1 a.1
  if a.2 = 0 then [one,one,flip u,flip u] else
  if a.2 = 1 then [u,a.1] else
  if a.2 = -1 then [u,flip a.1] else []

def tensor (p q : List Line) := p.flatMap fun a => q.map (times a)
def expand (l : Pattern) := l.foldr (fun a rest => tensor (selector a) rest) [one]

def score (ρ : Env) (x : ℝ) (l : List Line) :=
  (l.map fun p => sgn ((poly ρ p).eval x)).sum

open scoped Classical

variable (ρ : Env) (x : ℝ)

theorem score_flip (p : Line) :
    sgn ((poly ρ (flip p)).eval x) = -sgn ((poly ρ p).eval x) := by
  have h : sgn (-1) = -1 := sgn_neg (by norm_num)
  rw [flip,poly_times,poly_single,read_neg,read_one,pow_zero,mul_one,eval_mul,eval_C,sgn_mul,h]
  ring

theorem selector_spec (a : Request) :
    score ρ x (selector a) = if sgn ((poly ρ a.1).eval x) = a.2 then 2 else 0 := by
  have ho : sgn 1 = 1 := sgn_pos one_pos
  unfold selector
  dsimp only
  split_ifs with hz hp hn
  all_goals
    simp only [score,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,poly_one,eval_one,ho,
      score_flip,poly_times,eval_mul,sgn_mul]
  all_goals rcases signs ((poly ρ a.1).eval x) with h|h|h <;> try simp only [h]
  all_goals omega

theorem tensor_spec (l k : List Line) :
    score ρ x (tensor l k) = score ρ x l * score ρ x k := by
  have h (p : Line) :
      score ρ x (k.map (times p)) = sgn ((poly ρ p).eval x) * score ρ x k := by
    simp only [score,List.map_map,Function.comp_def,poly_times,eval_mul,sgn_mul,
      List.sum_map_mul_left]
  have ha (u v : List Line) :
      score ρ x (u ++ v) = score ρ x u + score ρ x v := by simp [score]
  induction l with
  | nil => simp [tensor,score]
  | cons p l ih =>
    change score ρ x (k.map _ ++ tensor l k) = _
    rw [ha,h,ih,← add_mul]
    simp [score]

theorem expand_spec (l : Pattern) :
    score ρ x (expand l) = if matchesAt ρ l x then 2^l.length else 0 := by
  classical
  induction l with
  | nil => simp [score,expand,sgn_pos (by norm_num : (0:ℝ)<1),matchesAt]
  | cons a l ih =>
    change score ρ x (tensor (selector a) (expand l)) = _
    have h : matchesAt ρ (a::l) x ↔ sgn ((poly ρ a.1).eval x) = a.2 ∧ matchesAt ρ l x := by
      simp [matchesAt]
    rw [tensor_spec,selector_spec,ih]
    simp only [h,List.length_cons,pow_succ']
    split_ifs <;> simp_all

theorem flip_pr : Primrec flip := times_pr.comp (.const _) .id

theorem selector_pr : Primrec selector := by
  have h := times_pr.comp (Primrec.fst (α := Line) (β := ℤ)) .fst
  have ht := flip_pr.comp h
  have hd := Primrec.list_cons.comp ht (Primrec.list_cons.comp ht (.const []))
  have hs := Primrec.snd (α := Line) (β := ℤ)
  exact Primrec.ite (Primrec.eq.comp hs (.const 0))
    (Primrec.list_cons.comp (.const one) (Primrec.list_cons.comp (.const one) hd))
    (Primrec.ite (Primrec.eq.comp hs (.const 1))
      (Primrec.list_cons.comp h (Primrec.list_cons.comp .fst (.const [])))
      (Primrec.ite (Primrec.eq.comp hs (.const (-1)))
        (Primrec.list_cons.comp h (Primrec.list_cons.comp (flip_pr.comp .fst) (.const [])))
        (.const [])))

theorem tensor_pr : Primrec₂ tensor :=
  Primrec.list_flatMap (g := fun z : List Line × List Line => fun a => z.2.map (times a)) .fst
    (Primrec.list_map (g := fun z => times z.2) (Primrec.snd.comp .fst)
      (times_pr.comp (Primrec.snd.comp .fst) .snd).to₂).to₂

theorem expand_pr : Primrec expand :=
  Primrec.list_foldr (h := fun (_ : Pattern) (a : Request × List Line) =>
    tensor (selector a.1) a.2) .id (.const _)
    (tensor_pr.comp (selector_pr.comp (Primrec.fst.comp .snd))
      (Primrec.snd.comp .snd)).to₂

end Line

end Stability.QE
