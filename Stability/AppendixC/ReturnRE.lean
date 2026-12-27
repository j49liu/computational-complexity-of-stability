import Stability.AppendixC.ReturnTest
import Plane.ProbeEither

/-! # Enumerating the return exclusion certificates of Corollary C.5

For each space mesh point there are two ways to certify exclusion. A point
can lie strictly inside the omitted ball, or all its time mesh points can
admit Euler traces whose endpoints are sufficiently far from the start.
Both alternatives are positive semidecisions.
-/
namespace Stability.Period
open Plane Euler Scalar Rates

variable {E : Type} [NormedAddCommGroup E] (g : Grid E) (p : Routines) (hg : Gap g)
variable {α : Type} [Primcodable α]

include hg

private theorem times_re {e R M m d i : α → ℕ}
    (he : Primrec e) (hR : Primrec R) (hM : Primrec M)
    (hm : Primrec m) (hd : Primrec d) (hi : Primrec i) :
    REPred (fun x => ∀ l < m x*d x+1, ∃ k,
      Trial g p (e x) (R x) (d x) (d x+l) (i x) k ∧
      ((B (M x) (m x+1)+M x+1:ℕ):ℝ)/d x < ‖g.pt k - g.pt (i x)‖) := by
  apply enum_all (Primrec.succ.comp (Primrec.nat_mul.comp hm hd))
  apply Index.project_enumerable
  have hx : Primrec (fun y : (α × ℕ) × ℕ => y.1.1) := Primrec.fst.comp .fst
  have hl : Primrec (fun y : (α × ℕ) × ℕ => y.1.2) := Primrec.snd.comp .fst
  have hB := Primrec.succ.comp (Primrec.nat_add.comp
    (B_primrec.comp hM (Primrec.succ.comp hm)) hM)
  refine both (trial_re g p (he.comp hx) (hR.comp hx) (hd.comp hx)
    (Primrec.nat_add.comp (hd.comp hx) hl) (hi.comp hx) .snd) ?_
  exact pre hg (Primrec.snd.pair ((hi.comp hx).pair ((hB.comp hx).pair (hd.comp hx))))

private theorem points_re {e R M j m d : α → ℕ}
    (he : Primrec e) (hR : Primrec R) (hM : Primrec M)
    (hj : Primrec j) (hm : Primrec m) (hd : Primrec d) :
    REPred (fun x => ∀ i < g.count 1 (j x+1) (d x),
      ‖g.pt (g.net 1 (j x+1) (d x) i)‖ + (1:ℝ)/d x < (1:ℝ)/(m x+1) ∨
      ∀ l < m x*d x+1, ∃ k,
        Trial g p (e x) (R x) (d x) (d x+l) (g.net 1 (j x+1) (d x) i) k ∧
        ((B (M x) (m x+1)+M x+1:ℕ):ℝ)/d x <
          ‖g.pt k - g.pt (g.net 1 (j x+1) (d x) i)‖) := by
  have hj' := Primrec.succ.comp hj
  apply enum_all (g.count_pr.comp ((Primrec.const 1).pair (hj'.pair hd)))
  have hx := Primrec.fst (α := α) (β := ℕ)
  have hi := g.net_pr.comp ((Primrec.const 1).pair ((hj'.comp hx).pair
    ((hd.comp hx).pair .snd)))
  refine either ?_ (times_re g p hg (he.comp hx) (hR.comp hx) (hM.comp hx)
    (hm.comp hx) (hd.comp hx) hi)
  apply (pre g.near (hi.pair ((Primrec.const 1).pair
    ((Primrec.succ.comp (hm.comp hx)).pair ((Primrec.const 1).pair (hd.comp hx)))))).of_eq
  intro x
  simp

private abbrev Witness := ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ

theorem check_re :
    REPred (fun z : (ℕ × ℕ) × ℕ => Check g p z.1.1 z.1.2 z.2) := by
  unfold Check
  apply Index.project_enumerable
  apply Index.project_enumerable
  apply Index.project_enumerable
  have hz : Primrec (fun x : Witness => x.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp .fst)
  have he := Primrec.fst.comp (Primrec.fst.comp hz)
  have hj := Primrec.snd.comp (Primrec.fst.comp hz)
  have hm := Primrec.snd.comp hz
  have hR : Primrec (fun x : Witness => x.1.1.2+1) :=
    Primrec.succ.comp (Primrec.snd.comp (Primrec.fst.comp .fst))
  have hM : Primrec (fun x : Witness => x.1.2) :=
    Primrec.snd.comp .fst
  exact conditions p he hR hM .snd (Primrec.succ.comp hm)
    (points_re g p hg he hR hM hj hm .snd)

theorem test_class : SigmaThree (fun e => ∃ j, ∀ m, Check g p e j m) := by
  let A (z m : ℕ) := Check g p z.unpair.1 z.unpair.2 m
  have ha : Enumerable A := Partrec.comp (check_re g p hg)
    ((Computable.unpair.comp .fst).pair .snd)
  exact ⟨_,Index.pi_all ha,fun e => by simp only [A,Nat.unpair_pair]⟩

end Stability.Period
