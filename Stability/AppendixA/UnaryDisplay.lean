import Stability.AppendixA.UnaryRecord
import Stability.AppendixA.UnaryPadded

/-! # Producing the two inspection lengths from the packed input

The second routine computes j and j+n, clears all work stacks, evaluates
the padded clock, then appends j. Only the first phase depends on the
encoding of the record. No upper bound on the decoded n is assumed. -/
namespace Stability.Unary
open Logical Logical.Algorithm Counter Function

theorem compute_pair {g h : ℕ → ℕ} (hg : Primrec g) (hh : Primrec h) :
    ∃ F : Bank → Bank, Bounded F ∧ ∀ x, F (loaded x) 0 = g x ∧ F (loaded x) 1 = h x := by
  have hw (u : ℕ → ℕ) (hu : Primrec u) :
      ComputesWithBudget (fun v : Vec 1 => u v.head) :=
    timed_computes_prim (hu.comp .vector_head)
  obtain ⟨A,hA,ha,ha'⟩ := hw h hh 2 1 (fun _ => 0) (by decide) (by simp)
  obtain ⟨B,hB,hb,hb'⟩ := hw g hg 2 0 (fun _ => 0) (by decide) (by simp)
  refine ⟨_,hA.seq hB,fun x => ⟨?_,?_⟩⟩
  · simp [hb,inputs,ha' _ 0 (by decide) (by decide),loaded]
  · rw [hb' _ _ (by decide) (by decide)]
    simp [ha,inputs,loaded]

def trim (B : ℕ) (s : Bank) : Bank := fun i => if i < B then s i else 0

theorem cleanup (m B : ℕ) (h : B ≤ m) :
    ∃ (Q : Type) (_ : Fintype Q) (u : Algo Q m), ∀ s n, Capped s n →
      ∃ t ≤ (m-B)*(2*n+4), u.Runs t (store m s) (store m (trim B s)) := by
  induction h using Nat.decreasingInduction with
  | self =>
    refine ⟨Unit,inferInstance,skip _ _,fun s n _ => ⟨0,Nat.zero_le _,?_⟩⟩
    have he : store m (trim m s) = store m s :=
      Prod.ext (funext fun i => by simp [store,trim]) rfl
    rw [he]
    exact Run.nil
  | of_succ B h ih =>
    obtain ⟨Q,hQ,u,hu⟩ := ih
    let v := loop (⟨B,h⟩ : Fin m) (skip (Fin m) (Option Unit))
    refine ⟨Q ⊕ Algorithm.LoopState Unit,inferInstance,u.seq v,fun s n hs => ?_⟩
    obtain ⟨t,ht,hr⟩ := hu s n hs
    have hv : v.Runs (2*s B+3) (store m (trim (B+1) s)) (store m (trim B s)) := by
      have he : clear B (trim (B+1) s) = trim B s := by
        funext i
        rw [clear_apply]
        unfold trim
        split_ifs <;> first | rfl | omega
      have hh := spread_run (f := id) (skip (Fin m) (Option Unit)) 0 (fun _ => Run.nil)
        h (fun _ => 0) rfl (fun _ _ => by simp) (trim (B+1) s)
      change v.Runs (2 * trim (B+1) s B + 3) _ (store m (clear B (trim (B+1) s))) at hh
      rw [he,show trim (B+1) s B = s B by simp [trim]] at hh
      exact hh
    refine ⟨_,?_,hr.seq hv⟩
    rw [show m-B = m-(B+1)+1 by omega,Nat.succ_mul (m-(B+1))]
    have := hs B
    omega

theorem read_pair :
    ∃ L : ℕ, ∃ a : Budget, ∀ m ≥ L, ∃ (Q : Type) (_ : Fintype Q) (u : Algo Q m),
      ∀ x, ∃ t ≤ (m+1)*(2*a.val x+4), u.Runs t (store m (loaded x))
        (store m (update (update (fun _ => 0) 1 (index x)) 0 (scale x))) := by
  obtain ⟨F,hF,he⟩ := compute_pair scale_pr index_pr
  obtain ⟨L,a,hF⟩ := hF
  refine ⟨max L 2,a,fun m hm => ?_⟩
  obtain ⟨Q,hQ,u,hu⟩ := hF m (max_le_iff.mp hm).1
  obtain ⟨R,hR,v,hv⟩ := cleanup m 2 (max_le_iff.mp hm).2
  refine ⟨Q ⊕ R,inferInstance,u.seq v,fun x => ?_⟩
  obtain ⟨hc,t,ht,hr⟩ := hu _ _ (loaded_cap x)
  obtain ⟨l,hl,hv⟩ := hv _ _ hc
  have ht' : trim 2 (F (loaded x)) = update (update (fun _ => 0) 1 (index x)) 0 (scale x) := by
    funext i
    by_cases hi : i < 2
    · interval_cases i <;> simp [trim,(he x).1,(he x).2]
    simp [trim,hi,show i ≠ 0 by omega,show i ≠ 1 by omega]
  rw [ht'] at hv
  refine ⟨_,?_,hr.seq hv⟩
  rw [Nat.succ_mul]
  have := Nat.mul_le_mul_right (2*a.val x+4) (Nat.sub_le m 2)
  omega

end Stability.Unary
