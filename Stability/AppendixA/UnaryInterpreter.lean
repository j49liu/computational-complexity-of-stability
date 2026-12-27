import Stability.AppendixA.UnaryEpoch

/-! # A fixed finite logical interpreter with linear epoch bounds

This construction uses a unary encoding of both input indices and the
three-cell record. A finite program computes the padded clock internally.
Sampling the external window and moving the surrounding tape are the
two operations outside the logical stack program. -/
namespace Stability.Unary
open Logical Counter.Print PortWalk Rates.Universal

variable {m : ℕ} {A B C H : Type}

structure Interpreter (a : Device m A H) (b : Device m B H) (d : Device m C H)
    (K : ℕ) (c : Padding.Cost) : Prop where
  first_idle : IsInspection (program a b d) first
  second_idle : IsInspection (program a b d) second
  strict : ∀ j, StrictMono (Padding.clock c j)
  large : ∀ j n, j+n+10 < Padding.clock c j n
  complete : ∀ x t z, (program a b d).Executes t (start m H x) z →
    ∃ j n u v, x = label j n u ∧ z = start m H (label j n v) ∧
      Visits a b d x (label j n v) j (Padding.clock c j n) t ∧
      t ≤ K*(Padding.clock c j n+1) ∧
      ∀ i q w, Run (program a b d).edge i (program a b d).start (start m H x) q w →
        cells w ≤ K*(Padding.clock c j n+1)
  negative : ∀ X : ℕ → Boundary,
    (∀ r, ∃ t, Epoch (program a b d) (X r) (X (r+1)) t) →
    (∀ r, (X r).1 = (X 0).1 ∧ (X r).2.1 = (X 0).2.1) ∧ ¬U (X 0).1 (X 0).2.1
  positive : ∀ j n, ¬U j n → ∃ X : ℤ → Boundary, ∀ r,
    (X r).1 = j ∧ (X r).2.1 = n ∧
      ∃ t ≤ K*(Padding.clock c j n+1), Epoch (program a b d) (X r) (X (r+1)) t

theorem interpreter :
    ∃ (m K : ℕ) (c : Padding.Cost), Primrec₂ c ∧
      ∃ (A B C H : Type) (_ : Fintype A) (_ : Fintype B) (_ : Fintype C) (_ : Fintype H)
        (a : Device m A H) (b : Device m B H) (d : Device m C H), Interpreter a b d K c := by
  obtain ⟨p,hp,ht⟩ := Ordered.ordered_compiler
  have he : Aligned p := by
    intro j n
    obtain ⟨N,_,M,hm,_⟩ := ht j n
    exact ⟨N,M,hm⟩
  obtain ⟨m,K,c,hc,_,A,B,C,H,hA,hB,hC,hH,a,b,d,hr⟩ := build hp he
  refine ⟨m,space m K,c,hc,A,B,C,H,hA,hB,hC,hH,a,b,d,first_idle a b d,
    second_idle a b d,Padding.clock_strict c,Padding.clock_large c,?_,?_,?_⟩
  · intro x t z hx
    obtain ⟨j,n,u,v,rfl,rfl,hf,hv,hb⟩ := hr.complete hx
    refine ⟨j,n,u,v,rfl,rfl,hv,hb.trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..)),?_⟩
    exact fun _ _ _ hw => (hr.prefix hf hw).2
  · intro X hX
    obtain ⟨N,_,M,hm,_,hi,_⟩ := ht (X 0).1 (X 0).2.1
    obtain ⟨hk,hrun⟩ := hr.forward hm X rfl rfl hX
    exact ⟨hk,hi.mp hrun⟩
  · intro j n hn
    obtain ⟨N,_,M,hm,_,_,hi⟩ := ht j n
    obtain ⟨_,X,_,hX⟩ := hi.mpr hn
    refine ⟨fun r => boundary j n M (X r),fun r => ⟨rfl,rfl,?_⟩⟩
    obtain ⟨t,hb,hs⟩ := hr.replay hm (hX r)
    exact ⟨t,hb.trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..)),hs⟩

variable {a : Device m A H} {b : Device m B H} {d : Device m C H}
    {K : ℕ} {c : Padding.Cost}

theorem Interpreter.immortal (h : Interpreter a b d K c) (j n : ℕ) :
    (∃ X : ℕ → Boundary, (X 0).1 = j ∧ (X 0).2.1 = n ∧
      ∀ r, ∃ t, Epoch (program a b d) (X r) (X (r+1)) t) ↔ ¬U j n := by
  constructor
  · rintro ⟨X,rfl,rfl,hX⟩
    exact (h.negative X hX).2
  intro hn
  obtain ⟨X,hX⟩ := h.positive j n hn
  refine ⟨fun k => X k,(hX 0).1,(hX 0).2.1,fun r => ?_⟩
  obtain ⟨t,_,ht⟩ := (hX r).2.2
  exact ⟨t,by simpa only [Nat.cast_add,Nat.cast_one] using ht⟩

end Stability.Unary
