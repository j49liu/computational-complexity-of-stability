import Stability.AppendixA.TransferVisits

/-! # Physical time for one update of the fixed interpreter

The window width is common to all updates for a given pair of indices.
Every bit outside the window is untouched during this routine. Sampling
and patching of the external tape occur between these routines. -/
namespace Stability.Unary
open Counter.Print Rates.Universal

variable {m K : ℕ} {c : Padding.Cost} {A B C H : Type}
  {a : Device m A H} {b : Device m B H} {d : Device m C H}

def width (K T : ℕ) := K*(T+1)+1

def budget (K T : ℕ) := K*(2*K+8)*(T+1)^2

theorem budget_le {k t K T : ℕ} (hk : k ≤ t*(2*width K T+6)) (ht : t ≤ K*(T+1)) :
    k ≤ budget K T := by
  calc
    k ≤ K*(T+1)*(2*width K T+6) := hk.trans (Nat.mul_le_mul_right _ ht)
    _ ≤ K*(T+1)*((2*K+8)*(T+1)) := by
      apply Nat.mul_le_mul_left
      unfold width
      nlinarith
    _ = budget K T := by unfold budget; ring

def Update (a : Device m A H) (b : Device m B H) (d : Device m C H)
    (K T : ℕ) (x y : Boundary) : Prop :=
  ∃ z : Ordered.Data, y.2.2 = patch x.2.2 z ∧
    ∀ l r : Exterior m H, ∃ k, 0 < k ∧ k ≤ budget K T ∧
      Transferred a b d (enter x) (label y.1 y.2.1 z) x.1 T (width K T) k l r

theorem Interpreter.update (h : Interpreter a b d K c)
    {x y : Boundary} {t : ℕ} (he : Epoch (program a b d) x y t) :
    Update a b d K (Padding.clock c x.1 x.2.1) x y := by
  obtain ⟨_,_,ht,hk,⟨w,hv⟩,hw⟩ := h.account he
  obtain ⟨z,hz,hp⟩ := he
  have heq := Logical.Run.unique_end (program a b d).branch (program a b d).last
    hv.executes hz
  obtain rfl := start_inj m H heq.2
  refine ⟨z,hp,fun l r => ?_⟩
  obtain ⟨k,h₁,h₂,hr⟩ := hv.transferred
    (n := width K (Padding.clock c x.1 x.2.1)) (fun i p z h => Nat.lt_succ_of_le (hw i p z h)) l r
  exact ⟨k,ht.trans_le h₁,budget_le h₂ hk,hr⟩

theorem Interpreter.updates (h : Interpreter a b d K c) (j n : ℕ) (hu : ¬U j n) :
    ∃ X : ℤ → Boundary, ∀ r,
      (X r).1 = j ∧ (X r).2.1 = n ∧ Update a b d K (Padding.clock c j n) (X r) (X (r+1)) := by
  obtain ⟨X,hX⟩ := h.positive j n hu
  refine ⟨X,fun r => ?_⟩
  obtain ⟨hj,hn,_,_,hp⟩ := hX r
  exact ⟨hj,hn,by simpa only [hj,hn] using h.update hp⟩

theorem transfer_interpreter :
    ∃ (m K : ℕ) (c : Padding.Cost), Primrec₂ c ∧
      ∃ (A B C H : Type) (_ : Fintype A) (_ : Fintype B) (_ : Fintype C) (_ : Fintype H)
        (a : Device m A H) (b : Device m B H) (d : Device m C H),
      Interpreter a b d K c ∧ ∀ j n, ¬U j n → ∃ X : ℤ → Boundary, ∀ r,
        (X r).1 = j ∧ (X r).2.1 = n ∧
          Update a b d K (Padding.clock c j n) (X r) (X (r+1)) := by
  obtain ⟨m,K,c,hc,A,B,C,H,ha,hb,hc',hh,a,b,d,h⟩ := interpreter
  exact ⟨m,K,c,hc,A,B,C,H,ha,hb,hc',hh,a,b,d,h,h.updates⟩

end Stability.Unary
