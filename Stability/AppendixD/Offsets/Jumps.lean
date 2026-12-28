import Stability.AppendixD.Offsets.Plan

/-! Clearing the jump denominators gives fixed rational polynomials
in the index and the parameter. Their constant terms in s alternate
between +1 and -1, and we bound the sum of all corrections uniformly. -/
noncomputable section
namespace Stability.Isolation.Offsets.Plan
open Real Clock Entry MvPolynomial

variable {f g : Test} (p : Plan f g)

def correction (j : Endpoint p.m) : Entry :=
  if j.2 then p.posArc j.1 - p.negArc j.1 else p.negArc j.1 - p.posArc (j.1-1)

def halfOrder := M p.L + 5 + Finset.univ.sup (fun j => (p.correction j).d)
def K := 2 * p.halfOrder

theorem K_even : Even p.K := ⟨p.halfOrder,two_mul _⟩

theorem halfOrder_le : M p.L+5 ≤ p.K/2 := by unfold K halfOrder; omega

theorem degree_lt (j : Endpoint p.m) : (p.correction j).d < p.K := by
  have h := Finset.le_sup (f := fun j => (p.correction j).d) (Finset.mem_univ j)
  unfold K halfOrder
  omega

def D (e : ℕ) (s : ℝ) (i : Fin p.m) := (s⁻¹)^p.K + (p.negArc i).f e s

theorem negative (e : ℕ) (s k : ℝ) (hk : k = 1 ∨ k = 2) :
    harmonics k (List.ofFn (p.D e s)) = 0 := p.cancel e s _ k hk

def J (e : ℕ) (s : ℝ) := jump (p.A e s) (p.D e s)

def sign {m : ℕ} (j : Endpoint m) : ℚ := if j.2 then -1 else 1

def R (j : Endpoint p.m) : Formula := C (sign j) + (p.correction j).cleared p.K

theorem R_zero (e : ℕ) (j : Endpoint p.m) : value e 0 (p.R j) = sign j := by
  rw [R,map_add,value_C,cleared_zero _ (p.degree_lt j),add_zero]

theorem R_eval (e : ℕ) {s : ℝ} (hs : 0 < s) (j : Endpoint p.m) :
    value e s (p.R j) = s^p.K * p.J e s j := by
  rw [R,map_add,value_C,cleared_eval _ (p.degree_lt j).le _ hs]
  have hh : s^p.K*(s⁻¹)^p.K = 1 := by rw [← mul_pow,mul_inv_cancel₀ hs.ne',one_pow]
  rcases j with ⟨i,_|_⟩
  all_goals
    simp [sign,correction,J,A,D,-inv_pow]
    linarith

theorem J_balanced (e : ℕ) (s : ℝ) : ∑ j, p.J e s j = 0 := balanced _ _

def total (e : ℕ) := ∑ j, (p.correction j).cap e

theorem total_prim : Primrec p.total := by
  have h : Primrec (∑ j, (p.correction j).cap) := by
    apply Finset.sum_induction _ Primrec
    · exact fun _ _ ha hb => Primrec.nat_add.comp ha hb
    · exact Primrec.const 0
    · exact fun j _ => (p.correction j).prim
  exact h.of_eq fun _ => by rw [Finset.sum_apply]; rfl

theorem R_error (e : ℕ) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (j : Endpoint p.m) :
    |value e s (p.R j) - sign j| ≤ p.total e * s := by
  rw [R,map_add,value_C,add_sub_cancel_left,cleared_eval _ (p.degree_lt j).le _ hs]
  apply le_trans ((p.correction j).spare_bound (p.degree_lt j) e hs hs')
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.single_le_sum
    (f := fun i => (p.correction i).cap e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))) hs.le

end Stability.Isolation.Offsets.Plan
