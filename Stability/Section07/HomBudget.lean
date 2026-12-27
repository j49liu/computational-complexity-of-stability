import Stability.Section07.ChartLifts
import Stability.AppendixA.CounterPadding

/-! # A computable damping coefficient for Theorem 7.3(ii)

Only the time for input zero occurs in the witness. Replace the two
fixed real upper bounds by larger integers. The reciprocal inspection
parameter is itself an integer, read directly from the code. -/
noncomputable section
namespace Stability.Homogeneous
open Scalar Numeric Radial Counter.Print

variable {K : ℝ}

/-- At input zero the finite sum in the padded clock contains only
the charge for printing the machine at zero. -/
theorem padded_time (F : Constants K) {c : Padding.Cost} (hc : Primrec₂ c)
    (hEq : F.T = Padding.clock c) : Computable (fun e => F.T e 0) := by
  simp only [hEq,Padding.clock,Nat.add_zero]
  exact (Primrec.nat_add.comp (Primrec.nat_add.comp .id (.const 11))
    (hc.comp .id (.const 0))).to_comp

namespace Budget

private theorem power {f : ℕ → ℕ} (hf : Computable f) (d : ℕ) :
    Computable (fun e => f e ^ d) := by
  induction d with
  | zero => simpa only [pow_zero] using (Computable.const (α := ℕ) (1:ℕ))
  | succ d ih =>
    simp only [pow_succ]
    exact Primrec.nat_mul.to_comp.comp ih hf

def denominator (m e : ℕ) : ℕ := (Parameter.code m e).2.2 + 1

theorem parameter (m e : ℕ) :
    val (Parameter.code m e) = (denominator m e : ℝ)⁻¹ := by
  simp [denominator,Parameter.code,val,one_div]

/-- Integer upper bound on angular time per hit. -/
def bound (F : Constants K) (c m p l J e : ℕ) :=
  c * (F.T e 0 + 1)^p * (m^(2*l) * (denominator F.m e)^(4*J))

theorem computable_bound (F : Constants K) (hF : Computable (fun e => F.T e 0))
    (c m p l J : ℕ) : Computable (bound F c m p l J) := by
  have hd : Computable (denominator F.m) :=
    Computable.succ.comp (Computable.snd.comp
      (Computable.snd.comp (Parameter.code_pr F.m).to_comp))
  exact Primrec.nat_mul.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (.const c) (power (Computable.succ.comp hF) p))
    (Primrec.nat_mul.to_comp.comp (.const (m^(2*l))) (power hd (4*J)))

theorem upper (F : Constants K) {C M : ℝ} {c m : ℕ}
    (hC : 0 < C) (hM : 0 < M) (hc : C ≤ c) (hm : M ≤ m) (p l J e : ℕ) :
    Lift.Chart.timed F C p e 0 /
      ((M⁻¹)^(2*l) * val (Parameter.code F.m e)^(4*J)) ≤ bound F c m p l J e := by
  rw [parameter,inv_pow,inv_pow,← mul_inv,div_inv_eq_mul]
  unfold Lift.Chart.timed bound
  push_cast
  apply mul_le_mul _ _ (by positivity) (mul_nonneg (hC.le.trans hc) (by positivity))
  · exact mul_le_mul_of_nonneg_right hc (by positivity)
  · gcongr

end Budget

/-- The code for δ is computable even on inputs where the selected
nonhalting orbit is absent. No real constants enter that program. -/
theorem time_budget (F : Constants K) (hF : Computable (fun e => F.T e 0))
    {C M : ℝ} (hC : 0 < C) (hM : 0 < M) (p l J : ℕ) :
    ∃ δ : ℕ → QCode, Computable δ ∧ ∀ e, 0 < val (δ e) ∧
      ∃ T : ℝ, val (δ e) = 1/(1+T) ∧
        Lift.Chart.timed F C p e 0 /
          ((M⁻¹)^(2*l) * val (Parameter.code F.m e)^(4*J)) ≤ T := by
  obtain ⟨c,hc⟩ := exists_nat_gt C
  obtain ⟨m,hm⟩ := exists_nat_gt M
  let t := Budget.bound F c m p l J
  have ht : Computable t := Budget.computable_bound F hF c m p l J
  refine ⟨fun e => (1,0,t e), (Computable.const 1).pair ((Computable.const 0).pair ht),
    fun e => ⟨?_,t e,?_, Budget.upper F hC hM hc.le hm.le p l J e⟩⟩
  · simp only [val,Nat.cast_one,Nat.cast_zero,sub_zero]
    positivity
  simp [val,add_comm]

end Stability.Homogeneous
