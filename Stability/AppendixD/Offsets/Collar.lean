import Stability.AppendixD.Offsets.Cutoff

/-! The regularized clock has the widths prescribed by the rational
jump polynomials. Its collar is narrow enough for the integral estimates. -/
noncomputable section
namespace Stability.Isolation.Offsets
open Real Clock Set

theorem endpoint_margin {v : ℝ} (hv : 1 ≤ v) :
    1 ≤ 2*arctan v ∧ 2*arctan v ≤ 2*π-1 := by
  have h := arctan_mono hv
  rw [arctan_one] at h
  constructor <;> linarith [arctan_lt_pi_div_two v,pi_gt_three]

namespace Plan
variable {f g : Test} (p : Plan f g) {e : ℕ} {s : ℝ}

theorem D_laurent (i : Fin p.m) :
    ∃ d : Entry, ∀ e s, d.f e s = p.D e s i :=
  ⟨Entry.reciprocal^p.K+p.negArc i,by simp [D]⟩

theorem half_large : M p.L + 5 ≤ p.halfOrder := Nat.le_add_right _ _

theorem square (s : ℝ) : (s^p.halfOrder)^2 = s^p.K := by
  rw [← pow_mul,K,Nat.mul_comm]

variable (t b : Endpoint p.m → ℝ) (z : ℝ)
    (ht : ∀ j, t j ∈ Ioo 0 (2*π))
    (hop : ∀ j, b j * jump (p.A e s) (p.D e s) j < 0)

theorem width_formula (hs : 0 < s) (j : Endpoint p.m) :
    (schedule (p.A e s) (p.D e s) t b z ht hop).width j =
      -b j*s^p.K / (2*value e s (p.R j)) := by
  change -b j / (2*p.J e s j) = _
  rw [p.R_eval e hs]
  conv_rhs => rw [show (2:ℝ)*(s^p.K*p.J e s j) = 2*p.J e s j*s^p.K by ring]
  rw [mul_div_mul_right _ _ (pow_ne_zero _ hs.ne')]

theorem narrow (hs : 0 < s) (hc : s ≤ p.cutoff e) (j : Endpoint p.m) :
    (schedule (p.A e s) (p.D e s) t b z ht hop).width j ≤ |b j| * (s^p.halfOrder)^2 := by
  rw [p.width_formula t b z ht hop hs,p.square]
  apply (le_abs_self _).trans
  rw [abs_div,abs_mul,abs_mul,abs_neg,abs_of_pos (pow_pos hs _),abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hr := (p.R_abs hs hc j).1
  exact div_le_self (by positivity) (by linarith)

theorem collar (hs : 0 < s) (hc : s ≤ p.cutoff e)
    (hmargin : ∀ j, 1 ≤ t j ∧ t j ≤ 2*π-1) :
    (schedule (p.A e s) (p.D e s) t b z ht hop).Collar (s^p.halfOrder) := by
  have hu := pow_le_one₀ hs.le (hc.trans (p.cutoff_lt _).le) (n := p.halfOrder)
  exact ⟨by positivity,fun j => hu.trans (hmargin j).1,
    fun j => (hmargin j).2.trans (sub_le_sub_left hu _),p.narrow t b z ht hop hs hc⟩

theorem collar_atan (hs : 0 < s) (hc : s ≤ p.cutoff e)
    (v : Endpoint p.m → ℝ) (hv : ∀ j, 1 ≤ v j) (he : ∀ j, t j = 2*arctan (v j)) :
    (schedule (p.A e s) (p.D e s) t b z ht hop).Collar (s^p.halfOrder) :=
  p.collar t b z ht hop hs hc fun j => by rw [he]; exact endpoint_margin (hv j)

end Plan
end Stability.Isolation.Offsets
