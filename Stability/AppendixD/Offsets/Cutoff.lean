import Stability.AppendixD.Offsets.Jumps

/-! The dyadic cutoff is computable from the input. All jump estimates
hold on the closed right endpoint and survive any further reduction. -/
noncomputable section
namespace Stability.Isolation.Offsets.Plan
open Real Clock Plane Euler Scalar Numeric Stability.Radial.Template

variable {f g : Test} (p : Plan f g)

def cutoff (e : ℕ) : ℝ := ((2:ℝ)^(p.total e+1))⁻¹
def cutoffCode (e : ℕ) := invQ (qpow (natQ 2) (p.total e+1))

theorem cutoff_prim : Primrec p.cutoffCode :=
  invQ_pr.comp (qpow_pr.comp (.const _) (Primrec.succ.comp p.total_prim))

theorem cutoff_val (e : ℕ) : val (p.cutoffCode e) = p.cutoff e := by
  simp [cutoffCode,cutoff]

theorem cutoff_pos (e : ℕ) : 0 < p.cutoff e := by unfold cutoff; positivity

theorem cutoff_lt (e : ℕ) : p.cutoff e < 1 := by
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) (by omega))

theorem cutoff_small (e : ℕ) : p.total e*p.cutoff e ≤ 1/2 := by
  have h : (p.total e:ℝ) ≤ 2^p.total e := by exact_mod_cast (Nat.lt_two_pow_self (n := p.total e)).le
  unfold cutoff
  rw [← div_eq_mul_inv,pow_succ,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

variable {e : ℕ} {s : ℝ}

theorem R_near (hs : 0 < s) (hc : s ≤ p.cutoff e) (j : Endpoint p.m) :
    |value e s (p.R j) - sign j| ≤ 1/2 :=
  (p.R_error e hs (hc.trans (p.cutoff_lt e).le) j).trans
    ((mul_le_mul_of_nonneg_left hc (by positivity)).trans (p.cutoff_small e))

theorem R_pole (hs : 0 < s) (hc : s ≤ p.cutoff e) (i : Fin p.m) :
    1/2 ≤ value e s (p.R (i,false)) ∧ value e s (p.R (i,false)) ≤ 2 := by
  have h := p.R_near hs hc (i,false)
  simp [sign,abs_le] at h
  constructor <;> linarith

theorem R_root (hs : 0 < s) (hc : s ≤ p.cutoff e) (i : Fin p.m) :
    -2 ≤ value e s (p.R (i,true)) ∧ value e s (p.R (i,true)) ≤ -(1/2) := by
  have h := p.R_near hs hc (i,true)
  simp [sign,abs_le] at h
  constructor <;> linarith

theorem R_abs (hs : 0 < s) (hc : s ≤ p.cutoff e) (j : Endpoint p.m) :
    1/2 ≤ |value e s (p.R j)| ∧ |value e s (p.R j)| ≤ 2 := by
  rcases j with ⟨i,_|_⟩
  · have h := p.R_pole hs hc i
    rwa [abs_of_nonneg (by linarith : 0 ≤ value e s (p.R (i,false)))]
  have h := p.R_root hs hc i
  rw [abs_of_nonpos (by linarith : value e s (p.R (i,true)) ≤ 0)]
  constructor <;> linarith

theorem J_lower (hs : 0 < s) (hc : s ≤ p.cutoff e) (j : Endpoint p.m) :
    1/2 ≤ s^p.K * |p.J e s j| := by
  have h := (p.R_abs hs hc j).1
  rwa [p.R_eval e hs,abs_mul,abs_of_pos (pow_pos hs _)] at h

theorem J_pole (hs : 0 < s) (hc : s ≤ p.cutoff e) (i : Fin p.m) :
    0 < p.J e s (i,false) := by
  have h := (p.R_pole hs hc i).1
  rw [p.R_eval e hs] at h
  exact pos_of_mul_pos_right (by linarith : 0 < s^p.K*p.J e s (i,false)) (by positivity)

theorem J_root (hs : 0 < s) (hc : s ≤ p.cutoff e) (i : Fin p.m) :
    p.J e s (i,true) < 0 := by
  have h := (p.R_root hs hc i).2
  rw [p.R_eval e hs] at h
  exact neg_of_mul_neg_right (by linarith : s^p.K*p.J e s (i,true) < 0) (by positivity)

theorem opposite (hs : 0 < s) (hc : s ≤ p.cutoff e) {b : Endpoint p.m → ℝ}
    (hp : ∀ i, b (i,false) < 0) (hz : ∀ i, 0 < b (i,true)) :
    ∀ j, b j * jump (p.A e s) (p.D e s) j < 0 := by
  rintro ⟨i,_|_⟩
  · exact mul_neg_of_neg_of_pos (hp i) (p.J_pole hs hc i)
  · exact mul_neg_of_pos_of_neg (hz i) (p.J_root hs hc i)

end Stability.Isolation.Offsets.Plan
