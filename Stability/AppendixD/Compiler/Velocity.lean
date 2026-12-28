import Stability.AppendixD.Compiler.Factors

/-! # Exact division by the interior clock speed -/
noncomputable section
namespace Stability.Isolation.Compiler.Factors
open Offsets Clock Clock.Grid Real Finset
variable {f g : Test} {p : Plan f g} (z : p.Choice) {e : ℕ} {s : ℝ}

theorem d_formula (hs : 0 < s) (hu : s ≤ z.limit e) (j : Endpoint p.m) (t : ℝ) :
    d p j e s t =
      value e s (p.R j)^2 * den ((z.device hs hu).width j ^ 2) (t-cut j) := by
  have hr : value e s (p.R j) ≠ 0 := abs_pos.mp ((by norm_num : (0:ℝ) < 1/2).trans_le
    (p.R_abs hs (hu.trans (z.cutoff e)) j).1)
  have hw : (z.device hs hu).width j = -coeffAt j*s^p.K / (2*value e s (p.R j)) :=
    p.width_formula cut coeffAt _ interior
      (p.opposite hs (hu.trans (z.cutoff e)) coeffAt_pole coeffAt_zero) hs j
  rw [hw,d,den]
  field_simp
  ring

theorem d_pos (hs : 0 < s) (hu : s ≤ z.limit e) (j : Endpoint p.m) (t : ℝ) :
    0 < d p j e s t := by
  have hr : value e s (p.R j) ≠ 0 := abs_pos.mp ((by norm_num : (0:ℝ) < 1/2).trans_le
    (p.R_abs hs (hu.trans (z.cutoff e)) j).1)
  rw [d_formula z hs hu]
  exact mul_pos (sq_pos_of_ne_zero hr) (den_pos (sq_pos_of_pos ((z.device hs hu).width_pos j)) _)

theorem D_pos (hs : 0 < s) (hu : s ≤ z.limit e) (t u : ℝ) : 0 < D p e s t u :=
  mul_pos (Finset.prod_pos fun j _ => d_pos z hs hu j t) (denom_pos _ (by norm_num) _)

theorem cancelled (hs : 0 < s) (hu : s ≤ z.limit e) (j : Endpoint p.m) (t : ℝ) :
    n p j e s = d p j e s t * (z.device hs hu).pulse j t := by
  rw [d_formula z hs hu,n]
  change _ = _ * (-coeffAt j/2 / den ((z.device hs hu).width j ^ 2) (t-cut j))
  rw [mul_assoc,mul_div_cancel₀ _ (den_pos (sq_pos_of_pos ((z.device hs hu).width_pos j)) _).ne']
  ring

theorem E_eq (hs : 0 < s) (hu : s ≤ z.limit e) (t u : ℝ) :
    E p e s t u = D p e s t u * (z.device hs hu).velocity t := by
  have he : sumAt p e s t = productAt p univ e s t * (z.device hs hu).velocity t := by
    rw [sumAt,Schedule.velocity,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [cancelled z hs hu,mul_right_comm]
    exact congrArg (fun y => y * (z.device hs hu).pulse j t)
      (mul_prod_erase univ (fun i => d p i e s t) (mem_univ j))
  rw [E,D,he]
  ring

theorem F_eq (p : Plan f g) (e : ℕ) (s t u : ℝ) :
    F p e s t u = D p e s t u * (weight p.m (10^6) t * sin u) := by
  have hd := denom_pos p.m (by norm_num : (0:ℝ) < 10^6) t
  rw [F,D,weight]
  field_simp

theorem L_eq (p : Plan f g) (e : ℕ) (s t u : ℝ) :
    L p e s t u = D p e s t u * (weight p.m (10^6) t * cos (2*u)) := by
  have hd := denom_pos p.m (by norm_num : (0:ℝ) < 10^6) t
  rw [L,D,weight]
  field_simp

end Stability.Isolation.Compiler.Factors
