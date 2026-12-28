import Stability.AppendixD.Offsets.Endpoint

/-! A uniform denominator bound of order s^(2K).
Each summand of the lower bound spends the small factor s^(2K)
at one endpoint only. Separation ensures the sum is positive
everywhere on the circle, including at the stopped clocks. -/
noncomputable section
namespace Stability.Isolation.Compiler.Factors
open Offsets Clock Clock.Grid Real Finset Set
variable {f g : Test} {m : ℕ}

private def w (j : Endpoint m) : ℝ := min (1/4) (coeffAt j^2/4)

private theorem w_pos (j : Endpoint m) : 0 < w j :=
  lt_min (by norm_num) (div_pos (sq_pos_of_ne_zero (coeff_ne j)) (by norm_num))

private def a (j : Endpoint m) (t : ℝ) := (1/4:ℝ) * sin ((t-cut j)/2)^2

private theorem a_nn (j : Endpoint m) (t : ℝ) : 0 ≤ a j t := by unfold a; positivity

private def term (j : Endpoint m) (t : ℝ) :=
  w j * ∏ i ∈ Finset.univ.erase j, a i t

private def margin (m : ℕ) (t : ℝ) :=
  (∑ j : Endpoint m, term j t) * denominator m (10^6) t

private theorem margin_pos (m : ℕ) [NeZero m] (t : ℝ) : 0 < margin m t := by
  have he : ∃ j : Endpoint m, ∀ i ∈ Finset.univ.erase j, sin ((t-cut i)/2) ≠ 0 := by
    by_cases h : ∃ j : Endpoint m, sin ((t-cut j)/2) = 0
    · obtain ⟨j,hj⟩ := h
      exact ⟨j,fun _ hi => separated (Finset.mem_erase.mp hi).1.symm hj⟩
    push Not at h
    exact ⟨(0,false),fun i _ => h i⟩
  obtain ⟨j,hj⟩ := he
  apply mul_pos _ (denom_pos m (by norm_num) t)
  apply Finset.sum_pos' (fun i _ => mul_nonneg (w_pos i).le
    (Finset.prod_nonneg (fun _ _ => a_nn _ _)))
  exact ⟨j,Finset.mem_univ _,mul_pos (w_pos _)
    (Finset.prod_pos fun i hi => mul_pos (by norm_num) (sq_pos_of_ne_zero (hj i hi)))⟩

private theorem margin_cont (m : ℕ) : Continuous (margin m) := by
  unfold margin term a denominator bundle product
  fun_prop

private theorem margin_periodic (m : ℕ) : Function.Periodic (margin m) (2*π) := by
  intro t
  have ha (i : Endpoint m) : a i (t+2*π) = a i t := by
    unfold a
    rw [show (t+2*π-cut i)/2 = (t-cut i)/2 + π by ring,sin_add_pi,neg_sq]
  have hd : denominator m (10^6) (t+2*π) = denominator m (10^6) t := by
    unfold denominator
    rw [bundle_shift,bundle_shift,← mul_sub]
    have h (n : ℕ) : ((-1:ℝ)^n)^2 = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
    simp only [mul_pow,h,one_mul]
  simp only [margin,term,ha,hd]

private theorem uniform_margin (m : ℕ) [NeZero m] :
    ∃ c : ℝ, 0 < c ∧ ∀ t, c ≤ margin m t := by
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr two_pi_pos.le)
    (margin_cont m).continuousOn
  refine ⟨margin m x,margin_pos _ _,fun t => ?_⟩
  obtain ⟨n,⟨hl,hr⟩,-⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos t 0
  rw [← (margin_periodic m).zsmul n t]
  exact hx ⟨hl,by simpa using hr.le⟩

variable {p : Plan f g} (z : p.Choice) {s : ℝ} {e : ℕ}

private theorem d_lower (j : Endpoint p.m) (hs : 0 < s) (hc : s ≤ p.cutoff e) (t : ℝ) :
    a j t ≤ d p j e s t ∧ w j * s^(2*p.K) ≤ d p j e s t := by
  have hr := (p.R_abs hs hc j).1
  have hr' : 1/4 ≤ value e s (p.R j)^2 := by nlinarith [sq_abs (value e s (p.R j))]
  have hu := pow_le_one₀ hs.le (hc.trans (p.cutoff_lt e).le) (n := 2*p.K)
  have hw : w j * s^(2*p.K) ≤ value e s (p.R j)^2 :=
    (mul_le_of_le_one_right (w_pos j).le hu).trans ((min_le_left _ _).trans hr')
  constructor
  · apply le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right hr' (sq_nonneg _)) (by positivity)
  let x := (t-cut j)/2
  calc
    _ = w j * s^(2*p.K)*(sin x^2+cos x^2) := by rw [sin_sq_add_cos_sq,mul_one]
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hw (sq_nonneg _))
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) (sq_nonneg _))

private theorem term_lower (j : Endpoint p.m) (hs : 0 < s) (hc : s ≤ p.cutoff e) (t : ℝ) :
    term j t * s^(2*p.K) ≤ productAt p Finset.univ e s t := by
  unfold term productAt
  rw [mul_right_comm,← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  exact mul_le_mul (d_lower j hs hc t).2
    (Finset.prod_le_prod₀ (fun i _ => a_nn i t) (fun i _ => (d_lower i hs hc t).1))
    (Finset.prod_nonneg fun i _ => a_nn i t) ((a_nn _ _).trans (d_lower j hs hc t).1)


theorem lower_sharp (z : p.Choice) (e : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → s ≤ z.limit e →
      ∀ t u : ℝ, C*s^(2*p.K) ≤ D p e s t u := by
  obtain ⟨c,hc,hm⟩ := uniform_margin p.m
  have hcard : 0 < (Fintype.card (Endpoint p.m):ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨c/Fintype.card (Endpoint p.m),div_pos hc hcard,fun s hs hu t u => ?_⟩
  have he := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => term_lower j hs (hu.trans (z.cutoff e)) t)
  rw [← Finset.sum_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  have he' := mul_le_mul_of_nonneg_right he (denom_pos p.m (by norm_num : (0:ℝ)<10^6) t).le
  rw [div_mul_eq_mul_div,div_le_iff₀ hcard]
  apply le_trans (mul_le_mul_of_nonneg_right (hm t) (pow_nonneg hs.le _))
  unfold margin D
  rwa [mul_right_comm,mul_comm (productAt _ _ _ _ _ * _),← mul_assoc]

theorem lower (z : p.Choice) (e : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → s ≤ z.limit e →
      ∀ t u : ℝ, C*s^(2*p.K*Fintype.card (Endpoint p.m)) ≤ D p e s t u := by
  obtain ⟨C,hC,h⟩ := lower_sharp z e
  refine ⟨C,hC,fun s hs hu t u => le_trans ?_ (h s hs hu t u)⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.le (hu.trans (z.lt_one e).le)
    (Nat.le_mul_of_pos_right _ Fintype.card_pos)) hC.le

end Stability.Isolation.Compiler.Factors
