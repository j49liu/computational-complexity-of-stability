import Stability.Section02.Homogeneous
import Stability.Section11.Nonzero

/-! # Exact degree from homogeneity of the decoded field

Dilation by two multiplies the coefficient of multi-index k by
two to the degree of k. Equality of the scaled fields gives equality
of their accumulated coefficients, even with repeated list entries. -/
noncomputable section
namespace Stability.Poly
open Plane Pad Power

variable {n d : ℕ}

private def doublePow (v : VectorCode n) : ℕ → VectorCode n
  | 0 => v
  | r+1 => let w := doublePow v r; plus w w

private theorem read_doublePow (v : VectorCode n) (r : ℕ) :
    Power.read (doublePow v r) = (2 : ℝ)^r • Power.read v := by
  induction r with
  | zero => simp [doublePow]
  | succ r ih => rw [doublePow,read_plus,ih,pow_succ',mul_smul,two_smul]

private def dilated (r : Multi n → ℕ) (l : Table n) : Table n :=
  l.map fun p => (p.1,doublePow p.2 (r p.1))

private theorem coeff_dilated (r : Multi n → ℕ) (l : Table n) (k : Multi n) :
    Power.read (coeff (dilated r l) k) = (2 : ℝ)^(r k) • Power.read (coeff l k) := by
  induction l with
  | nil => simp [dilated,coeff]
  | cons p l ih =>
    by_cases h : p.1 = k
    · simp only [dilated,List.map_cons,coeff,List.foldr_cons,h,ite_true,read_plus,
        read_doublePow,smul_add] at ih ⊢
      rw [ih]
    · simpa [dilated,coeff,h] using ih

private theorem scaled_term (c : ℝ) (x : Space n) (k : Multi n) :
    monomial (c • x) k = c^(degree k) * monomial x k := by
  simp only [monomial,degree,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,
    smul_eq_mul,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,pow_add]
  ring

private theorem eval_dilated (l : Table n) (x : Space n) :
    eval (dilated degree l) x = eval l ((2 : ℝ) • x) := by
  apply (represents _ _).unique
  apply (represents l _).congr_fun
  intro k
  rw [coeff_dilated,scaled_term,smul_smul,mul_comm]

private theorem eval_multiple (l : Table n) (x : Space n) :
    eval (dilated (fun _ => d) l) x = (2 : ℝ)^d • eval l x := by
  apply (represents _ _).unique
  apply ((represents l x).const_smul _).congr_fun
  intro k
  rw [coeff_dilated,smul_comm]

theorem homogeneous_coeff {l : Table n} (h : Homogeneous d (eval l)) (k : Multi n)
    (hk : Power.read (coeff l k) ≠ 0) : degree k = d := by
  have he : eval (dilated degree l) = eval (dilated (fun _ => d) l) := by
    funext x
    rw [eval_dilated,eval_multiple,h]
  have hc := coeff_of_eval_eq he k
  rw [coeff_dilated,coeff_dilated] at hc
  exact pow_right_injective₀ (by norm_num : (0:ℝ) < 2) (by norm_num)
    (smul_left_injective ℝ hk hc)

theorem homogeneous_domain {n d i : ℕ} (hd : 0 < d) (h : Homogeneous d (field n i))
    (hn : ∃ x, field n i x ≠ 0) : Domain n d i := by
  refine ⟨?_,fun k hk => by_contra fun hc => hk.ne (homogeneous_coeff h k hc).symm,?_⟩
  · simpa [zero_pow hd.ne'] using h 0 0
  obtain ⟨x,hx⟩ := hn
  by_contra! hz
  apply hx
  apply (represents (decode n i) x).unique
  apply hasSum_zero.congr_fun
  intro k
  have hc : Power.read (coeff (decode n i) k) = 0 := by
    by_contra hu
    exact hu (hz k (homogeneous_coeff h k hu))
  rw [hc,smul_zero]

end Stability.Poly

