import Stability.Section11.GaussianSeries

/-! # Global bounds after Gaussian damping

The univariate factor exp(−x²)x^k is bounded by k!. Its derivative is
a sum of two factors of the same form. Products over the coordinates
and sums over the list preserve boundedness and Lipschitz continuity. -/
noncomputable section
namespace Stability.Gaussian
open Plane Pad Power Finset
open scoped NNReal

variable {E G : Type} [NormedAddCommGroup E] [NormedAddCommGroup G]

def Controlled (f : E → G) : Prop :=
  ∃ A L : ℝ≥0, (∀ x, ‖f x‖ ≤ A) ∧ LipschitzWith L f

namespace Controlled

theorem constant (g : G) : Controlled (fun _ : E => g) :=
  ⟨‖g‖₊,0,fun _ => le_rfl,lipschitzWith_iff_norm_sub_le.mpr (by simp)⟩

theorem add {f g : E → G} (hf : Controlled f) (hg : Controlled g) :
    Controlled (fun x => f x + g x) := by
  obtain ⟨A,L,hA,hL⟩ := hf
  obtain ⟨B,M,hB,hM⟩ := hg
  exact ⟨A+B,L+M,fun x => (norm_add_le _ _).trans (add_le_add (hA x) (hB x)),hL.add hM⟩

theorem mul {f g : E → ℝ} (hf : Controlled f) (hg : Controlled g) :
    Controlled (fun x => f x * g x) := by
  obtain ⟨A,L,hA,hL⟩ := hf
  obtain ⟨B,M,hB,hM⟩ := hg
  refine ⟨A*B,L*B+A*M,?_,lipschitzWith_iff_norm_sub_le.mpr ?_⟩
  · intro x
    rw [norm_mul]
    exact mul_le_mul (hA x) (hB x) (norm_nonneg _) A.coe_nonneg
  intro x y
  rw [show f x*g x - f y*g y = (f x-f y)*g x + f y*(g x-g y) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add
    (mul_le_mul (hL.norm_sub_le x y) (hB x) (norm_nonneg _) (by positivity))
    (mul_le_mul (hA y) (hM.norm_sub_le x y) (norm_nonneg _) A.coe_nonneg)).trans_eq ?_
  push_cast
  ring

theorem smul_const [NormedSpace ℝ G] {f : E → ℝ} (hf : Controlled f) (v : G) :
    Controlled (fun x => f x • v) := by
  obtain ⟨A,L,hA,hL⟩ := hf
  refine ⟨A*‖v‖₊,L*‖v‖₊,?_,lipschitzWith_iff_norm_sub_le.mpr ?_⟩
  · intro x
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hA x) (norm_nonneg _)
  intro x y
  rw [← sub_smul,norm_smul]
  refine (mul_le_mul_of_nonneg_right (hL.norm_sub_le x y) (norm_nonneg _)).trans_eq ?_
  push_cast
  ring

theorem comp {f : ℝ → G} (hf : Controlled f) {g : E → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) : Controlled (f ∘ g) := by
  obtain ⟨A,L,hA,hL⟩ := hf
  exact ⟨A,L*K,fun x => hA (g x),hL.comp hg⟩

theorem prod {d : ℕ} {f : Fin d → E → ℝ} (h : ∀ i, Controlled (f i)) :
    Controlled (fun x => ∏ i, f i x) := by
  suffices ∀ s : Finset (Fin d), Controlled (fun x => ∏ i ∈ s, f i x) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (constant (E := E) (1:ℝ))
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i).mul ih

end Controlled

def factor (k : ℕ) (x : ℝ) := Real.exp (-(x^2)) * x^k

theorem factor_bound (k : ℕ) (x : ℝ) : ‖factor k x‖ ≤ (k.factorial:ℝ) := by
  rw [factor,Real.norm_eq_abs,abs_mul,Real.abs_exp,abs_pow,Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _)]
  rcases le_total |x| 1 with h | h
  · exact (pow_le_one₀ (abs_nonneg x) h).trans
      (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (sq_nonneg x))
        (by exact_mod_cast Nat.factorial_pos k))
  · have hx : |x| ≤ x^2 := by nlinarith [sq_abs x]
    exact (pow_le_pow_left₀ (abs_nonneg _) hx k).trans
      ((div_le_iff₀ (by positivity : 0 < (k.factorial:ℝ))).mp
        (Real.pow_div_factorial_le_exp _ (sq_nonneg _) _))

theorem factor_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (factor k) (-2 * factor (k+1) x + (k:ℝ)*factor (k-1) x) x := by
  convert! ((((hasDerivAt_id' x).pow 2).neg.exp).mul ((hasDerivAt_id' x).pow k)) using 1
  simp only [factor,pow_succ,Nat.cast_ofNat,Nat.reduceSub,Pi.neg_apply,Pi.pow_apply,Pi.mul_apply]
  ring

theorem factor_control (k : ℕ) : Controlled (factor k) := by
  let L : ℝ≥0 := 2 * ↑(k+1).factorial + (k:ℝ≥0) * ↑(k-1).factorial
  refine ⟨↑k.factorial,L,factor_bound k,?_⟩
  apply lipschitzWith_of_nnnorm_deriv_le (fun x => (factor_deriv k x).differentiableAt)
  intro x
  rw [← NNReal.coe_le_coe,coe_nnnorm,(factor_deriv k x).deriv]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_neg,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    Real.norm_of_nonneg (Nat.cast_nonneg k)]
  simpa only [L,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_natCast] using
    add_le_add (mul_le_mul_of_nonneg_left (factor_bound (k+1) x) (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left (factor_bound (k-1) x) (Nat.cast_nonneg k))

variable {n : ℕ}

theorem monomial_control (a : Multi n) :
    Controlled (fun x : Space n => Damping.weight x * monomial x a) := by
  let f (i : Fin (n+2)) (x : Space n) := factor (powers a i) ((sep n).symm x i)
  have he : (fun x : Space n => Damping.weight x * monomial x a) =
      (fun x => ∏ i, f i x) := by
    funext x
    simp only [f,factor,prod_mul_distrib,← Real.exp_sum,sum_neg_distrib,
      Damping.weight,Endpoint.squared,monomial_powers]
  rw [he]
  apply Controlled.prod
  intro i
  let p : Space n →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (sep n).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact (factor_control _).comp p.lipschitzWith

theorem list_control (l : Poly.Table n) : Controlled (Damping.damp (Poly.eval l)) := by
  unfold Damping.damp
  induction l with
  | nil => simpa [Poly.eval] using (Controlled.constant (E := Space n) (0:Space n))
  | cons p l ih =>
    have h := ((monomial_control p.1).smul_const (Power.read p.2)).add ih
    simpa only [Poly.eval,List.map_cons,List.sum_cons,smul_add,smul_smul] using h

theorem global_lipschitz (n e : ℕ) : ∃ L, LipschitzWith L (Damping.damp (Poly.field n e)) := by
  obtain ⟨_,L,_,hL⟩ := list_control (Poly.decode n e)
  exact ⟨L,hL⟩

end Stability.Gaussian
