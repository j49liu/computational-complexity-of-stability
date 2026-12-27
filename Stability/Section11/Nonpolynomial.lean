import Stability.Section01.Four

/-! ## Excluding polynomial fields in the analytic GAS classification

The damping of the planar interpolation family decays on a real ray.
The first component is nonzero somewhere on that ray, but is bounded
and vanishes at the origin. This rules out real polynomial coordinates,
independently of the chosen Taylor index. -/
noncomputable section
namespace Stability
open Plane Pad Power Scalar Interpolation Filter

def PolynomialField {n : ℕ} (F : Space n → Space n) :=
  ∀ i : Axis n, ∃ P : MvPolynomial (Axis n) ℝ, ∀ x : Axis n → ℝ,
    component i (F (split x)) = MvPolynomial.aeval x P

namespace Nonexpansion
open Euler.Net

theorem ray {n : ℕ} (v : Axis n → ℝ) (P : MvPolynomial (Axis n) ℝ) :
    ∃ p : Polynomial ℝ, ∀ t : ℝ, p.eval t = MvPolynomial.aeval (t • v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a, by simp⟩
  | add P Q ih ik =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := ik
    exact ⟨p+q,by simp [hp,hq]⟩
  | mul_X P i ih =>
    obtain ⟨p,hp⟩ := ih
    exact ⟨p * (Polynomial.X * Polynomial.C (v i)),by
      simp [hp]
      intro t
      exact Or.inl (mul_comm _ _)⟩

private theorem bounded (p : Instance) (e : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    |(-Uniform.radial p.w e) (t^2) * t| ≤ Real.exp 400 := by
  have h := Uniform.shrink p.w e (sq_nonneg t) (z := (t^2 : ℝ))
    (by rw [sub_self,norm_zero]; positivity)
  rw [← Uniform.real,Complex.norm_real,Real.norm_eq_abs] at h
  have ht' : 0 ≤ t := by linarith
  rw [Pi.neg_apply,abs_mul,abs_neg,abs_of_nonneg ht']
  have h1 : t ≤ (2^e * t^2)^2 := by
    have h2 : 1 ≤ (2:ℝ)^e := one_le_pow₀ (by norm_num)
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg t)
    nlinarith [sq_nonneg (2^e * t^2 - 1)]
  have h2 := Real.add_one_le_exp ((2^e * t^2)^2)
  apply (mul_le_mul h (show t ≤ Real.exp ((2^e*t^2)^2) by linarith)
    ht' (Real.exp_pos _).le).trans
  rw [← Real.exp_add,sub_add_cancel]

theorem not_polynomial (p : Instance) (e n : ℕ) :
    ¬ PolynomialField (field n (Series.cart (-Uniform.radial p.w e))) := by
  intro hf
  let v : Axis n → ℝ := fun i => if i = Sum.inl 0 then 1 else 0
  obtain ⟨P,hP⟩ := hf (Sum.inl 0)
  obtain ⟨f,hf⟩ := ray v P
  have hx (t : ℝ) : f.eval t = (-Uniform.radial p.w e) (t^2) * t := by
    rw [hf,← hP]
    simp [component,field,Series.cart,Pad.split,v]
  have hdeg : f.degree ≤ 0 := by
    by_contra! hd
    obtain ⟨t,ht,hgt⟩ := ((eventually_ge_atTop (1:ℝ)).and
      ((f.abs_tendsto_atTop hd).eventually (eventually_gt_atTop (Real.exp 400)))).exists
    exact (bounded p e ht).not_gt (by rw [← hx]; exact hgt)
  have he : f.eval (1/2) = f.eval 0 := by rw [Polynomial.eq_C_of_degree_le_zero hdeg]; simp
  rw [hx,hx,Pi.neg_apply,mul_zero] at he
  have h₀ := (neg_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (by norm_num)))
  have hz := (mul_eq_zero.mp h₀).resolve_left (Real.exp_pos _).ne'
  obtain ⟨k,hk,_⟩ := (zeros p.w e (by norm_num : (0:ℝ) < (1/2)^2)).mp hz
  linarith [Nat.cast_nonneg (α := ℝ) k]

def Nonpoly (n i : ℕ) :=
  ∃ F : Space n → Space n, Accepts i F ∧ ¬ PolynomialField F

theorem nonpoly_gas_complete (n : ℕ) : CompleteOn PiTwo (Nonpoly n) (Stable n) := by
  obtain ⟨Q,hQ,h⟩ := universal_upper n
  obtain ⟨g,hg,ha⟩ := interpolation_family n (fun F => ¬ PolynomialField F)
    (fun p e => not_polynomial p e n)
  refine ⟨⟨Q,hQ,fun i hi => ?_⟩,fun P hP => ?_⟩
  · obtain ⟨F,hF,_⟩ := hi
    exact h i ⟨F,hF⟩
  obtain ⟨f,hf,hf'⟩ := Index.total_complete.2 P hP
  refine ⟨g ∘ f,hg.to_comp.comp hf,fun e => ?_⟩
  obtain ⟨⟨F,hF,_,_,hn⟩,hh⟩ := ha (f e)
  exact ⟨⟨_,hF,hn⟩,(hf' e).trans hh.symm⟩

end Nonexpansion
end Stability
