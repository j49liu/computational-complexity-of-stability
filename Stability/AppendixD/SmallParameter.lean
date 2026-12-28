import Stability.AppendixD.WaveScale
import Stability.AppendixD.HomogeneousStep

/-! # Choosing the parameter without deciding the arithmetic predicate

The exponent of the dyadic cutoff depends only on the bounds for
the weight and the two harmonic errors. All bounds are monotone
under further decreases of the parameter.
-/
noncomputable section
namespace Stability.Isolation.ClockTime
open Real Plane Euler Scalar Numeric Stability.Radial.Template Passage

variable {s A C H : ℝ} {m : ℕ}

theorem cutoff (m : ℕ) (A : ℝ) (ha : 0 ≤ A) {C d : ℕ → ℕ}
    (hc : Primrec C) (hd : Primrec d) :
    ∃ c : ℕ → QCode, Primrec c ∧ ∀ e, 0 < val (c e) ∧ val (c e) ≤ ((2:ℝ)^d e)⁻¹ ∧
      ∀ s, 0 < s → s ≤ val (c e) → Small m s A (C e) := by
  obtain ⟨K,hK⟩ := exists_nat_gt (1024*A + 65536*A^2/κ + 256/κ)
  let r := fun e => d e + K*(C e+1) + 1
  have hr : Primrec r := Primrec.succ.comp (Primrec.nat_add.comp hd
    (Primrec.nat_mul.comp (.const K) (Primrec.succ.comp hc)))
  refine ⟨fun e => invQ (qpow (natQ 2) (r e)),
    invQ_pr.comp (qpow_pr.comp (.const _) hr),fun e => ?_⟩
  rw [show val (invQ (qpow (natQ 2) (r e))) = ((2:ℝ)^r e)⁻¹ by simp]
  have hpow : (2:ℝ)^d e ≤ 2^r e :=
    pow_le_pow_right₀ (by norm_num) (by unfold r; omega)
  refine ⟨by positivity,inv_anti₀ (by positivity) hpow,fun s hs hu => ?_⟩
  have hκ := κ_pos
  have h₁ : (r e:ℝ)*s ≤ 1 := by
    have h₂ : (r e:ℝ) ≤ 2^r e := by exact_mod_cast (Nat.lt_two_pow_self (n := r e)).le
    exact (mul_le_mul h₂ hu hs.le (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity))
  have h₂ : (K:ℝ)*((C e:ℝ)+1)*s ≤ 1 := by
    apply le_trans _ h₁
    apply mul_le_mul_of_nonneg_right _ hs.le
    unfold r
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) (d e)]
  have h₃ : (K:ℝ)*s ≤ 1 := by linarith [show 0 ≤ (K:ℝ)*C e*s by positivity]
  refine ⟨hs,hu.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))),ha,
    Nat.cast_nonneg _,?_,?_,?_⟩
  · have : 1024*A ≤ K := by
      linarith [show 0 ≤ 65536*A^2/κ by positivity,show 0 ≤ 256/κ by positivity]
    linarith [mul_le_mul_of_nonneg_right this hs.le]
  · have h : 65536*A^2/κ ≤ K := by linarith [show 0 ≤ 256/κ by positivity]
    linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hκ).mp h) hs.le,
      mul_le_mul_of_nonneg_left h₃ hκ.le]
  · have h : 256/κ ≤ K := by linarith [show 0 ≤ 65536*A^2/κ by positivity]
    have ht : (K:ℝ)*C e*s ≤ 1 := by linarith [show 0 ≤ (K:ℝ)*s by positivity]
    linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hκ).mp h)
      (by positivity : 0 ≤ (C e:ℝ)*s),mul_le_mul_of_nonneg_left ht hκ.le]

theorem Small.phase_tol (z : Small m s A C) (hs : s ≤ H) :
    remainder m s C ≤ height m s*H/64 := by
  have ht := z.pos
  have h := pow_le_of_le_one ht.le z.unit (by decide : (3:ℕ) ≠ 0)
  linarith [z.err,mul_le_mul_of_nonneg_left (h.trans hs) (height_pos m ht).le,
    mul_pos (height_pos m ht) (ht.trans_le hs)]

theorem Small.step {θ p : ℝ → ℝ} {a b ρ : ℝ} (z : Small m s A C)
    (S : Signal (densityBound m s A)) (hs : s ≤ H)
    (h : Phase θ p a b ρ S.phase) (ht : θ b = θ a + 2*π)
    (he : Bound S 1 (height m s*H) (remainder m s C))
    (hr : ρ ≤ densityBound m s A) (hr' : ρ ≤ height m s*s/1024) :
    Step (height m s*H) (p a) (p b) := by
  have hH := z.pos.trans_le hs
  have hu := height_pos m z.pos
  have hb := S.phase.nonneg
  apply h.step (by positivity) (by linarith [z.linear_bound]) _
    (he.first (z.phase_tol hs) (by positivity) ht _)
  nlinarith [z.quadratic_bound,mul_le_mul_of_nonneg_left hs hu.le,
    mul_le_mul_of_nonneg_left hr hb,mul_pos hu z.pos]

theorem Small.hom_tol (z : Small m s A C) : remainder m s C ≤ height m s/16 := by
  linarith [z.phase_tol z.unit,height_pos m z.pos]

theorem Small.hom_upper (z : Small m s A C) :
    8*(2*densityBound m s A * (8*(densityBound m s A + 0))) ≤ height m s/8 := by
  nlinarith [z.quadratic_bound,mul_le_mul_of_nonneg_left z.unit (height_pos m z.pos).le,
    height_pos m z.pos]

theorem Small.hom_lower {ρ : ℝ} (z : Small m s A C)
    (hr : ρ ≤ densityBound m s A) (hr' : ρ ≤ height m s*s/1024) :
    8*(ρ+2*densityBound m s A * (8*(densityBound m s A + ρ))) ≤ height m s/8 := by
  have hb : 0 ≤ densityBound m s A :=
    mul_nonneg z.weight (pow_nonneg z.pos.le _)
  nlinarith [z.quadratic_bound,mul_le_mul_of_nonneg_left z.unit (height_pos m z.pos).le,
    mul_le_mul_of_nonneg_left hr hb,height_pos m z.pos]

end Stability.Isolation.ClockTime
