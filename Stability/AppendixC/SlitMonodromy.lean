import Stability.AppendixC.SlitSolution
import Stability.AppendixC.Turns

/-! # The affine monodromy in Lemma C.4
The primitive is shifted by a constant D so that its product with
the homogeneous solution is periodic. Reflection in the negative
real axis eliminates the term involving F. -/
noncomputable section
namespace Stability.Slit
open Real Set Filter Topology Turns
open Complex (I)
open scoped ComplexConjugate

def period : ℂ := 2*(π:ℂ)*I
def half : ℂ := (π:ℂ)*I
def phase (p : ℝ) := Complex.exp ((p:ℂ)*half)

variable {p q : ℝ} {F J K : ℂ → ℂ}

def Twisted (p : ℝ) (K : ℂ → ℂ) := ∀ w, rotation p * K (w+period) = K w

theorem H_period (p q : ℝ) (w : ℂ) :
    H p q (w+period) = rotation p * H p q w := by
  have he : Complex.exp (-(w+period)) = Complex.exp (-w) := by
    rw [Complex.exp_neg,Complex.exp_add,period,Complex.exp_two_pi_mul_I,mul_one,Complex.exp_neg]
  rw [H,H,Turns.rotation,← Complex.exp_add,exponent,he,exponent]
  congr 1
  unfold period
  push_cast
  ring

theorem H_ne (p q : ℝ) (w : ℂ) : H p q w ≠ 0 := Complex.exp_ne_zero _

theorem kernel_period (p q : ℝ) (F : ℂ → ℂ) :
    Twisted p (kernel p q F) := by
  have he : ∀ w, H p q w * kernel p q F w = forcing q F w := by
    intro w
    rw [H,kernel,← mul_assoc,← Complex.exp_add,add_neg_cancel,Complex.exp_zero,one_mul]
  intro w
  apply mul_left_cancel₀ (H_ne p q w)
  rw [← mul_assoc,mul_comm _ (rotation p),← H_period,he,he,forcing,forcing,period,
    Complex.exp_periodic]

theorem shift (hp : ∀ n : ℤ, p ≠ n)
    (hJ : ∀ w, HasDerivAt J (kernel p q F w) w) :
    ∃ D : ℂ, Twisted p (fun w => J w + D) := by
  let A := fun w => rotation p * J (w+period) - J w
  have ha : ∀ w, HasDerivAt A 0 w := by
    intro w
    have he := (((hJ _).comp w ((hasDerivAt_id' w).add_const period)).const_mul
      (rotation p)).sub (hJ w)
    simpa only [A,Function.comp_def,mul_one,kernel_period p q F w,sub_self] using! he
  have hac := is_const_of_deriv_eq_zero (f := A) (fun w => (ha w).differentiableAt)
    (fun w => (ha w).deriv)
  let D := A 0 / (1 - rotation p)
  have hd : D * (1-rotation p) = A 0 := div_mul_cancel₀ _ (sub_ne_zero.mpr
    (Ne.symm (rotation_ne hp)))
  refine ⟨D, fun w => ?_⟩
  have he : rotation p * J (w+period) - J w = D * (1-rotation p) := (hac w 0).trans hd.symm
  linear_combination he

theorem turn_formula {D : ℂ} (hD : Twisted p (fun w => J w + D))
    (q : ℝ) (κ w : ℂ) (j : ℕ) :
    H p q (w + j * period) * (J (w + j * period) + κ) =
      H p q w * J w + (D + (κ-D)*rotation p ^ j) * H p q w := by
  have he : ∀ j : ℕ, H p q (w+j*period) = rotation p ^ j * H p q w ∧
      H p q (w+j*period)*(J (w+j*period)+D) = H p q w*(J w+D) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,H_period]
      constructor
      · rw [ih.1,pow_succ']
        ring
      rw [mul_comm (rotation p),mul_assoc,hD _,ih.2]
  have h₁ := (he j).1
  have h₂ := (he j).2
  linear_combination h₂ + (κ-D) * h₁

def E (p q : ℝ) (w : ℂ) :=
  Complex.exp (-(p:ℂ)*w - (strength q:ℂ)*Complex.exp (-w))
def G (p : ℝ) (K : ℂ → ℂ) (w : ℂ) := phase p * K (w+half)
def R (p : ℝ) (K : ℂ → ℂ) (w : ℂ) := G p K w + conj (G p K (conj w))

theorem G_twist (hK : Twisted p K) : Twisted p (G p K) := by
  intro w
  rw [G,G,add_right_comm,mul_left_comm,hK]

theorem R_twist (hK : Twisted p K) : Twisted p (R p K) := by
  intro w
  have hπ : conj period = -period := by simp [period, show (2:ℂ) = 1 + 1 by norm_num]
  have hr : rotation p * conj (rotation p) = 1 := by
    rw [mul_comm,Complex.conj_mul',rotation_unit]; norm_num
  have ht := G_twist hK (conj w + -period)
  rw [add_assoc,neg_add_cancel,add_zero] at ht
  rw [R,R,mul_add,G_twist hK w,map_add,hπ,← ht,map_mul,← mul_assoc,hr,one_mul]

theorem G_deriv (hK : ∀ w, HasDerivAt K (kernel p q F w) w) (w : ℂ) :
    HasDerivAt (G p K)
      (E p q w * (((1-q:ℝ):ℂ) * (1 - I*F (-Complex.exp w)))) w := by
  have hd := ((hK _).comp w ((hasDerivAt_id' w).add_const half)).const_mul (phase p)
  have he : Complex.exp (w+half) = -Complex.exp w := by
    rw [Complex.exp_add,half,Complex.exp_pi_mul_I]; ring
  have he' : Complex.exp (-(w+half)) = -Complex.exp (-w) := by
    rw [Complex.exp_neg,he,inv_neg,Complex.exp_neg]
  have hb : phase p * Complex.exp (-exponent p q (w+half)) = E p q w := by
    rw [phase,← Complex.exp_add,exponent,he',E]
    congr 1
    ring
  rw [mul_one,kernel,← mul_assoc,hb,forcing,he] at hd
  exact hd

theorem E_conj (p q : ℝ) (w : ℂ) : conj (E p q (conj w)) = E p q w := by
  simp only [E,← Complex.exp_conj,map_sub,map_mul,map_neg,Complex.conj_ofReal,
    starRingEnd_self_apply]

theorem R_deriv (hK : ∀ w, HasDerivAt K (kernel p q F w) w)
    (hr : ∀ z, F (conj z) = conj (F z)) (w : ℂ) :
    HasDerivAt (R p K) (2 * E p q w * ((1-q:ℝ):ℂ)) w := by
  have hd := (G_deriv hK (conj w)).conj_conj
  rw [starRingEnd_self_apply,map_mul,E_conj,map_mul,Complex.conj_ofReal,
    map_sub,map_one,map_mul,Complex.conj_I,← hr,map_neg,← Complex.exp_conj,
    starRingEnd_self_apply] at hd
  convert (G_deriv hK w).add hd using 1
  · rfl
  ring

end Stability.Slit
