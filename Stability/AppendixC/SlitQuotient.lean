import Stability.AppendixC.SlitField

/-! # Cancellation of the scalar component in the quotient Y/T -/
noncomputable section
namespace Stability.Slit.Orbit
open Real Set Filter Topology Turns
open Complex (I)
open scoped ComplexConjugate

variable {X : Path} {C t : ℝ} {F : ℂ → ℂ}
variable (h : Orbit C F X)
include h

theorem u_formula (ht : 0 ≤ t) (hT : X.T t ≠ 0) :
    X.u t = (1-X.q 0) / (1+‖X.W t‖^2) := by
  rw [h.b_formula ht,Path.W,norm_div,Complex.norm_real,Real.norm_eq_abs,div_pow,sq_abs]
  have he : 1 + ‖X.Y t‖^2 / X.T t ^ 2 = X.A t / X.T t ^ 2 := by
    rw [Path.A,add_comm,add_div,div_self (pow_ne_zero _ hT)]
  have ha : 0 < X.A t := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hT)
  rw [he,Path.u]
  field_simp

theorem c_over_ζ (hL : 0 < X.L 0) (ht : 0 ≤ t) :
    (strength (X.q 0):ℂ) / X.ζ t =
      (X.s t:ℂ)^2 * (X.A t:ℂ)^2 * conj (X.ζ t) / (X.D t:ℂ)^4 := by
  have hζ : X.ζ t ≠ 0 := norm_pos_iff.mp (by rw [Path.norm_ζ]; exact h.L_pos hL ht)
  have he : conj (X.ζ t) * X.ζ t = (X.L t:ℂ)^2 := by
    rw [Complex.conj_mul',Path.norm_ζ]
  rw [div_eq_iff hζ,div_mul_eq_mul_div, mul_assoc _ (conj (X.ζ t)),he,
    strength,h.b_formula ht,← h.q_constant ht,Path.q]
  push_cast
  ring

theorem ω_mul_p (hL : 0 < X.L 0) (ht : 0 ≤ t) :
    X.ω t * X.p 0 = X.A t / X.s t ^ 2 := by
  have hl := h.L_pos hL ht
  have hs := h.pos _ ht
  rw [← h.p_constant hL ht,Path.p,Path.ω]
  field_simp

theorem M_identity (hL : 0 < X.L 0) (ht : 0 ≤ t) :
    X.A t • X.M C F t = X.v C t * (((X.p 0:ℂ) + (strength (X.q 0):ℂ)/X.ζ t)*X.Y t +
      ((1-X.q 0:ℝ):ℂ)*(1-I*F (X.ζ t))*X.T t) := by
  have he := congrArg Complex.ofReal (h.ω_mul_p hL ht)
  push_cast at he
  rw [h.c_over_ζ hL ht,h.b_formula ht,Complex.ofReal_div,Complex.real_smul,
    Path.M,Path.v]
  linear_combination -(X.g C t * X.Y t) * he

theorem W_deriv (hL : 0 < X.L 0) (ht : 0 ≤ t) (hT : X.T t ≠ 0) :
    HasDerivAt X.W
      ((((X.p 0:ℂ) + (strength (X.q 0):ℂ) / X.ζ t)*X.W t +
        ((1-X.q 0:ℝ):ℂ) * (1-I*F (X.ζ t)))*X.v C t) t := by
  have hn := Complex.ofReal_ne_zero.mpr hT
  convert (h.Y t ht).div (h.T t ht).ofReal_comp hn using 1
  · rfl
  rw [h.M_identity hL ht,Complex.real_smul,Complex.ofReal_mul,Path.W]
  field_simp
  ring

end Stability.Slit.Orbit
