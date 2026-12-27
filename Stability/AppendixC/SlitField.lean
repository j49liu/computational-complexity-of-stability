import Stability.AppendixC.SlitDynamics

/-! # The five-coordinate auxiliary differential equation in Appendix C

We use the scalar component of V' as a common coefficient for Y and T.
This keeps its cancellation in the derivative of Y/T explicit. -/
noncomputable section
namespace Stability.Slit
open Real Set Filter Topology Turns
open Complex (I)
open scoped ComplexConjugate

structure Path where
  z : ℝ → ℂ
  Y : ℝ → ℂ
  T : ℝ → ℝ

namespace Path

variable (X : Path)

def ζ (t : ℝ) := X.z t ^ 2
def L (t : ℝ) := ‖X.z t‖^2
def A (t : ℝ) := ‖X.Y t‖^2 + X.T t ^ 2
def s (t : ℝ) := X.L t + X.A t
def D (t : ℝ) := X.A t + X.s t * X.L t
def q (t : ℝ) := X.s t * X.L t / X.D t
def p (t : ℝ) := X.A t / (X.s t * X.L t)
def ω (t : ℝ) := X.L t / X.s t
def W (t : ℝ) := X.Y t / X.T t
def u (t : ℝ) := X.T t ^ 2 / X.D t
def P (C t : ℝ) := -(X.q t ^ 8) - X.s t ^ 2 + C * X.q t ^ 4 * X.u t * X.s t
def g (C t : ℝ) : ℂ := ((2*X.P C t:ℝ):ℂ) + I
def v (C t : ℝ) : ℂ := (X.ω t:ℂ) * X.g C t
def M (C : ℝ) (F : ℂ → ℂ) (t : ℝ) :=
  X.g C t * (1 / (X.s t:ℂ)^2 +
    X.ω t * (X.s t:ℂ)^2 * X.A t * conj (X.ζ t) / (X.D t:ℂ)^4) * X.Y t +
    X.v C t / X.D t * (1-I*F (X.ζ t)) * X.T t
def μ (C : ℝ) (F : ℂ → ℂ) (t : ℝ) :=
  X.P C t * (1+X.ω t) - inner ℝ (X.Y t) (X.M C F t)

theorem L_nonneg (t : ℝ) : 0 ≤ X.L t := sq_nonneg _
theorem A_nonneg (t : ℝ) : 0 ≤ X.A t := add_nonneg (sq_nonneg _) (sq_nonneg _)
theorem norm_ζ (t : ℝ) : ‖X.ζ t‖ = X.L t := norm_pow _ _
theorem v_im (C t : ℝ) : (X.v C t).im = X.ω t := by simp [v,g]

end Path

structure Orbit (C : ℝ) (F : ℂ → ℂ) (X : Path) : Prop where
  pos : ∀ t, 0 ≤ t → 0 < X.s t
  z : ∀ t, 0 ≤ t → HasDerivAt X.z (X.v C t / 2 * X.z t) t
  Y : ∀ t, 0 ≤ t → HasDerivAt X.Y
    (X.μ C F t • X.Y t + X.A t • X.M C F t) t
  T : ∀ t, 0 ≤ t → HasDerivAt X.T (X.μ C F t * X.T t) t

namespace Orbit

variable {X : Path} {C t : ℝ} {F : ℂ → ℂ}
variable (h : Orbit C F X)
include h

theorem Dpos (ht : 0 ≤ t) : 0 < X.D t := by
  have hs := h.pos t ht
  rcases (X.L_nonneg t).eq_or_lt with he|hl
  · unfold Path.D
    unfold Path.s at hs
    rw [← he,zero_add] at hs
    rwa [← he,mul_zero,add_zero]
  exact add_pos_of_nonneg_of_pos (X.A_nonneg t) (mul_pos hs hl)

theorem ζ_deriv (ht : 0 ≤ t) : HasDerivAt X.ζ (X.ζ t * X.v C t) t := by
  convert (h.z t ht).pow 2 using 1
  · rfl
  norm_num [Path.ζ]
  ring

theorem L_deriv (ht : 0 ≤ t) :
    HasDerivAt X.L (2 * X.P C t * X.ω t * X.L t) t := by
  convert (h.z t ht).norm_sq using 1
  · rfl
  rw [Complex.inner,mul_assoc _ (X.z t),Complex.mul_conj,Complex.normSq_eq_norm_sq,Path.v,Path.g]
  simp only [Path.L]
  simp [Complex.mul_re, sq]
  ring

theorem A_deriv (ht : 0 ≤ t) :
    HasDerivAt X.A (2 * X.P C t * (1+X.ω t) * X.A t) t := by
  convert (h.Y t ht).norm_sq.add ((h.T t ht).pow 2) using 1
  · rfl
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  norm_num [Path.A,Path.μ]
  ring

theorem s_deriv (ht : 0 ≤ t) :
    HasDerivAt X.s (2 * X.P C t * X.s t) t := by
  convert (h.L_deriv ht).add (h.A_deriv ht) using 1
  · rfl
  have he : X.ω t * (X.L t + X.A t) = X.L t :=
    div_mul_cancel₀ _ (h.pos t ht).ne'
  change 2 * X.P C t * (X.L t + X.A t) = _
  linear_combination -(2 * X.P C t) * he

theorem q_deriv (ht : 0 ≤ t) : HasDerivAt X.q 0 t := by
  have hd := (h.s_deriv ht).mul (h.L_deriv ht)
  convert hd.div ((h.A_deriv ht).add hd) (h.Dpos ht).ne' using 1
  · rfl
  simp only [Pi.mul_apply,Pi.add_apply]
  ring

theorem q_constant (ht : 0 ≤ t) : X.q t = X.q 0 := by
  have hm := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := t)
    (C := 0) (f := X.q) (f' := fun _ => 0)
    (fun x hx => (h.q_deriv hx.1).hasDerivWithinAt) (fun x _ => by simp)
    t (right_mem_Icc.mpr ht)
  simpa only [zero_mul,norm_le_zero_iff,sub_eq_zero] using hm

theorem q_pos (hL : 0 < X.L 0) (ht : 0 ≤ t) : 0 < X.q t := by
  rw [h.q_constant ht]
  exact div_pos (mul_pos (h.pos _ le_rfl) hL) (h.Dpos le_rfl)

theorem L_pos (hL : 0 < X.L 0) (ht : 0 ≤ t) : 0 < X.L t := by
  rcases (X.L_nonneg t).eq_or_lt with he|hl
  · have hq := h.q_pos hL ht
    simp [Path.q,← he] at hq
  exact hl

theorem q_formula (hL : 0 < X.L 0) (ht : 0 ≤ t) : X.q t = 1/(1+X.p t) := by
  have hs := h.pos _ ht
  have hl := h.L_pos hL ht
  have h₁ : 1+X.p t = X.D t/(X.s t*X.L t) := by
    rw [Path.p,Path.D,add_comm (X.A t),add_div,div_self (mul_pos hs hl).ne']
  rw [Path.q,h₁,one_div_div]

theorem p_constant (hL : 0 < X.L 0) (ht : 0 ≤ t) : X.p t = X.p 0 := by
  have he := h.q_constant ht
  rw [h.q_formula hL ht,h.q_formula hL le_rfl,one_div,one_div,inv_inj] at he
  exact add_left_cancel he

theorem ω_formula (hL : 0 < X.L 0) (ht : 0 ≤ t) : X.ω t = 1/(1+X.p 0*X.s t) := by
  have hs := h.pos _ ht
  have hl := h.L_pos hL ht
  rw [← h.p_constant hL ht,Path.p,Path.ω]
  have he : 1 + X.A t/(X.s t*X.L t)*X.s t = X.s t / X.L t := by
    field_simp
    exact (show X.L t + X.A t = X.s t from rfl)
  rw [he,one_div_div]

theorem ζ_formula (hL : 0 < X.L 0) (ht : 0 ≤ t) :
    ‖X.ζ t‖ = X.s t/(1+X.p 0*X.s t) := by
  rw [Path.norm_ζ,← mul_one_div,← h.ω_formula hL ht,Path.ω,mul_div_cancel₀ _ (h.pos _ ht).ne']

theorem b_formula (ht : 0 ≤ t) : 1-X.q 0 = X.A t/X.D t := by
  rw [← h.q_constant ht,Path.q,← div_self (h.Dpos ht).ne',← sub_div,Path.D,add_sub_cancel_right]

theorem radial (hc : C ∈ Icc (0:ℝ) (2+1/1000)) (hL : 0 < X.L 0) :
    Radial C (X.q 0) X.s X.u := by
  refine ⟨hc,h.q_pos hL le_rfl,h.pos,fun t ht => ?_,fun t ht => ?_⟩
  · rw [h.b_formula ht]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (h.Dpos ht).le
  simpa only [Turns.radial,Path.P,h.q_constant ht] using h.s_deriv ht

end Orbit
end Stability.Slit
