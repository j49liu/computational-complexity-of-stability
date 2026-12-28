import Stability.AppendixD.Geometry.Polar
import Stability.AppendixD.Geometry.Dynamics

/-! # An explicit periodic orbit at every positive radius -/
noncomputable section
namespace Stability.Isolation.Geometry.Model
open Real

variable {m : Model}

/-- A stopped clock freezes the first plane. Its cancelled second
angular coefficient is independent of the argument of the second plane. -/
def Endpoint (m : Model) (θ : ℝ) :=
  ∀ r : ℝ, 0 < r → ∀ p : ℝ, m.D (point r r θ p) = 0 ∧
    m.P (point r r θ p) = m.P (point r r θ 0)

theorem periodic_circle (h : m.Regular) {θ : ℝ} (he : m.Endpoint θ)
    {r : ℝ} (hr : 0 < r) :
    ∃ ω : ℝ, ω ≠ 0 ∧ let γ := fun t => point r r θ (ω*t)
    (∀ t, HasDerivAt γ (m.field (γ t)) t) ∧ Function.Periodic γ (2*π/ω) ∧
    γ (π/ω) ≠ γ 0 ∧ ∀ t, X (γ t) = 2*r^2 := by
  let ω := (r^2+r^2)^m.ℓ * m.P (point r r θ 0) / 2
  have hstop (p : ℝ) := h.stop (point r r θ p)
    (by rw [Z_point]; positivity) (by rw [W_point]; positivity) (he r hr p).1
  have hw : ω ≠ 0 :=
    div_ne_zero (mul_ne_zero (by positivity) (hstop 0).2) two_ne_zero
  refine ⟨ω,hw,fun t => ?_,fun t => ?_,?_,fun t => ?_⟩
  · have hv (p : ℝ) : m.field (point r r θ p) = rotate 0 0 ω (point r r θ p) := by
      obtain ⟨ha,hc⟩ := cone_rates h (hstop p).1
      rw [field,ha,B,C,hc,(he r hr p).1,(he r hr p).2,X_point,mul_zero,zero_div,add_zero]
    dsimp only
    rw [hv]
    have h₀ : HasDerivAt (fun _ : ℝ => r) (0*r) t := by
      simpa using hasDerivAt_const t r
    exact point_deriv (z := fun _ => r) (w := fun _ => r) (θ := fun _ => θ)
      (φ := fun s => ω*s) h₀ h₀ (hasDerivAt_const t θ)
      (by simpa using (hasDerivAt_id' t).const_mul ω)
  · dsimp only
    rw [mul_add,mul_div_cancel₀ _ hw]
    simp [point,circle,cos_add_two_pi,sin_add_two_pi]
  · dsimp only
    rw [mul_div_cancel₀ _ hw,mul_zero]
    intro hh
    have hm : -r = r := by simpa [point,circle] using congrArg (fun x : State => x.2 0) hh
    linarith
  · dsimp only
    rw [X_point,two_mul]

theorem periodic_near (h : m.Regular) {θ : ℝ} (he : m.Endpoint θ) : PeriodicNear m.field := by
  intro ε hε
  obtain ⟨ω,hw,hd,hp,hn,hx⟩ := periodic_circle h he (half_pos hε)
  refine ⟨_,hd,?_,⟨_,hn⟩,fun t => ?_⟩
  · rcases hw.lt_or_gt with hn'|hp'
    · exact ⟨_,neg_pos.mpr (div_neg_of_pos_of_neg (by positivity) hn'),hp.neg⟩
    exact ⟨_,div_pos (by positivity) hp',hp⟩
  · apply lt_of_pow_lt_pow_left₀ 2 hε.le
    exact ((norm_sq _).trans_eq (hx t)).trans_lt (by nlinarith [sq_pos_of_pos hε])

end Stability.Isolation.Geometry.Model
