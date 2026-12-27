import Stability.Section03.LSLift

/-! Chain rule in the doubled-angle chart. Both trigonometric identities
are used, so the argument has no exceptions on a coordinate axis. -/
noncomputable section
namespace Stability.Pulses.Word
open Filter Topology Real Stability.Pulses.Lie Coordinate

theorem polar {a b q θ : ℝ → ℝ} {s A B : ℝ}
    (ha : HasDerivAt a (A*a s - B*b s) s)
    (hb : HasDerivAt b (A*b s + B*a s) s)
    (hp : 0 < q s) (hr : ∀ u, a u ^ 2 + b u ^ 2 = q u)
    (hc : ∀ u, cos (θ u) * q u = a u ^ 2 - b u ^ 2)
    (hs : ∀ u, sin (θ u) * q u = 2 * a u * b u)
    (hθ : DifferentiableAt ℝ θ s) :
    HasDerivAt q (2*A*q s) s ∧ HasDerivAt θ (2*B) s := by
  have hq : HasDerivAt q (2*A*q s) s := by
    convert! (ha.pow 2).add (hb.pow 2) using 1
    · exact (funext hr).symm
    · rw [← hr s]; ring
  refine ⟨hq,?_⟩
  have h₁ := ((hθ.hasDerivAt.cos.mul hq).congr_of_eventuallyEq
    (show (fun u => a u^2 - b u^2) =ᶠ[𝓝 s] _ from
      Eventually.of_forall (fun u => (hc u).symm))).unique ((ha.pow 2).sub (hb.pow 2))
  have h₂ := ((hθ.hasDerivAt.sin.mul hq).congr_of_eventuallyEq
    (show (fun u => 2*a u*b u) =ᶠ[𝓝 s] _ from
      Eventually.of_forall (fun u => (hs u).symm))).unique ((ha.const_mul 2).mul hb)
  norm_num at h₁ h₂
  have he : deriv θ s = 2*B := by
    by_contra hne
    have hv : sin (θ s) * q s * (deriv θ s - 2*B) = 0 := by
      linear_combination -h₁ + (2*A)*(hc s) - (2*B)*(hs s)
    have hw : cos (θ s) * q s * (deriv θ s - 2*B) = 0 := by
      linear_combination h₂ - (2*A)*(hs s) - (2*B)*(hc s)
    have he := sin_sq_add_cos_sq (θ s)
    rw [mul_eq_zero.mp (mul_eq_zero.mp hv |>.resolve_right (sub_ne_zero.mpr hne))
      |>.resolve_right hp.ne',
      mul_eq_zero.mp (mul_eq_zero.mp hw |>.resolve_right (sub_ne_zero.mpr hne))
      |>.resolve_right hp.ne'] at he
    norm_num at he
  exact he ▸ hθ.hasDerivAt

theorem chart_phase {r : ℝ → Chart} {s A B : ℝ}
    (ha : HasDerivAt (fun u => (r u).pt w₁)
      (A*(r s).pt w₁-B*(r s).pt w₂) s)
    (hb : HasDerivAt (fun u => (r u).pt w₂)
      (A*(r s).pt w₂+B*(r s).pt w₁) s)
    (hφ : DifferentiableAt ℝ (fun u => (r u).x.2) s) :
    HasDerivAt (fun u => (r u).x) (2*A*(r s).x.1,2*B) s := by
  have h := polar (q := fun u => (r u).x.1) ha hb (r s).pos
    (fun u => (r u).radius) (θ := fun u => (r u).x.2)
    (fun u => by rw [(r u).phase_cos,(r u).radius,div_mul_cancel₀ _ (r u).pos.ne'])
    (fun u => by rw [(r u).phase_sin,(r u).radius,div_mul_cancel₀ _ (r u).pos.ne']) hφ
  exact h.1.prodMk h.2

end Stability.Pulses.Word
