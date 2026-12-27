import Stability.Section07.HomDamped
import Stability.Section07.HomEscapeODEHits

/-! A bounded-gap upward chart path determines a northern orbit.
The physical solution escapes in finite time. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport
open Period.Routing.Chart.Segment

open Plane Plane.Pad.Power Radial Radial.Lift
variable {F T : E → E} {x : E} {y : ℝ → E} {k : ℕ}
variable {δ : ℝ} {G : U → U} {Q : U → ℂ} {L : U → ℝ}

namespace Damped
variable (h : Damped F k δ G Q L)
include h

theorem escape {γ : ℝ → U} {τ : ℕ → ℝ} {T : ℝ} (hk : 0 < k) (hδ : δ = 1/(1+T))
    (hg : ∀ t, HasDerivAt γ (L (γ t) • G (γ t)) t)
    (hp : ∀ t ∈ Ici 0, 0 < L (γ t)) (hz : ∀ t, Q (γ t) ≠ 0)
    (ht : StrictMono τ) (h₀ : τ 0 = 0) (hb : ∀ n, τ (n+1) - τ n ≤ T)
    (hh : ∀ n, Ray (Q (γ (τ n)))) :
    Escapes F (north (γ 0)) ∧ ¬ODE.LS F ∧ ¬ODE.LAS F ∧ ¬ODE.GAS F := by
  let q (t) := L (γ t) • logarithmic G Q (γ t)
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hq : Continuous q := (h.speed.comp hc).smul
    ((((h.mark.continuous_fderiv one_ne_zero).clm_apply h.base).comp hc).div
      (h.mark.continuous.comp hc) hz)
  have hy (t) : HasDerivAt (Q ∘ γ) (q t * Q (γ t)) t := by
    unfold q
    rw [logarithmic,smul_mul_assoc,div_mul_cancel₀ _ (hz t),← map_smul]
    exact ((h.mark.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t (hg t)
  obtain ⟨θ,hd,hr⟩ := whole_phase hq hy zero_lt_one (hz 0)
  let g := fun t => L (γ t) * (logarithmic G Q (γ t)).im
  have hθ (t) : HasDerivAt θ (g t) t := by
    simpa only [one_mul,q,Complex.smul_im,smul_eq_mul] using hd t
  let B := fun t => θ t - θ 0 - δ*t
  have hB (t) : HasDerivAt B (g t - δ) t := by
    simpa only [mul_one] using ((hθ t).sub_const (θ 0)).fun_sub ((hasDerivAt_id' t).const_mul δ)
  have ho : Orbit F (1/2) (north (γ 0)) (north ∘ γ) B := by
    refine ⟨by simp [B],fun t => unit_lower (north_unit _),fun t =>
      (norm_le_radius _).trans_eq (north_unit _),fun t => ⟨_,hB t,?_⟩⟩
    obtain ⟨ha,hs⟩ := h.components _ (north_unit (γ t))
      (by rw [last_north]; exact (inv_pos.mpr (section_pos _)).ne')
    rw [point_north,tangent,north_unit,one_pow,one_smul,hs,point_north] at ha
    have hh' := ((north_diff _).hasFDerivAt.comp_hasDerivAt t (hg t))
    rw [map_smul,north_push] at hh'
    exact hh'.congr_deriv ha.symm
  apply ho.unstable_of_hits h.smooth.locallyLipschitz h.hom hk (by norm_num)
    (fun t _ => hθ t) (fun t _ => by rw [← hδ]; exact hB t) _ ht h₀ hb
  · intro n
    simpa using (hr _).mp (hh n)
  intro t h₁ he
  have hm : Ray (Q (γ t)) := (hr t).mpr (by simpa using he)
  exact mul_pos (hp t h₁) (h.orientation _ hm)
end Damped

end Stability.Homogeneous
