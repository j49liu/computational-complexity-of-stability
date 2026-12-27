import Stability.Section07.HomLayout

/-! Every visit to the disk along a true lift is a true midpoint
placement. This excludes the rim even on the parts of an arc
between the recorded inspection times. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport
open Period.Routing.Chart.Segment Period.Routing.Cross

open Radial Scalar Numeric Countdown.Midpoint
open Period.Routing (read read_smooth)
open Period.Routing.Chart (Success promote probe probe_q read_promote boost)
open Radial.Lift (Probe)
variable {K η : ℝ} {F : Constants K} {P : Lift.Chart} {d : Countdown.Devices}
  {b : ℕ} {f : Panel.Symbol d.m d.H ≃ Stack.Letter b} {seen : U → ℕ → Prop}

namespace Layout
variable (v : Layout P F seen d f η)

variable {u : Success} {o : CounterChart d f P.N P.G (Parameter.base ^ F.m) η}

theorem avoids (hit : ∀ z, o.hit z ↔ Ray (u.Q z))
    (hdisk : ∀ y ∈ u.disk, ∃ x ∈ square η, (o.net.site (graph d).start).embed x = y)
    {γ : ℝ → U} {c t : ℝ} {e : ℕ} (h : Selected o e γ c) (ht : t ∈ Icc 0 c) :
    u.Q (γ t) ≠ 0 := by
  intro hz
  obtain ⟨_,_,_,_,_,tr,_⟩ := h
  obtain ⟨hr,hy⟩ := (u.vanishes _).mp hz
  obtain ⟨x,hx,he⟩ := hdisk _ ⟨hr.le,hy⟩
  obtain ⟨_,_,w,_,hw,_⟩ := tr.prefix o.distinct (o.clear _) ht hx he.symm
  have hh := (hit _).mp (o.true_hit w)
  rw [← hw,hz] at hh
  exact (lt_irrefl 0) hh.1

theorem oriented (hz : u.z = P.success.z) (hs : (u.h:ℝ) < v.σ*η/3)
    (x : U) (hx : Ray (u.Q x)) : 0 < (logarithmic P.G u.Q x).im := by
  have h := v.contained hz hs (u.ray_mem hx)
  have hv := (P.success.global_up P.oriented _ h).2
  have he : 0 < (fderiv ℝ u.Q x (P.G x)).im := by
    have hi : Complex.imCLM ∘ u.Q = read u.W := funext fun y =>
      (u.im y).trans (u.read_w y).symm
    have hh : ContDiff ℝ 1 u.Q := by
      rw [Success.Q,← probe_q P.H _ _ 0]
      exact Probe.smooth _ _ _
    have hm := (Complex.imCLM.hasFDerivAt.comp x
      (hh.differentiable one_ne_zero x).hasFDerivAt).fderiv
    rw [hi,u.derivative] at hm
    rw [hm] at hv
    exact hv
  have hn : 0 < Complex.normSq (u.Q x) :=
    Complex.normSq_pos.mpr fun e => hx.1.ne (by rw [e]; rfl)
  rw [logarithmic,Complex.div_im,hx.2,mul_zero,zero_div,sub_zero]
  exact div_pos (mul_pos he hx.1) hn

end Layout

end Stability.Homogeneous
