import Stability.Section07.ChartForward
import Stability.Section07.GlobalPhase

/-! # Time, phase and boundedness on the selected chart trajectories -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric
open Set Filter Topology

open Stability.Period.Routing (read read_smooth)
open Stability.Period.Routing.Cross (Poly eval)
open Stability.Period.Routing.Chart (Success probe probe_q probe_field probe_vertical
  promote read_promote boost vertical)
open Sensor Transport
namespace Chart
variable {K : ℝ} {F : Constants K} {P : Chart} {r : ℚ} {e i n : ℕ} {x y : ℝ} {v : ℝ → U}

structure Visits (P : Chart) (F : Constants K) (e n : ℕ) (B : ℝ) (v : ℝ → U) : Prop where
  live : Sensor.Path P.G P.C v
  off : ¬ P.hit (v 0)
  left : TrueAt P.A (read P.D) v (scale F e) F.δ
  right : TrueAt P.B (read P.D) v (scale F (e + F.T e n)) F.δ
  next : ∀ s, ∃ t, s < t ∧ t ≤ s+B ∧ P.hit (v t)

theorem uniform (P : Chart) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ P.C, radius (embed x) ≤ M := by
  have hc : Continuous embed := by
    apply (sep 2).continuous.comp (f := fun x : U => Fin.snoc x (1:ℝ))
    apply continuous_pi
    intro i
    cases i using Fin.lastCases
    · simpa only [Fin.snoc_last] using (continuous_const (y := (1:ℝ)) (X := U))
    · simp only [Fin.snoc_castSucc]
      exact continuous_apply _
  obtain ⟨M,hM⟩ := P.compact.exists_bound_of_continuousOn (radius_cont.comp hc).continuousOn
  refine ⟨max M 1,by positivity,fun x hx => ?_⟩
  have h := hM x hx
  rw [Function.comp_apply,Real.norm_eq_abs,abs_of_pos (section_pos x)] at h
  exact h.trans (le_max_left ..)

variable {B : ℝ}

theorem Visits.angle (H : P.Visits F e n B v) (hr : 0 < (r:ℝ)) (hw : F.w = 2*Real.pi*(r:ℝ)) :
    ∃ θ, θ 0 ∈ Ioo 0 F.w ∧
      (∀ t, HasDerivAt θ ((P.site F r hr hw).turn e (v t)) t) ∧
      (∀ t, P.hit (v t) ↔ ∃ j : ℤ, θ t = (j:ℝ)*F.w) ∧
      ∀ (j : ℕ) (x y : ℝ), θ x ∈ Icc (j*F.w) ((j+1:ℝ)*F.w) →
        θ y ∈ Icc (j*F.w) ((j+1:ℝ)*F.w) → y - x ≤ B := by
  let a := (P.site F r hr hw).param e
  have hq : P.L.Q a = P.success.Q := probe_q _ _ _ _
  have hop : ∀ x, Probe.field P.L.G a x = P.G x := fun _ => probe_field .. 
  have hv : Continuous v := continuous_iff_continuousAt.mpr fun t => (H.live.move t).continuousAt
  have hc : Continuous (P.L.H a ∘ v) := (Probe.smooth _ _ _).continuous.comp hv
  have hy (t) : HasDerivAt (P.L.Q a ∘ v) (P.L.H a (v t) * P.L.Q a (v t)) t := by
    have hd := H.live.move t
    rw [← hop] at hd
    rw [← P.L.chain_rule]
    exact ((Probe.smooth _ _ _).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hd
  have hz : P.L.Q a (v 0) ≠ 0 := by
    rw [hq]
    exact P.avoids _ (P.contained (H.live.live _))
  have hoff : ¬ Ray (P.L.Q a (v 0)) := by rw [hq]; exact H.off
  obtain ⟨θ,h₀,hθ,hphase⟩ := phase (y := P.L.Q a ∘ v) hc hy hr hz hoff
  rw [← hw] at h₀
  simp only [Function.comp_apply,hq,← hw] at hphase
  have ha (t) : HasDerivAt θ ((P.site F r hr hw).turn e (v t)) t := by
    have hd := hθ t
    simp only [Function.comp_apply,Probe.H,Probe.im] at hd
    exact hd
  have hp (t) (ht : P.hit (v t)) : 0 < (P.site F r hr hw).turn e (v t) := by
    have hray : Ray (P.L.Q a (v t)) := by rw [hq]; exact ht
    exact mul_pos hr (P.L.up _ _ hray ((P.success.probe_oriented P.oriented a).2 _ hray))
  exact ⟨θ,h₀,ha,hphase,fun j _ _ hx hy => window ha F.turn hphase hp H.next j hx.1 hy.2⟩

end Chart
end Stability.Radial.Lift
