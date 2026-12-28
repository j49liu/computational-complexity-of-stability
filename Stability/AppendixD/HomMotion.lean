import Stability.AppendixD.TrackLaunch

/-! # Homogeneous radial motion between consecutive turns

A finite bound on the loss keeps the radius positive up to the next
section. Only its sign enters the uniform upper estimate.
-/
noncomputable section
namespace Stability.Isolation.Physical
open Plane LocalFlow Real Set Filter Topology Passage ClockTime Stability.Isolation.Geometry
open Offsets (Plan M)

variable {B : ℕ → ℝ → ℝ} {p : Plan (fun e σ => factor (B e) σ) (fun _ _ => -1)}
  {m : Model} {x : State} {e : ℕ} {z : p.Choice} {σ a b t K : ℝ}
  {r : Track z e σ m x}

structure HomMotion (r : Track z e σ m x) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  floor : σ ≤ factor (B e) σ
  angle : ∀ t, 0 ≤ t → Live m.field x t →
    2*m.C (run m.field x t)/(2*m.B (run m.field x t)) - r.pulse t =
      r.wave.phase.value (r.l.θ t) (r.phase t)
  loss : ∀ t, 0 ≤ t → Live m.field x t →
    r.wave.radial.value (r.l.θ t) (r.phase t) -
      2*m.A (run m.field x t)/(2*m.B (run m.field x t)) ∈ Icc 0 K

namespace HomMotion
variable (d : HomMotion r K)
include d

theorem radial (ht : 0 ≤ t) (hl : Live m.field x t) :
    let y := run m.field x t
    let q := 2*m.B y
    let v := 2*m.A y
    let W := r.wave.radial.value (r.l.θ t) (r.phase t)
    v ≤ W*q ∧ W*q-v ≤ K*q := by
  obtain ⟨h,h'⟩ := d.loss t ht hl
  have hp := r.speed ht hl
  have h₁ := (div_le_iff₀ hp).mp (sub_nonneg.mp h)
  have h₂ := mul_le_mul_of_nonneg_right h' hp.le
  rw [sub_mul,div_mul_cancel₀ _ hp.ne'] at h₂
  exact ⟨h₁,h₂⟩

theorem exactPhase (ha : 0 ≤ a) (hab : a ≤ b) (hl : Live m.field x b)
    (hθ : r.l.θ b ≤ r.l.θ a + 2*π) {ρ : ℝ} (hr : 0 ≤ ρ) :
    Phase r.l.θ r.phase a b ρ r.wave.phase := by
  apply r.corrected ha hab hl hθ hr
  intro t ht
  rw [d.angle t (ha.trans ht.1) (live_earlier hl (ha.trans ht.1) ht.2),sub_self,abs_zero]
  exact hr

theorem partialTurn (ha : 0 ≤ a) (hab : a ≤ b) (hl : Live m.field x b)
    (hθ : r.l.θ b ≤ r.l.θ a + 2*π) :
    heightAt m x b - heightAt m x a ≤ 1 ∧
    |heightAt m x b - heightAt m x a| ≤ 8*(densityBound (M p.L) σ z.A+K) := by
  have hi := r.interval ha hab hl hθ
  have hb := r.wave.radial.nonneg
  have hv (t) (ht : t ∈ Ioo a b) := live_earlier hl (ha.trans ht.1.le) ht.2.le
  have hd (t) (ht : t ∈ Ioo a b) :
      let y := run m.field x t
      2*m.A y ≤ densityBound (M p.L) σ z.A * (2*m.B y) ∧
      |2*m.A y| ≤ (densityBound (M p.L) σ z.A+K)*(2*m.B y) := by
    have hn := ha.trans ht.1.le
    obtain ⟨hu,hd⟩ := d.radial hn (hv t ht)
    obtain ⟨h₀,h₁⟩ := abs_le.mp (r.wave.radial.size (r.l.θ t) (r.phase t))
    have hp := (r.speed hn (hv t ht)).le
    have hu' := hu.trans (mul_le_mul_of_nonneg_right h₁ hp)
    refine ⟨hu',abs_le.mpr ⟨?_,?_⟩⟩
    · linarith [mul_le_mul_of_nonneg_right h₀ hp]
    exact hu'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right d.nonneg) hp)
  constructor
  · refine (hi.upper (A := densityBound (M p.L) σ z.A) (r.log_cont ha hl)
      (fun t ht => ⟨_,_,r.l.clock t (ha.trans ht.1.le) (hv t ht),
       r.log_deriv (ha.trans ht.1.le) (hv t ht),(hd t ht).1⟩)).trans ?_
    have h := (z.small e σ r.pos r.small.le).linear_bound
    have hh : r.l.θ b - r.l.θ a ≤ 8 := by linarith [Real.pi_lt_four]
    exact (mul_le_mul_of_nonneg_left hh hb).trans (by linarith)
  exact hi.drift ⟨r.log_cont ha hl, fun t ht =>
    ⟨_,_,r.l.clock t (ha.trans ht.1.le) (hv t ht),
      r.log_deriv (ha.trans ht.1.le) (hv t ht),(hd t ht).2⟩⟩ (add_nonneg hb d.nonneg)

theorem advance (ha : 0 ≤ a) (hl : Live m.field x a) :
    ∃ b, a < b ∧ Live m.field x b ∧ r.l.θ b = r.l.θ a + 2*π := by
  let δ := 8*(densityBound (M p.L) σ z.A+K)
  apply r.l.advance r.data r.positive r.inside ha hl (exp_pos (heightAt m x a - δ))
    (R := exp (heightAt m x a + δ))
  intro t ht ht' hθ
  have hd : |heightAt m x t - heightAt m x a| ≤ δ := (d.partialTurn ha ht ht' hθ).2
  change radius m x t ∈ _
  rw [← exp_log (r.active (ha.trans ht) ht')]
  change exp (heightAt m x t) ∈ _
  exact ⟨exp_le_exp.mpr (by linarith [(abs_le.mp hd).1]),
    exp_le_exp.mpr (by linarith [(abs_le.mp hd).2])⟩

end HomMotion
end Stability.Isolation.Physical
