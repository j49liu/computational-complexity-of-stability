import Stability.AppendixD.Physical.Interface

/-! Integrating either angular rate gives a single lift over the entire
forward live interval. Vanishing of a squared distance between unit
vectors fixes the signs of both coordinates throughout the lift. -/
noncomputable section
namespace Stability.Isolation.Physical
open Plane LocalFlow Stability.Isolation.Geometry Real Set Filter Topology
open MeasureTheory intervalIntegral

variable {m : Model} {x : State} {t : ℝ}

def angle (m : Model) (x : State) (rate : State → ℝ) (u t : ℝ) :=
  u + ∫ v in (0:ℝ)..t, 2 * rate (run m.field x v)

@[simp] theorem angle_start (m : Model) (x : State) (rate : State → ℝ) (u : ℝ) :
    angle m x rate u 0 = u := by simp [angle]

theorem Data.angle_deriv (d : Data m) {rate : State → ℝ}
    (hr : ContinuousOn rate {z | z ≠ 0}) (u : ℝ)
    (hi : s m.c x < m.c) (ht : 0 ≤ t) (hl : Live m.field x t) :
    HasDerivAt (angle m x rate u) (2 * rate (run m.field x t)) t := by
  let S := {v | Live m.field x v ∧ run m.field x v ≠ 0}
  let w := fun v => 2 * rate (run m.field x v)
  have hc : ∀ v ∈ S, ContinuousAt w v := by
    rintro v ⟨hv,hn⟩
    exact continuousAt_const.mul ((hr.continuousAt (isOpen_ne.mem_nhds hn)).comp
      (solves_lip d.lip hv).continuousAt)
  have hm : t ∈ S := ⟨hl,d.ne_zero hi ht hl⟩
  have hseg : ContinuousOn w (uIcc 0 t) := by
    rw [uIcc_of_le ht]
    intro v hv
    have hv' := live_earlier hl hv.1 hv.2
    exact (hc v ⟨hv',d.ne_zero hi hv.1 hv'⟩).continuousWithinAt
  exact (integral_hasDerivAt_right hseg.intervalIntegrable
    (ContinuousAt.stronglyMeasurableAtFilter (d.domain x) hc t hm) (hc t hm)).const_add u

private theorem radius_deriv {r : ℝ → ℝ} {A : ℝ} (h : HasDerivAt r (2*A*r t) t)
    (hr : 0 < r t) : HasDerivAt (fun u => √(r u)) (A * √(r t)) t := by
  apply (h.sqrt hr.ne').congr_deriv
  field_simp
  rw [sq_sqrt hr.le]

private theorem unit_pair {z : ℝ → Fin 2 → ℝ} {r : ℝ → ℝ} {A B : ℝ}
    (hz : HasDerivAt z (rotor A B (z t)) t)
    (hr : HasDerivAt r (A*r t) t) (hp : 0 < r t) :
    HasDerivAt (fun v => z v 0 / r v) (-B*(z t 1/r t)) t ∧
    HasDerivAt (fun v => z v 1 / r v) (B*(z t 0/r t)) t := by
  constructor
  · apply ((hasDerivAt_pi.mp hz 0).div hr hp.ne').congr_deriv
    simp [rotor]
    field_simp
    ring
  apply ((hasDerivAt_pi.mp hz 1).div hr hp.ne').congr_deriv
  simp [rotor]
  field_simp
  ring

theorem reconstruct {z : ℝ → Fin 2 → ℝ} {r θ A B : ℝ → ℝ} (ht : 0 ≤ t)
    (h₀ : circle (√(r 0)) (θ 0/2) = z 0)
    (hz : ∀ v ∈ Icc 0 t, HasDerivAt z (rotor (A v) (B v) (z v)) v)
    (hr : ∀ v ∈ Icc 0 t, HasDerivAt r (2*A v*r v) v)
    (hp : ∀ v ∈ Icc 0 t, 0 < r v)
    (hθ : ∀ v ∈ Icc 0 t, HasDerivAt θ (2*B v) v) :
    circle (√(r t)) (θ t/2) = z t := by
  let D := fun v => (z v 0/√(r v) - cos (θ v/2))^2 +
    (z v 1/√(r v) - sin (θ v/2))^2
  have hd (v : ℝ) (hv : v ∈ uIcc 0 t) : HasDerivAt D 0 v := by
    rw [uIcc_of_le ht] at hv
    obtain ⟨ha,hb⟩ := unit_pair (hz v hv) (radius_deriv (hr v hv) (hp v hv))
      (sqrt_pos_of_pos (hp v hv))
    have hu : HasDerivAt (fun x => θ x/2) (B v) v := by
      simpa using (hθ v hv).div_const 2
    apply (((ha.sub hu.cos).pow 2).add ((hb.sub hu.sin).pow 2)).congr_deriv
    simp only [Pi.sub_apply]
    ring
  have hd₀ : D 0 = 0 := by
    have h := (sqrt_pos_of_pos (hp 0 (left_mem_Icc.mpr ht))).ne'
    simp [D,← h₀,circle,mul_div_cancel_left₀ _ h]
  have he := integral_eq_sub_of_hasDerivAt (f' := fun _ => (0:ℝ)) hd intervalIntegrable_const
  have hdt : D t = 0 := by simpa [hd₀] using he.symm
  obtain ⟨h₁,h₂⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hdt
  have hr' := (sqrt_pos_of_pos (hp t (right_mem_Icc.mpr ht))).ne'
  ext i
  fin_cases i
  · have h := ((div_eq_iff hr').mp (sub_eq_zero.mp (sq_eq_zero_iff.mp h₁))).symm
    rw [mul_comm] at h
    exact h
  · have h := ((div_eq_iff hr').mp (sub_eq_zero.mp (sq_eq_zero_iff.mp h₂))).symm
    rw [mul_comm] at h
    exact h

end Stability.Isolation.Physical
