import Stability.Section03.LSPhysical

/-! The chart covers the complement of the planes. Uniform estimates
for the degree adjustment and the cubic damping hold on either lift. -/
noncomputable section
namespace Stability.Pulses.Word
open Filter Topology Real Stability.Pulses.Lie Coordinate

theorem doubled_angle {a b : ℝ} (h : 0 < a^2+b^2) :
    ∃ θ : ℝ, cos θ = (a^2-b^2)/(a^2+b^2) ∧ sin θ = 2*a*b/(a^2+b^2) := by
  let z : ℂ := ⟨a,b⟩
  have hz : ‖z^2‖ = a^2+b^2 := by
    rw [norm_pow,Complex.sq_norm,Complex.normSq_apply]
    simp [z,sq]
  have hn : z^2 ≠ 0 := norm_pos_iff.mp (by rwa [hz])
  refine ⟨(z^2).arg,?_⟩
  rw [Complex.cos_arg hn,Complex.sin_arg,hz]
  simp [z,sq]
  ring

theorem covers (p : Point) (e : ℕ) (he : p input = e) (hz : 0 < zSq p) (hw : 0 < wSq p) :
    ∃ r : Chart, r.pt = p ∧ r.e = e := by
  obtain ⟨θ,h₁,h₂⟩ := doubled_angle hz
  obtain ⟨φ,h₃,h₄⟩ := doubled_angle hw
  exact ⟨⟨e,⟨(zSq p)⁻¹,inv_pos.mpr hz⟩,(wSq p,φ),θ,p,he,(inv_inv _).symm,rfl,hw,
    h₁,h₂,h₃,h₄⟩,rfl,rfl⟩

theorem boost_lower (ℓ : ℕ) : ∀ᶠ T : ℝ in atTop,
    ∀ r : Chart, (r.t:ℝ) = T → 1/2 ≤ chi ℓ r.pt := by
  have hc : ContinuousAt (fun x : ℝ => (1+x)^ℓ) 0 := by fun_prop
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousAt_iff.mp hc (1/2) (by norm_num)
  filter_upwards [eventually_gt_atTop ((δ^2)⁻¹)] with T ht
  rintro r rfl
  have hr : |r.pt z₁| < δ := by
    have h := (inv_lt_comm₀ (by positivity : 0 < δ^2) r.t.property).mp ht
    rw [← r.time,zSq] at h
    nlinarith [sq_abs (r.pt z₁),sq_nonneg (r.pt z₂)]
  have h := hc (x := r.pt z₁) (by simpa using hr)
  simp only [Real.dist_eq,add_zero,one_pow,abs_lt] at h
  unfold chi
  linarith

def disturbance (P ℓ : ℕ) (r : Chart) :=
  -(((r.t:ℝ)^P)⁻¹ * (1+r.x.1)^3) / chi ℓ r.pt

theorem perturbation_bound (N ℓ : ℕ) {r : Chart}
    (ht : 16 ≤ (r.t:ℝ)) (hx : r.x.1 ≤ (r.t:ℝ)) (hχ : 1/2 ≤ chi ℓ r.pt) :
    |disturbance (N+4) ℓ r| ≤ ((r.t:ℝ)^N)⁻¹ := by
  have hp := r.t.property
  have hc : 0 < chi ℓ r.pt := by linarith
  have hr := r.pos
  have h₃ := pow_le_pow_left₀ (by linarith : 0 ≤ 1+r.x.1)
    (by linarith : 1+r.x.1 ≤ 2*(r.t:ℝ)) 3
  have h₄ : (1+r.x.1)^3 ≤ chi ℓ r.pt * (r.t:ℝ)^4 := by
    apply h₃.trans
    calc
      _ = 8*(r.t:ℝ)^3 := by ring
      _ ≤ (chi ℓ r.pt * (r.t:ℝ))*(r.t:ℝ)^3 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = _ := by ring
  rw [disturbance,abs_div,abs_neg,abs_of_pos hc,abs_of_pos (by positivity :
    0 < ((r.t:ℝ)^(N+4))⁻¹ * (1+r.x.1)^3),div_le_iff₀ hc,pow_add]
  field_simp
  linarith

end Stability.Pulses.Word
