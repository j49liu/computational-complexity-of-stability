import Stability.Section08.TensorDamping

/-! # Angular comparison for the damped cubic system -/
noncomputable section
namespace Stability.Uniform.Tensor
open Set Filter Topology Real
open scoped BigOperators ContDiff
variable {ι J : Type} [Fintype ι] [Fintype J] {n k : ℕ}

namespace Dynamics.Damped
variable {G : Dynamics n k} {e : ℕ} {d : ℝ} (H : G.Damped e d)

include H in
theorem tube (he : Plane.Index.FiniteSection e) :
    Nonempty (Tube {y | sq y = 1} (sheet n k) (angularField sq (G.field e d))
      (G.D e) penalty (Balance.reward sq (G.field e d) (loss d))) := by
  obtain ⟨M,hM,hv⟩ := G.finite e he
  obtain ⟨C,hC,hN⟩ := normal_bound n k
  have hb := H.bounds.one
  have hb' : 0 < H.b := by linarith
  have hd := H.pos
  refine ⟨⟨H.η,2*H.b,H.b,max (distanceConst n k) (d*C),2*H.b,2*M,
    H.depth,hb'.le,by linarith,le_max_of_le_left distanceConst_pos.le,by positivity,
    by positivity,penalty_diff,G.reward_cont _ _,?_,H.decrease,?_,?_,?_,?_⟩⟩
  · intro y hy hw
    rw [G.reward e d hy,loss]
    exact max_le le_rfl (by nlinarith [H.outside y hy hw,G.nonneg e y])
  · intro y hy hw
    obtain ⟨p,hp,hn⟩ := near hy (hw.trans H.small)
    exact ⟨p,hp,hn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sqrt_nonneg _))⟩
  · intro y hy hw p hp
    rw [G.angular e d hy,sub_right_comm]
    apply norm_sub_le_of_le (H.bounds.lip _ _ hy (on_sheet hp).1)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hd]
    have h := mul_le_mul_of_nonneg_left (hN y hy (hw.trans H.small)) hd.le
    rw [← mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sqrt_nonneg _))
  · intro y hy _ p hp
    rw [G.reward e d hy,(G.restricted e d hp).2.2]
    apply max_le
    · exact add_nonneg (mul_nonneg (by norm_num) (G.nonneg e p)) (by positivity)
    have h := (le_abs_self _).trans (H.bounds.rate.2.2 y p
      (unit_norm hy) (unit_norm (on_sheet hp).1))
    linarith [loss_pos hd.le y]
  intro p hp a b hab
  obtain ⟨v,hp',h,hI⟩ := hv p hp a b hab
  refine ⟨v,hp',fun t _ => h t,?_⟩
  simp_rw [fun s => (G.restricted e d (h s).1).2.2]
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left hI (by norm_num)

include H in
theorem controlled (he : Plane.Index.FiniteSection e) (hf : LocallyLipschitz (G.field e d)) :
    Balance.Controlled (G.field e d) (loss d) := by
  obtain ⟨T⟩ := H.tube he
  have hQ : ContDiff ℝ 1 (G.energy e d).Q := sq_cont.of_le (by simp)
  have ha := Balance.Energy.from_tube hQ sq_scale hf (G.field_scale e d) (loss_scale d) T
  have hz : G.field e d 0 = 0 := by
    simpa using G.field_scale e d 0 0
  exact ha.controlled hf hz (continuous_const.mul penalty_cont.continuous) (loss_pos H.pos.le)

theorem necessary (hf : LocallyLipschitz (G.field e d)) (hs : Plane.ODE.LS (G.field e d)) :
    Plane.Index.FiniteSection e := by
  by_contra he
  have hQ : ContDiff ℝ 1 (G.energy e d).Q := sq_cont.of_le (by simp)
  exact Balance.Energy.unstable hQ hf (G.field_scale e d) (G.unbounded d he) hs

end Dynamics.Damped

end Stability.Uniform.Tensor
