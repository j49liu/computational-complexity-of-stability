import Stability.Section05.PeriodTangent

/-! # Curvature of the rational extension

The first identity follows by differentiating A P, where A is
nowhere zero. The second follows from Q = k u³ P + r u² Y β. -/
noncomputable section
namespace Stability.Period.Pull.Sheet
open Extension Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {c : ℝ} {u V r y : E → ℝ} {z : E} (p : Sheet c u V r y z) (v w : E)
include p

theorem dA :
    D v (fun x => A (k c r x) (V x)) z =
      2*V z*(r z^3/c)*y z*P c u V r y v z +
      4*A (k c r z) (V z)*B c u r z*b u V v z := by
  have hv := p.V₂.differentiableAt (by norm_num)
  have hr := p.r₂.differentiableAt (by norm_num)
  have hk : DifferentiableAt ℝ (k c r) z := by unfold k; fun_prop
  unfold A
  simp (disch := fun_prop) only [D_sub,D_mul,D_const,p.dk v,
    (p.tangent v).1,(p.toBase.velocity v).2]
  unfold B k
  ring

theorem dAP :
    D v (fun x => A (k c r x) (V x)) z * P c u V r y w z +
      A (k c r z) (V z)*D v (P c u V r y w) z =
    D v r z * D w y z + r z * D v (D w y) z -
      (4 * D v y z * D w r z + 4 * y z * D v (D w r) z) -
      ((D v r z*y z+r z*D v y z)*h u V w z+r z*y z*D v (h u V w) z) := by
  have hv := p.V₂.differentiableAt (by norm_num)
  have hr := p.r₂.differentiableAt (by norm_num)
  have hy := p.y₂.differentiableAt (by norm_num)
  have hk : DifferentiableAt ℝ (k c r) z := by unfold k; fun_prop
  have ha : DifferentiableAt ℝ (fun x => A (k c r x) (V x)) z := by unfold A; fun_prop
  have hp := (p.smooth w).1.differentiableAt one_ne_zero
  have hh := (p.toBase.smooth w).1.differentiableAt one_ne_zero
  have hd := (D_smooth w p.r₂).differentiableAt one_ne_zero
  have he := (D_smooth w p.y₂).differentiableAt one_ne_zero
  have hg : (fun x => A (k c r x) (V x) * P c u V r y w x) =ᶠ[𝓝 z]
      (fun x => r x * D w y x - 4 * y x * D w r x - r x * y x * h u V w x) := by
    filter_upwards [ha.continuousAt.eventually_ne p.safe] with x hx
    exact mul_div_cancel₀ _ hx
  rw [← D_mul v ha hp,D_congr v hg]
  simp (disch := fun_prop) only [D_sub,D_mul,D_const]
  ring

set_option maxHeartbeats 800000 in
theorem curl_P :
    D v (P c u V r y w) z - D w (P c u V r y v) z =
      (-h u V v z/4 + B c u r z*b u V v z)*P c u V r y w z -
      (-h u V w z/4 + B c u r z*b u V w z)*P c u V r y v z := by
  have he := p.dAP v w
  have hf := p.dAP w v
  rw [p.dA v,D_symm v w p.y₂,D_symm v w p.r₂,
    sub_eq_zero.mp (p.toBase.curl_base v w).1] at he
  rw [p.dA w] at hf
  have ha := p.tangent v
  have hb := p.tangent w
  apply mul_left_cancel₀ p.safe
  rw [ha.1,ha.2,hb.1,hb.2,p.identity] at he hf
  rw [p.identity]
  linear_combination he - hf

theorem dQ :
    D v (Q c u V r y w) z =
      (4 * (r z ^ 3 / c) * D v r z * u z ^ 3 + k c r z * (3 * u z ^ 2 * D v u z)) *
        P c u V r y w z + B c u r z * D v (P c u V r y w) z +
      (((D v r z * u z ^ 2 + r z * (2 * u z * D v u z)) * y z +
        r z * u z ^ 2 * D v y z) * b u V w z + r z * u z ^ 2 * y z * D v (b u V w) z) := by
  have hu := p.u₂.differentiableAt (by norm_num)
  have hr := p.r₂.differentiableAt (by norm_num)
  have hy := p.y₂.differentiableAt (by norm_num)
  have hk : DifferentiableAt ℝ (k c r) z := by unfold k; fun_prop
  have hp := (p.smooth w).1.differentiableAt one_ne_zero
  have hb := (p.toBase.smooth w).2.differentiableAt one_ne_zero
  rw [show Q c u V r y w = fun x => k c r x * u x ^ 3 * P c u V r y w x +
    r x * u x ^ 2 * y x * b u V w x from rfl]
  unfold B
  simp (disch := fun_prop) only [D_add,D_pow,D_mul,Nat.cast_ofNat,Nat.reduceSub,
    pow_one,p.dk v]

theorem first :
    D v (P c u V r y w) z - D w (P c u V r y v) z =
      (a u V v z * P c u V r y w z + b u V v z * Q c u V r y w z) -
      (a u V w z * P c u V r y v z + b u V w z * Q c u V r y v z) := by
  rw [p.curl_P v w]
  have hq (d : E) : Q c u V r y d z =
      B c u r z * P c u V r y d z + r z * u z ^ 2 * y z * b u V d z := rfl
  rw [hq,hq]
  unfold a
  ring

set_option maxHeartbeats 900000 in
theorem second :
    D v (Q c u V r y w) z - D w (Q c u V r y v) z =
      (m u V v z * P c u V r y w z - a u V v z * Q c u V r y w z) -
      (m u V w z * P c u V r y v z - a u V w z * Q c u V r y v z) := by
  have hq (d : E) : Q c u V r y d z =
      B c u r z * P c u V r y d z + r z * u z ^ 2 * y z * b u V d z := rfl
  rw [p.dQ v w,p.dQ w v,(p.tangent v).1,(p.tangent w).1,
    (p.tangent v).2,(p.tangent w).2,(p.toBase.velocity v).1,(p.toBase.velocity w).1,
    hq,hq,sub_eq_iff_eq_add.mp (p.curl_P v w),sub_eq_iff_eq_add.mp (p.toBase.curl_base v w).2]
  unfold a m B
  have he := p.identity
  unfold A at he
  unfold j k at he ⊢
  linear_combination -(u z ^ 2) / 4 *
    (b u V v z * P c u V r y w z - b u V w z * P c u V r y v z) * he

end Stability.Period.Pull.Sheet
