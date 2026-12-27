import Stability.Section05.PeriodBranch

/-! # Directional derivatives of the common coefficients

We pull the equation back along an arbitrary twice continuously
differentiable parametrization. No choice of a chart on a curve,
or of signs for the two ordinates, is necessary. -/
noncomputable section
namespace Stability.Period.Pull
open Filter Topology Extension

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def D (v : E) (f : E → ℝ) (z : E) := fderiv ℝ f z v

variable {f g : E → ℝ} {z : E} (v w : E)

theorem D_const (a : ℝ) : D v (fun _ => a) z = 0 := by simp [D]

theorem D_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    D v (fun z => f z + g z) z = D v f z + D v g z := by
  unfold D
  change fderiv ℝ (f + g) z v = _
  rw [(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  rfl

theorem D_sub (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    D v (fun z => f z - g z) z = D v f z - D v g z := by
  unfold D
  change fderiv ℝ (f - g) z v = _
  rw [(hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv]
  rfl

theorem D_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    D v (fun z => f z * g z) z = D v f z * g z + f z * D v g z := by
  unfold D
  change fderiv ℝ (f * g) z v = _
  rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp [mul_comm,add_comm]

theorem D_pow (hf : DifferentiableAt ℝ f z) (n : ℕ) :
    D v (fun z => f z ^ n) z = n * f z ^ (n - 1) * D v f z := by
  unfold D
  rw [(hf.hasFDerivAt.pow n).fderiv]
  simp

theorem D_div_const (hf : DifferentiableAt ℝ f z) (a : ℝ) :
    D v (fun z => f z / a) z = D v f z / a := by
  simp_rw [div_eq_mul_inv]
  rw [D_mul v hf (differentiableAt_const _),D_const]
  ring

theorem D_congr (h : f =ᶠ[𝓝 z] g) : D v f z = D v g z := by
  unfold D
  rw [h.fderiv_eq]

theorem D_div (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (h₀ : g z ≠ 0) :
    D v (fun x => f x / g x) z = (D v f z * g z - f z * D v g z) / (g z)^2 := by
  have he : (fun x => (f x / g x) * g x) =ᶠ[𝓝 z] f := by
    filter_upwards [hg.continuousAt.eventually_ne h₀] with x hx
    exact div_mul_cancel₀ _ hx
  have hd := D_congr v he
  have hh : DifferentiableAt ℝ (fun x => f x / g x) z := by fun_prop (disch := exact h₀)
  rw [D_mul v hh hg] at hd
  field_simp
  field_simp at hd
  linear_combination hd

theorem D_smooth (hf : ContDiffAt ℝ 2 f z) : ContDiffAt ℝ 1 (D v f) z :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

theorem D_symm (hf : ContDiffAt ℝ 2 f z) : D v (D w f) z = D w (D v f) z := by
  have h := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd (a b : E) : D a (D b f) z = fderiv ℝ (fderiv ℝ f) z a b := by
    change fderiv ℝ (fun x => fderiv ℝ f x b) z a = _
    rw [(h.hasFDerivAt.clm_apply (hasFDerivAt_const b z)).fderiv]
    simp
  rw [hd,hd,hf.isSymmSndFDerivAt (by simp) v w]

def h (u V : E → ℝ) (v z : E) := H (u z) (V z) (D v u z) (D v V z)
def b (u V : E → ℝ) (v z : E) := beta (u z) (V z) (D v u z) (D v V z)
def m (u V : E → ℝ) (v z : E) := u z ^ 2 * b u V v z / 4
def a (u V : E → ℝ) (v z : E) := -1 * h u V v z / 4

structure Base (u V : E → ℝ) (z : E) : Prop where
  u₂ : ContDiffAt ℝ 2 u z
  V₂ : ContDiffAt ℝ 2 V z
  pos : 0 < V z ^ 2 + u z ^ 4

namespace Base
variable {u V : E → ℝ} (p : Base u V z)
include p

theorem velocity :
    D v u z = u z * h u V v z / 2 + V z * b u V v z ∧
    D v V z = V z * h u V v z - 2 * u z ^ 3 * b u V v z :=
  Branch.velocities p.pos rfl rfl

theorem smooth : ContDiffAt ℝ 1 (h u V v) z ∧ ContDiffAt ℝ 1 (b u V v) z := by
  have hu := p.u₂.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
  have hv := p.V₂.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
  have hd := D_smooth v p.u₂
  have he := D_smooth v p.V₂
  constructor
  · unfold h H; fun_prop (disch := exact p.pos.ne')
  unfold b beta; fun_prop (disch := exact p.pos.ne')

set_option maxHeartbeats 600000 in
theorem curl_base :
    D v (h u V w) z - D w (h u V v) z = 0 ∧
    D v (b u V w) z - D w (b u V v) z =
      -(h u V v z * b u V w z - h u V w z * b u V v z)/2 := by
  have hu := p.u₂.differentiableAt (by norm_num)
  have hv := p.V₂.differentiableAt (by norm_num)
  have hu' (d) := (D_smooth d p.u₂).differentiableAt one_ne_zero
  have hv' (d) := (D_smooth d p.V₂).differentiableAt one_ne_zero
  have hn := p.pos.ne'
  unfold h b H beta
  constructor <;>
    simp (disch := first | assumption | apply hu' | apply hv' | fun_prop)
      only [D_div_const,D_div,D_add,D_sub,D_mul,D_const,D_pow,Nat.cast_ofNat,Nat.reduceSub,
        pow_one,D_symm v w p.u₂,D_symm v w p.V₂] <;>
    field_simp <;> ring

theorem linear :
    D v (a u V w) z - D w (a u V v) z = b u V v z * m u V w z - b u V w z * m u V v z ∧
    D v (b u V w) z - D w (b u V v) z = 2*(a u V v z * b u V w z - a u V w z * b u V v z) ∧
    D v (m u V w) z - D w (m u V v) z = 2*(m u V v z * a u V w z - m u V w z * a u V v z) := by
  obtain ⟨h₁,h₂⟩ := p.curl_base v w
  have hu := p.u₂.differentiableAt (by norm_num)
  have hh (d) := (p.smooth d).1.differentiableAt one_ne_zero
  have hb (d) := (p.smooth d).2.differentiableAt one_ne_zero
  unfold a m
  refine ⟨?_,?_,?_⟩
  · simp (disch := first | apply hh | fun_prop) only [D_div_const,D_mul,D_const]
    linear_combination -h₁ / 4
  · linear_combination h₂
  simp (disch := first | apply hb | fun_prop)
    only [D_div_const,D_mul,D_pow,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  rw [(p.velocity v).1,(p.velocity w).1]
  linear_combination u z ^ 2 / 4 * h₂

end Base
end Stability.Period.Pull
