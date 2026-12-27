import Stability.Section05.PeriodDifferentials

/-! # Tangent vectors on both sheets of the curve

Express dr and dY in terms of the first forcing coefficient, H and β.
The determinant is A = Y² + r J, which never vanishes. In particular
the identities hold at both r = 0 and Y = 0. -/
noncomputable section
namespace Stability.Period.Pull
open Filter Topology Extension

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def k (c : ℝ) (r : E → ℝ) (z : E) := r z ^ 4 / c
def j (c : ℝ) (u V r : E → ℝ) (z : E) :=
  2 * (r z ^ 3 / c) * (V z + 2 * k c r z * u z ^ 4)
def B (c : ℝ) (u r : E → ℝ) (z : E) := k c r z * u z ^ 3
def P (c : ℝ) (u V r y : E → ℝ) (v z : E) :=
  first (r z) (k c r z) (y z) (u z) (V z) (D v r z) (D v y z) (D v u z) (D v V z)
def Q (c : ℝ) (u V r y : E → ℝ) (v z : E) :=
  second (r z) (k c r z) (y z) (u z) (V z) (D v r z) (D v y z) (D v u z) (D v V z)

structure Sheet (c : ℝ) (u V r y : E → ℝ) (z : E) : Prop extends Base u V z where
  r₂ : ContDiffAt ℝ 2 r z
  y₂ : ContDiffAt ℝ 2 y z
  onCurve : ∃ W : Set E, z ∈ W ∧ UniqueDiffWithinAt ℝ W z ∧ ∀ x ∈ W,
    curve (u x) (V x) (y x) (k c r x)

namespace Sheet
variable {c : ℝ} {u V r y : E → ℝ} {z : E} (p : Sheet c u V r y z)
include p

theorem valid : curve (u z) (V z) (y z) (k c r z) := by
  obtain ⟨_,hz,_,hc⟩ := p.onCurve
  exact hc _ hz

theorem safe : A (k c r z) (V z) ≠ 0 := A_ne p.valid p.pos

theorem identity : A (k c r z) (V z) = (y z)^2 + r z * j c u V r z := by
  rw [show y z ^ 2 = _ from p.valid]
  unfold A j k
  ring

theorem smooth (v : E) :
    ContDiffAt ℝ 1 (P c u V r y v) z ∧ ContDiffAt ℝ 1 (Q c u V r y v) z := by
  have hu := p.u₂.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
  have hv := p.V₂.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
  have hr := p.r₂.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
  have hy := p.y₂.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
  have hd := D_smooth v p.r₂
  have he := D_smooth v p.y₂
  have hk : ContDiffAt ℝ 1 (k c r) z := by unfold k; fun_prop
  have hg : ContDiffAt ℝ 1 (fun x => A (k c r x) (V x)) z := by unfold A; fun_prop
  obtain ⟨hh,hb⟩ := p.toBase.smooth v
  have hp : ContDiffAt ℝ 1 (P c u V r y v) z := by
    change ContDiffAt ℝ 1 (fun x =>
      (r x * D v y x - 4 * y x * D v r x - r x * y x * h u V v x) /
        A (k c r x) (V x)) z
    fun_prop (disch := exact p.safe)
  refine ⟨hp,?_⟩
  change ContDiffAt ℝ 1 (fun x => k c r x * u x ^ 3 * P c u V r y v x +
    r x * u x ^ 2 * y x * b u V v x) z
  fun_prop

theorem dk (v : E) : D v (k c r) z = 4 * (r z ^ 3 / c) * D v r z := by
  have hr := p.r₂.differentiableAt (by norm_num)
  unfold k
  rw [D_div_const v (f := fun x => r x ^ 4) (hr.pow 4),D_pow v hr]
  norm_num
  ring

theorem curve_deriv (v : E) :
    y z * D v y z = -4*j c u V r z*D v r z - r z*j c u V r z*h u V v z +
      4 * B c u r z * A (k c r z) (V z) * b u V v z := by
  have hu := p.u₂.differentiableAt (by norm_num)
  have hv := p.V₂.differentiableAt (by norm_num)
  have hr := p.r₂.differentiableAt (by norm_num)
  have hy := p.y₂.differentiableAt (by norm_num)
  have hk : DifferentiableAt ℝ (k c r) z := by unfold k; fun_prop
  obtain ⟨W,hz,hd,hw⟩ := p.onCurve
  have he : D v (fun x => y x^2) z =
      D v (fun x => 1-4*k c r x*V x-4*(k c r x)^2*u x^4) z := by
    have h' : DifferentiableAt ℝ (fun x => 1-4*k c r x*V x-4*(k c r x)^2*u x^4) z :=
      by fun_prop
    have h'' : DifferentiableAt ℝ (fun x => y x^2) z := by fun_prop
    unfold D
    rw [hd.eq h''.hasFDerivAt.hasFDerivWithinAt
      (h'.hasFDerivAt.hasFDerivWithinAt.congr' (fun x hx => hw x hx) hz)]
  simp (disch := fun_prop) only [D_pow,D_mul,D_sub,D_const,Nat.cast_ofNat,Nat.reduceSub,
    pow_one,p.dk v,(p.toBase.velocity v).1,(p.toBase.velocity v).2] at he
  unfold j B A k
  unfold k at he
  linear_combination he / 2

theorem tangent (v : E) :
    D v r z = -y z * P c u V r y v z/4 +
      r z * (-h u V v z/4 + B c u r z*b u V v z) ∧
    D v y z = j c u V r z * P c u V r y v z +
      4*y z * B c u r z * b u V v z := by
  have he : A (k c r z) (V z) * P c u V r y v z =
      r z * D v y z - 4 * y z * D v r z - r z * y z * h u V v z := by
    unfold P first h
    exact mul_div_cancel₀ _ p.safe
  have hf := p.curve_deriv v
  rw [p.identity] at he hf
  constructor <;> apply mul_left_cancel₀ p.safe <;> rw [p.identity]
  · linear_combination y z / 4 * he + r z / 4 * hf
  linear_combination -j c u V r z * he + y z * hf

end Sheet
end Stability.Period.Pull
