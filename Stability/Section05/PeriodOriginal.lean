import Stability.Section05.PeriodInspection

/-! # Identification with the original equation off the cuts

Differentiating the curve constraint and Z = (1+Y)/(2k) gives
the original pair of forcing terms for every tangent direction.
The parameter domain can be a closed interval or rectangle. -/
noncomputable section
namespace Stability.Period.Pull
open Extension Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Z (c : ℝ) (r y : E → ℝ) (x : E) := (1 + y x)/(2*k c r x)

theorem original {u V r y : E → ℝ} {W : Set E} {x : E} {c : ℝ}
    (hu : DifferentiableAt ℝ u x) (hV : DifferentiableAt ℝ V x)
    (hr : DifferentiableAt ℝ r x) (hy : DifferentiableAt ℝ y x)
    (hp : 0 < V x ^ 2 + u x ^ 4) (hc : 0 < c) (hn : r x ≠ 0)
    (hw : UniqueDiffWithinAt ℝ W x) (hx : x ∈ W)
    (he : ∀ t ∈ W, curve (u t) (V t) (y t) (k c r t)) (v : E) :
    let z := Z c r y
    P c u V r y v x = r x * (D v (fun t => z t - V t) x / (z x - V x) - h u V v x) ∧
    Q c u V r y v x = r x * u x ^ 2 *
      ((u x * D v z x - 2*z x * D v u x)/(z x ^ 2 + u x ^ 4) + b u V v x) := by
  have hk : DifferentiableAt ℝ (k c r) x := by unfold k; fun_prop
  have hk' : 0 < k c r x := by unfold k; positivity
  have hdk : D v (k c r) x = 4 * (r x ^ 3 / c) * D v r x := by
    unfold k
    rw [D_div_const v (f := fun x => r x ^ 4) (hr.pow 4),D_pow v hr]
    norm_num
    ring
  have ht : Tangent (r x) (k c r x) (y x) (u x) (V x)
      (D v r x) (D v y x) (D v u x) (D v V x) := by
    have hh : D v (fun t => y t^2) x =
        D v (fun t => 1-4*k c r t*V t-4*(k c r t)^2*u t^4) x := by
      have h' : DifferentiableAt ℝ (fun t => 1-4*k c r t*V t-4*(k c r t)^2*u t^4) x :=
        by fun_prop
      have h'' : DifferentiableAt ℝ (fun t => y t^2) x := by fun_prop
      unfold D
      rw [hw.eq h''.hasFDerivAt.hasFDerivWithinAt
        (h'.hasFDerivAt.hasFDerivWithinAt.congr' (fun t ht => he t ht) hx)]
    simp (disch := fun_prop) only [D_pow,D_mul,D_sub,D_const,Nat.cast_ofNat,Nat.reduceSub,
      pow_one,hdk] at hh
    unfold Tangent
    unfold k at hh ⊢
    linear_combination r x / 2 * hh
  have h₀ : 2*k c r x ≠ 0 := by positivity
  have hz : DifferentiableAt ℝ (Z c r y) x := by unfold Z; fun_prop (disch := exact h₀)
  have hd : 2*k c r x*r x*D v (Z c r y) x =
      r x*D v y x - 4*(1+y x)*D v r x := by
    unfold Z
    rw [D_div v (g := fun x => 2*k c r x) (by fun_prop) (by fun_prop) h₀]
    simp (disch := fun_prop) only [D_add,D_mul,D_const,hdk]
    unfold k
    field_simp
    ring
  dsimp only
  rw [D_sub v hz hV]
  exact ⟨first_original (he _ hx) hp hk' rfl ht hd,
    second_original (he _ hx) hp hk' rfl ht hd⟩

end Stability.Period.Pull
