import Stability.Section03.LSInvariant

/-!
# The two rotating planes in Appendix D

The two coordinates of each plane have the sup norm in the polynomial
code. The observable X is the square of the Euclidean norm.
-/

noncomputable section
namespace Stability.Isolation.Geometry
open Plane Pad Power Pulses.Word Set

abbrev State := Space 2

def Z (x : State) := x.1 0 ^ 2 + x.1 1 ^ 2
def W (x : State) := x.2 0 ^ 2 + x.2 1 ^ 2
def X (x : State) := Z x + W x
def a (x : State) := Z x / X x
def s (c : ℝ) (x : State) := c * (2*a x-1)^2

theorem Z_nonneg (x : State) : 0 ≤ Z x := Coded.Z_nonneg x
theorem W_nonneg (x : State) : 0 ≤ W x := Coded.X_nonneg x
theorem X_nonneg (x : State) : 0 ≤ X x := add_nonneg (Z_nonneg x) (W_nonneg x)

@[simp] theorem Z_zero : Z 0 = 0 := by simp [Z]
@[simp] theorem W_zero : W 0 = 0 := by simp [W]
@[simp] theorem X_zero : X 0 = 0 := by simp [X]

theorem continuous_Z : Continuous Z := Coded.continuous_Z
theorem continuous_W : Continuous W := Coded.continuous_X
theorem continuous_X : Continuous X := continuous_Z.add continuous_W

theorem norm_sq (x : State) : ‖x‖^2 ≤ X x := Coded.norm_sq x
theorem X_le (x : State) : X x ≤ 4 * ‖x‖^2 := by
  change Coded.Z x + Coded.X x ≤ _
  linarith [Coded.Z_le x,Coded.X_le x]

variable {x : State} {c : ℝ}

theorem X_pos (hx : x ≠ 0) : 0 < X x :=
  (sq_pos_of_pos (norm_pos_iff.mpr hx)).trans_le (norm_sq x)

@[simp] theorem X_eq_zero : X x = 0 ↔ x = 0 :=
  ⟨fun h => by_contra fun hx => (X_pos hx).ne' h,fun h => by rw [h,X_zero]⟩

theorem Z_smul (r : ℝ) (x : State) : Z (r • x) = r^2 * Z x := by
  simp only [Z,Prod.smul_fst,Pi.smul_apply,smul_eq_mul]
  ring

theorem W_smul (r : ℝ) (x : State) : W (r • x) = r^2 * W x := by
  simp only [W,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
  ring

theorem X_smul (r : ℝ) (x : State) : X (r • x) = r^2 * X x := by
  rw [X,Z_smul,W_smul,← mul_add,X]

theorem s_smul {r : ℝ} (hr : r ≠ 0) (c : ℝ) (x : State) : s c (r • x) = s c x := by
  rw [s,a,Z_smul,X_smul,mul_div_mul_left _ _ (pow_ne_zero _ hr)]
  rfl

/-- On the union of the two coordinate planes the parameter takes its
maximum, including at zero by the division convention. -/
theorem s_axis (c : ℝ) (h : Z x = 0 ∨ W x = 0) : s c x = c := by
  by_cases hz : Z x = 0
  · simp [s,a,hz]
  simp [s,a,X,h.resolve_left hz,div_self hz]
  ring

theorem s_ratio (c : ℝ) (hx : x ≠ 0) :
    s c x = c * ((Z x-W x) / X x)^2 := by
  have hp := X_pos hx
  rw [s,a,show 2*(Z x/X x)-1 = (Z x-W x)/X x by
    field_simp
    unfold X
    ring]

theorem s_pos (hc : 0 < c) (h : Z x ≠ W x) : 0 < s c x := by
  have hx : x ≠ 0 := by rintro rfl; simp at h
  rw [s_ratio c hx]
  exact mul_pos hc (sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr h) (X_pos hx).ne'))

theorem s_eq_zero (hc : 0 < c) (hx : x ≠ 0) : s c x = 0 ↔ Z x = W x := by
  refine ⟨fun h => by_contra fun hn => (s_pos hc hn).ne' h,fun h => ?_⟩
  rw [s_ratio c hx,h]
  simp

theorem s_lt (hc : 0 < c) (hz : 0 < Z x) (hw : 0 < W x) : s c x < c := by
  have hx : x ≠ 0 := by rintro rfl; simp at hz
  rw [s_ratio c hx]
  apply mul_lt_of_lt_one_right hc
  rw [div_pow,div_lt_one (sq_pos_of_pos (X_pos hx))]
  unfold X
  nlinarith [mul_pos hz hw]

def rotor (A B : ℝ) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![A*z 0-B*z 1,A*z 1+B*z 0]

/-- A is the common logarithmic rate of the two moduli. B and C are
the two angular velocities, in physical time. -/
def rotate (A B C : ℝ) (x : State) : State :=
  (rotor A B x.1,rotor A C x.2)

@[simp] theorem rotor_zero (A B : ℝ) : rotor A B 0 = 0 := by
  funext i
  fin_cases i <;> simp [rotor]

@[simp] theorem rotate_zero (A B C : ℝ) : rotate A B C 0 = 0 := by
  simp [rotate]

theorem rotor_norm (A B : ℝ) (z : Fin 2 → ℝ) :
    rotor A B z 0 ^ 2 + rotor A B z 1 ^ 2 = (A^2+B^2)*(z 0 ^ 2 + z 1 ^ 2) := by
  simp [rotor]
  ring

theorem X_rotate (A B C : ℝ) (x : State) :
    X (rotate A B C x) = A^2 * X x + B^2 * Z x + C^2 * W x := by
  simp only [X,Z,W,rotate,rotor_norm]
  ring

theorem rotate_ne_zero {A B C : ℝ} (hx : x ≠ 0)
    (h : A ≠ 0 ∨ (B ≠ 0 ∧ 0 < Z x) ∨ (C ≠ 0 ∧ 0 < W x)) :
    rotate A B C x ≠ 0 := by
  have hz := Z_nonneg x
  have hw := W_nonneg x
  have hp := X_pos hx
  apply mt X_eq_zero.mpr
  rw [X_rotate]
  rcases h with h|⟨h,_⟩|⟨h,_⟩ <;> exact ne_of_gt (by positivity)

end Stability.Isolation.Geometry
