import Stability.Section03.CodedArcs
import Plane.OscMaximal

/-! # Physical invariants of the four-coordinate polynomial compiler

The two squared radii are defined even on the exceptional planes.
The first is a first integral. The second is the observable used
in the section tests.
-/

noncomputable section
namespace Stability.Pulses.Word.Coded
open Plane Pad Power Filter Topology Real Set Stability.Pulses.Lie Coordinate Rows

variable {m : ℕ} {P : MvPolynomial (Vars m) ℤ} {a : Rows.Axis m → ℕ} {D J d : ℕ}

def Z (x : Space 2) := x.1 0 ^ 2 + x.1 1 ^ 2
def X (x : Space 2) := x.2 0 ^ 2 + x.2 1 ^ 2

theorem continuous_Z : Continuous Z := by unfold Z; fun_prop
theorem continuous_X : Continuous X := by unfold X; fun_prop
@[simp] theorem X_zero : X 0 = 0 := by simp [X]
@[simp] theorem Z_zero : Z 0 = 0 := by simp [Z]

theorem Z_nonneg (x : Space 2) : 0 ≤ Z x := by unfold Z; positivity
theorem X_nonneg (x : Space 2) : 0 ≤ X x := by unfold X; positivity

@[simp] theorem zSq_atPoint (b : ℝ) (x : Space 2) : zSq (Coding.atPoint b x) = Z x := rfl
@[simp] theorem wSq_atPoint (b : ℝ) (x : Space 2) : wSq (Coding.atPoint b x) = X x := rfl

private theorem norm_pair_sq (x : Fin 2 → ℝ) :
    ‖x‖^2 ≤ x 0 ^ 2 + x 1 ^ 2 := by
  have hb : ‖x‖ ≤ max |x 0| |x 1| := by
    apply (pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))).mpr
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  apply (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans
  rcases le_total |x 0| |x 1| with h|h
  · rw [max_eq_right h,sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left h,sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)

theorem norm_sq (x : Space 2) : ‖x‖^2 ≤ Z x + X x := by
  rw [Prod.norm_def]
  rcases le_total ‖x.1‖ ‖x.2‖ with h|h
  · rw [max_eq_right h]
    exact (norm_pair_sq x.2).trans (le_add_of_nonneg_left (Z_nonneg _))
  · rw [max_eq_left h]
    exact (norm_pair_sq x.1).trans (le_add_of_nonneg_right (X_nonneg _))

private theorem coord_sq {x : Fin 2 → ℝ} {r : ℝ} (h : ‖x‖ ≤ r) (i : Fin 2) : x i ^ 2 ≤ r^2 := by
  rw [← sq_abs, ← Real.norm_eq_abs]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm x i).trans h) _

theorem Z_le (x : Space 2) : Z x ≤ 2 * ‖x‖^2 := by
  unfold Z
  rw [two_mul]
  exact add_le_add (coord_sq (norm_fst_le _) 0) (coord_sq (norm_fst_le _) 1)

theorem X_le (x : Space 2) : X x ≤ 2 * ‖x‖^2 := by
  unfold X
  rw [two_mul]
  exact add_le_add (coord_sq (norm_snd_le _) 0) (coord_sq (norm_snd_le _) 1)

theorem chart (e : ℕ) {x : Space 2} (hz : 0 < Z x) (hw : 0 < X x) :
    ∃ r : Chart, r.pt = Coding.atPoint e x := by
  obtain ⟨r,hr,_⟩ := covers (Coding.atPoint e x) e rfl hz hw
  exact ⟨r,hr⟩

variable (A : Coded P a D J d) {e : ℕ} {γ : ℝ → Space 2} {s : ℝ}

theorem field_zero {x : Space 2} (h : Z x = 0 ∨ X x = 0) :
    Poly.field 2 (A.code e) x = 0 := by
  apply Coding.coords_injective
  rw [A.field,A.planes (A.exponent e) (Coding.atPoint e x) h]
  rfl

theorem tangent (e : ℕ) (x : Space 2) :
    x.1 0 * (Poly.field 2 (A.code e) x).1 0 +
      x.1 1 * (Poly.field 2 (A.code e) x).1 1 = 0 := by
  by_cases h : Z x = 0 ∨ X x = 0
  · simp [A.field_zero h]
  push Not at h
  obtain ⟨r,hr⟩ := chart e ((Z_nonneg x).lt_of_ne h.1.symm) ((X_nonneg x).lt_of_ne h.2.symm)
  obtain ⟨w,H,N,himpl⟩ := A.implements
  have he := A.field e x
  rw [← hr,(himpl (A.exponent e) r).2] at he
  have h₁ := congrArg (fun v : State × State => v.1.1) he
  have h₂ := congrArg (fun v : State × State => v.1.2) he
  simp only [Coding.coords,velocity,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,hr,Coding.atPoint] at h₁ h₂
  rw [h₁,h₂]
  ring

private theorem first_deriv {v : Space 2} (h : HasDerivAt γ v s) (i : Fin 2) :
    HasDerivAt (fun u => (γ u).1 i) (v.1 i) s :=
  hasDerivAt_pi.mp
    ((ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)).hasFDerivAt.comp_hasDerivAt s h) i

private theorem second_deriv {v : Space 2} (h : HasDerivAt γ v s) (i : Fin 2) :
    HasDerivAt (fun u => (γ u).2 i) (v.2 i) s :=
  hasDerivAt_pi.mp
    ((ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)).hasFDerivAt.comp_hasDerivAt s h) i

theorem raw_deriv (h : HasDerivAt γ (Poly.field 2 (A.code e) (γ s)) s) :
    HasDerivAt (fun u => raw (Coding.atPoint e (γ u)))
      ((A.F (A.exponent e)).read (Coding.atPoint e (γ s))) s := by
  rw [← A.field]
  exact ((first_deriv h 0).prodMk (first_deriv h 1)).prodMk
    ((second_deriv h 0).prodMk (second_deriv h 1))

theorem Z_deriv (h : HasDerivAt γ (Poly.field 2 (A.code e) (γ s)) s) :
    HasDerivAt (fun u => Z (γ u)) 0 s := by
  convert! ((first_deriv h 0).pow 2).add ((first_deriv h 1).pow 2) using 1
  norm_num
  linarith [A.tangent e (γ s)]

end Stability.Pulses.Word.Coded

