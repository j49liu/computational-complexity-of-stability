import Stability.Section07.Grade
import Stability.Section07.Separator

/-! Compactified scale tests. The limiting value at infinite scale
is zero in all three sensor coordinates. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric

open Filter Topology
namespace Sensor
variable (D Y : Polynomial)

abbrev Index := Fin 3 ⊕ Fin 3
abbrev Test := Separation.Poly Index

def Z (s d y : ℝ) : U := ![s*d / (s^2+d^2), d^2 / (s^2+d^2), y^2 / (s^2+y^2)]

def pair (u z : U) : Index → ℝ := Sum.elim u z

def sensor (a : ℝ) (u : U) (s : ℝ) :=
  Z s (readAt a u D) (readAt a u Y)

def factor (a : ℝ) (u : U) (s : ℝ) :=
  (s^2+(readAt a u D)^2)*(s^2+(readAt a u Y)^2)

theorem factor_pos (a : ℝ) (u : U) {s : ℝ} (hs : 0 < s) : 0 < factor D Y a u s := by
  unfold factor
  positivity

theorem base :
    Grade 2 (fun a u s => s^2 + (readAt a u D)^2) (fun _ _ => 1) := by
  have h := Grade.variable_s
  have k := Grade.scalar D
  exact ((h.mul h).add ((k.mul k).raise (by decide))).congr
    (by intros; ring) (by intros; ring)

theorem common : Grade 4 (factor D Y) (fun _ _ => 1) :=
  ((base D).mul (base Y)).congr (by intros; rfl) (by intros; ring)

theorem power (j : ℕ) :
    Grade (4*j) (fun a u s => factor D Y a u s ^ j) (fun _ _ => 1) := by
  induction j with
  | zero => simpa using Grade.scalar 1
  | succ j ih =>
    rw [Nat.mul_succ]
    exact (ih.mul (common D Y)).congr (by intros; ring) (by intros; ring)

theorem single (i : Fin 3) :
    Grade 4 (fun a u s => factor D Y a u s * sensor D Y a u s i) (fun _ _ => 0) := by
  have h (R : Polynomial) := (Grade.scalar R).mul (Grade.scalar R)
  fin_cases i
  · apply ((((Grade.variable_s.mul (Grade.scalar D)).raise (m := 2) (by decide)).mul
      (base Y))).congr
    · intro a ha u s hs
      simp [sensor,Z,factor]
      field_simp
    · intros; ring
  · apply (((h D).raise (m := 2) (by decide)).mul (base Y)).congr
    · intro a ha u s hs
      simp [sensor,Z,factor]
      field_simp
    · intros; ring
  apply (((h Y).raise (m := 2) (by decide)).mul (base D)).congr
  · intro a ha u s hs
    simp [sensor,Z,factor]
    field_simp
  · intros; ring

theorem axis (i : Index) :
    Grade 4 (fun a u s => factor D Y a u s * pair u (sensor D Y a u s) i)
      (fun _ u => pair u 0 i) := by
  cases i with
  | inr j => exact single D Y j
  | inl j =>
    apply ((common D Y).mul (Grade.scalar (MvPolynomial.X (some j)))).congr
    all_goals intros; simp [pair,readAt]

end Sensor
end Stability.Radial.Lift
