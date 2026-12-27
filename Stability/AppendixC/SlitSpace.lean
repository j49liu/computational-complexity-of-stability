import Stability.AppendixC.SlitPhysical

/-! The state space of the auxiliary and physical systems.
The topology uses the maximum norm, while s is the squared
Euclidean norm in the five real coordinates. -/
noncomputable section
namespace Stability.Slit
open Real Set Filter Topology
open scoped ComplexConjugate

namespace Space

abbrev E := ℂ × ℂ × ℝ

def const (x : E) : Path := ⟨fun _ => x.1,fun _ => x.2.1,fun _ => x.2.2⟩
def unpack (γ : ℝ → E) : Path := ⟨fun t => (γ t).1,fun t => (γ t).2.1,fun t => (γ t).2.2⟩
def pack (X : Path) (t : ℝ) : E := (X.z t,X.Y t,X.T t)
def energy (x : E) : ℝ := (const x).s 0

def aux (C : ℝ) (F : ℂ → ℂ) (x : E) : E :=
  let X := const x
  (X.v C 0 / 2 * x.1, X.μ C F 0 • x.2.1 + X.A 0 • X.M C F 0, X.μ C F 0 * x.2.2)

def field (C : ℝ) (F : ℂ → ℂ) (x : E) := (const x).multiplier 0 • aux C F x

theorem norm_bounds (x : E) : ‖x‖^2 ≤ energy x ∧ energy x ≤ 3*‖x‖^2 := by
  have h₁ : ‖x.1‖^2 ≤ ‖x‖^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le _) _
  have h₂ : ‖x.2.1‖^2 ≤ ‖x‖^2 := pow_le_pow_left₀ (norm_nonneg _)
    ((norm_fst_le _).trans (norm_snd_le x)) _
  have h₃ : ‖x.2.2‖^2 ≤ ‖x‖^2 := pow_le_pow_left₀ (norm_nonneg _)
    ((norm_snd_le _).trans (norm_snd_le x)) _
  change _ ≤ ‖x.1‖^2 + (‖x.2.1‖^2 + x.2.2^2) ∧ ‖x.1‖^2 + (‖x.2.1‖^2 + x.2.2^2) ≤ _
  rw [Real.norm_eq_abs,sq_abs] at h₃
  refine ⟨?_,by linarith⟩
  rw [Prod.norm_def,Prod.norm_def]
  simp only [Real.norm_eq_abs]
  cases le_total ‖x.2.1‖ |x.2.2| with
  | inl h =>
    rw [max_eq_right h]
    rcases le_total ‖x.1‖ |x.2.2| with hl|hl
    · rw [max_eq_right hl,sq_abs]; nlinarith [sq_nonneg ‖x.1‖,sq_nonneg ‖x.2.1‖]
    rw [max_eq_left hl]; nlinarith [sq_nonneg ‖x.2.1‖]
  | inr h =>
    rw [max_eq_left h]
    rcases le_total ‖x.1‖ ‖x.2.1‖ with hl|hl
    · rw [max_eq_right hl]; nlinarith [sq_nonneg ‖x.1‖]
    rw [max_eq_left hl]; nlinarith [sq_nonneg ‖x.2.1‖]

theorem pos {x : E} : 0 < energy x ↔ x ≠ 0 := by
  constructor
  · rintro he rfl; simp [energy,const,Path.s,Path.A,Path.L] at he
  exact fun hx => (sq_pos_of_pos (norm_pos_iff.mpr hx)).trans_le (norm_bounds _).1

theorem Dpos {x : E} (hx : x ≠ 0) : 0 < (const x).D 0 := by
  have hs : 0 < (const x).s 0 := pos.mpr hx
  rcases ((const x).L_nonneg 0).eq_or_lt with h|h
  · unfold Path.D
    simp only [← h,mul_zero,add_zero]
    simpa [Path.s,← h] using hs
  exact add_pos_of_nonneg_of_pos ((const x).A_nonneg _) (mul_pos hs h)

end Space
end Stability.Slit
