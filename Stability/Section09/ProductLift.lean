import Stability.Section09.ProductPath

/-! # Realizing both parameters on unit circles -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open Rates.Universal Tests.Data

def circle (a : ℝ) : Pair := ![Real.sqrt a, Real.sqrt (1-a)]

theorem circle_first {a : ℝ} (ha : 0 ≤ a) : (circle a 0)^2 = a := Real.sq_sqrt ha

theorem circle_size {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) : size (circle a) = 1 := by
  simp [size_sum,Fin.sum_univ_two,circle,Real.sq_sqrt ha,Real.sq_sqrt (sub_nonneg.mpr ha')]

namespace Setup
variable {N H : ℕ} (C : Setup N H)

theorem high {e j : ℕ} (hj : ¬U e j) :
    ∃ v, C.Path e v ∧ ∀ t, label (v t) = scale j ∧ 4 ≤ C.R (v t) := by
  let a := ((j:ℝ)+1)⁻¹
  let b := (1/2:ℝ)^(j+1)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨Y,V,h⟩ := C.D.high_orbit C.lower C.witness hj C.m
  let v := fun t => assemble (circle a) (circle b) (Y t) (V t)
  have h₁ (t : ℝ) : first (v t) = a := circle_first ha.le
  have h₂ (t : ℝ) : second (v t) = b := circle_first hb.le
  refine ⟨v,⟨?_,?_⟩,fun t => ⟨?_,h.high t⟩⟩
  · intro t i
    cases i
    · exact circle_size ha.le ha'
    · exact circle_size hb.le hb'
    · exact h.base t
    · exact h.acc t
  · intro t
    apply pieces_deriv.mpr
    intro i
    cases i
    · exact hasDerivAt_const t (circle a)
    · exact hasDerivAt_const t (circle b)
    · rw [Z,P,h₁,C.D.front_eq _ _ ha]
      exact h.left t
    · rw [Z,G,h₁,h₂]
      exact h.right t
  · rw [label,h₁,h₂,scale,div_eq_mul_inv,mul_comm]

end Setup
end Stability.Reward

