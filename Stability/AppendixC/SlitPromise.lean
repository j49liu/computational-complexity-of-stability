import Stability.AppendixC.SlitPadding

/-! The promises common to Theorem C.1 and Corollary C.5.
The Euclidean bound is imposed on every forward integral curve. -/
noncomputable section
namespace Stability.Slit
open Plane Pad Power Euler

variable {K : ℝ} {n k : ℕ} {F G : Power.Space n → Power.Space n}

structure Admissible (K : ℝ) (F : Power.Space n → Power.Space n) : Prop where
  unique : ∀ x, F x = 0 ↔ x = 0
  forward : ∀ x, ∃ γ, ODE.Solves F x γ
  growth : EuclideanBound K F

def Common (K : ℝ) (k : ℕ) (G F : Power.Space n → Power.Space n) :=
  Admissible K F ∧ ∀ i ≤ k, iteratedFDeriv ℝ i F 0 = iteratedFDeriv ℝ i G 0

theorem Admissible.promised (h : Admissible K F) : Period.Promised F := by
  refine ⟨?_,h.forward,fun x => (h.unique x).mp⟩
  have hn (x : Power.Space n) : ‖x‖ ≤ radius x := by
    rw [← (sep n).symm.norm_map x]
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    apply Real.le_sqrt_of_sq_le
    rw [Real.norm_eq_abs,sq_abs]
    exact Finset.single_le_sum (f := fun j => (sep n).symm x j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hc : Continuous (fun x : Power.Space n => K * radius x) :=
    continuous_const.mul (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (sep n).symm.continuous).pow _).sqrt
  intro ε hε
  obtain ⟨δ,hδ,hb⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) ε hε
  refine ⟨δ,hδ,fun x hx => ⟨h.forward x,fun γ hγ t ht => ?_⟩⟩
  have hh := hb (show dist x 0 < δ by simpa using hx)
  have h₀ : radius (0 : Power.Space n) = 0 := by simp [radius]
  simp only [h₀,mul_zero,Real.dist_eq,sub_zero] at hh
  exact (hn _).trans_lt ((h.growth _ _ hγ _ ht).trans_lt (lt_of_le_of_lt (le_abs_self _) hh))

end Stability.Slit
