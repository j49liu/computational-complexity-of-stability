import Stability.AppendixD.Geometry.Basic

/-! # Equal radial rates preserve the ratio of the two squared radii -/
noncomputable section
namespace Stability.Isolation.Geometry
open Plane LocalFlow Set Real

variable {γ : ℝ → State} {t u : ℝ} {A B C : ℝ}

private theorem dz {v : State} (h : HasDerivAt γ v t) (i : Fin 2) :
    HasDerivAt (fun u => (γ u).1 i) (v.1 i) t :=
  hasDerivAt_pi.mp
    ((ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)).hasFDerivAt.comp_hasDerivAt t h) i

private theorem dw {v : State} (h : HasDerivAt γ v t) (i : Fin 2) :
    HasDerivAt (fun u => (γ u).2 i) (v.2 i) t :=
  hasDerivAt_pi.mp
    ((ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)).hasFDerivAt.comp_hasDerivAt t h) i

theorem Z_deriv (h : HasDerivAt γ (rotate A B C (γ t)) t) :
    HasDerivAt (fun u => Z (γ u)) (2*A*Z (γ t)) t := by
  convert! ((dz h 0).pow 2).add ((dz h 1).pow 2) using 1
  simp [rotate,rotor,Z]
  ring

theorem W_deriv (h : HasDerivAt γ (rotate A B C (γ t)) t) :
    HasDerivAt (fun u => W (γ u)) (2*A*W (γ t)) t := by
  convert! ((dw h 0).pow 2).add ((dw h 1).pow 2) using 1
  simp [rotate,rotor,W]
  ring

theorem X_deriv (h : HasDerivAt γ (rotate A B C (γ t)) t) :
    HasDerivAt (fun u => X (γ u)) (2*A*X (γ t)) t := by
  rw [X,mul_add]
  exact (Z_deriv h).add (W_deriv h)

theorem log_X_deriv (h : HasDerivAt γ (rotate A B C (γ t)) t) (hx : γ t ≠ 0) :
    HasDerivAt (fun u => log (X (γ u))) (2*A) t := by
  simpa [mul_div_cancel_right₀ _ (X_pos hx).ne'] using (X_deriv h).log (X_pos hx).ne'

theorem a_deriv (h : HasDerivAt γ (rotate A B C (γ t)) t) (hx : γ t ≠ 0) :
    HasDerivAt (fun u => a (γ u)) 0 t := by
  convert! (Z_deriv h).div (X_deriv h) (X_pos hx).ne' using 1
  rw [show 2*A*Z (γ t)*X (γ t)-Z (γ t)*(2*A*X (γ t)) = 0 by ring,zero_div]

variable {F : State → State} {x : State}

theorem arc_ne_zero (hf : LocallyLipschitz F) (hz : F 0 = 0)
    (h : Arc F x t γ) (hx : x ≠ 0) (ht : 0 ≤ t) (hu : u ∈ uIcc 0 t) : γ u ≠ 0 := by
  intro he
  have hu' : 0 ≤ u := (uIcc_of_le ht ▸ hu : u ∈ Icc 0 t).1
  have hc : Arc (-F) (γ u) u (fun _ => γ u) :=
    ⟨rfl,fun v _ => by simpa [he,hz] using hasDerivAt_const v (γ u)⟩
  have h' := ((h.restrict hu).reverse hu').unique hc hf.neg right_mem_uIcc
  exact hx (by simpa [h.start,he] using h')

/-- Any common radial rate works, including rates that depend on all four
coordinates. The angular velocities can vanish or change sign. -/
theorem conserve (hf : LocallyLipschitz F) (hz : F 0 = 0)
    (hr : ∀ z, ∃ A B C, F z = rotate A B C z)
    (h : Arc F x t γ) (ht : 0 ≤ t) : a (γ t) = a x := by
  by_cases hx : x = 0
  · subst x
    have hc : Arc F 0 t (fun _ => 0) :=
      ⟨rfl,fun v _ => by simpa [hz] using hasDerivAt_const v (0 : State)⟩
    exact congrArg a (h.unique hc hf right_mem_uIcc)
  have hd (u : ℝ) (hu : u ∈ uIcc 0 t) : HasDerivAt (fun v => a (γ v)) 0 u := by
    obtain ⟨A,B,C,he⟩ := hr (γ u)
    exact a_deriv ((h.solve u hu).congr_deriv he) (arc_ne_zero hf hz h hx ht hu)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => (0:ℝ)) hd
    intervalIntegrable_const
  simpa [h.start,sub_eq_zero] using he.symm

theorem conserve_s (c : ℝ) (hf : LocallyLipschitz F) (hz : F 0 = 0)
    (hr : ∀ z, ∃ A B C, F z = rotate A B C z)
    (h : Arc F x t γ) (ht : 0 ≤ t) : s c (γ t) = s c x := by
  rw [s,conserve hf hz hr h ht,s]

theorem stay_off_axes (hf : LocallyLipschitz F) (hz : F 0 = 0)
    (hr : ∀ z, ∃ A B C, F z = rotate A B C z)
    (h : Arc F x t γ) (ht : 0 ≤ t) (hZ : 0 < Z x) (hW : 0 < W x) :
    0 < Z (γ t) ∧ 0 < W (γ t) := by
  have hs := (conserve_s 1 hf hz hr h ht).trans_lt (s_lt one_pos hZ hW)
  exact ⟨(Z_nonneg _).lt_of_ne fun he => hs.ne (s_axis _ (.inl he.symm)),
    (W_nonneg _).lt_of_ne fun he => hs.ne (s_axis _ (.inr he.symm))⟩

end Stability.Isolation.Geometry
