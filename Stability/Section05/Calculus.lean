import Mathlib

noncomputable section
namespace Stability.Angle
theorem endpoints {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {f : ℝ → E} (hab : a ≤ b)
    (hd : ∀ s ∈ Set.Icc a b, HasDerivAt f 0 s) : f a = f b := by
  rcases hab.eq_or_lt with rfl | hlt
  · rfl
  refine (convex_Icc a b).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := f)
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt) ?_
    (Set.left_mem_Icc.mpr hlt.le) (Set.right_mem_Icc.mpr hlt.le)
  intro s hs
  rw [fderivWithin_eq_fderiv (uniqueDiffOn_Icc hlt s hs) (hd s hs).differentiableAt]
  simp [(hd s hs).hasFDerivAt.fderiv]

end Stability.Angle
