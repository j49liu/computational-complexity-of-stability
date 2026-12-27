import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-! # Avoiding the equilibrium on a finite arc

A solution starting at the equilibrium stays there by forward
uniqueness. If it reaches zero later, backward uniqueness forces
its initial value to have been zero. -/
namespace Stability.Uniform
open Set

theorem arc_zero_or_nonzero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {v : ℝ → E} {T : ℝ}
    (hf : LocallyLipschitz f) (hz : f 0 = 0) (hT : 0 ≤ T)
    (hv : ∀ t ∈ Icc 0 T, HasDerivAt v (f (v t)) t) :
    (∀ t ∈ Icc 0 T, v t = 0) ∨ (∀ t ∈ Icc 0 T, v t ≠ 0) := by
  let S := v '' Icc 0 T
  have hc : ContinuousOn v (Icc 0 T) := HasDerivAt.continuousOn hv
  have hs : IsCompact S := isCompact_Icc.image_of_continuousOn hc
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
    hf.locallyLipschitzOn
  have hd (s : ℝ) : HasDerivAt (fun _ => (0 : E)) (f 0) s := by
    rw [hz]
    exact hasDerivAt_const _ _
  by_cases h : v 0 = 0
  · have he : EqOn v (fun _ => 0) (Icc 0 T) :=
      ODE_solution_unique_of_mem_Icc_right (v := fun _ => f) (s := fun _ => S)
        (K := K) (fun _ _ => hK) hc
        (fun s h => (hv s (Ico_subset_Icc_self h)).hasDerivWithinAt)
        (fun s h => ⟨s, Ico_subset_Icc_self h, rfl⟩)
        continuousOn_const (fun s _ => (hd s).hasDerivWithinAt)
        (fun _ _ => ⟨0, left_mem_Icc.mpr hT, h⟩) h
    exact .inl fun _ ht => he ht
  · right
    intro t ht he
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hrev : EqOn v (fun _ => 0) (Icc 0 t) :=
      ODE_solution_unique_of_mem_Icc_left (v := fun _ => f) (s := fun _ => S)
        (K := K) (fun _ _ => hK) (hc.mono hsub)
        (fun s h => (hv s (hsub (Ioc_subset_Icc_self h))).hasDerivWithinAt)
        (fun s h => ⟨s, hsub (Ioc_subset_Icc_self h), rfl⟩)
        continuousOn_const (fun s _ => (hd s).hasDerivWithinAt)
        (fun _ _ => ⟨t, ht, he⟩) he
    exact h (hrev (left_mem_Icc.mpr ht.1))

end Stability.Uniform
