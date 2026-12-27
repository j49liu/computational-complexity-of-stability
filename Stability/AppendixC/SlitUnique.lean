import Stability.AppendixC.SlitSpace

/-! # Uniqueness of auxiliary and physical paths

Both vector fields are locally Lipschitz off the origin. For a pair
of solution paths the union of the two images over a finite interval
is a compact subset of that domain. A single Lipschitz constant on
this compact set suffices to compare the paths.
-/

namespace Stability.Slit.Space
open Set

private theorem unique_paths {G : E → E} (h : LocallyLipschitzOn {x | x ≠ 0} G)
    {X Y : Path} (hx : ∀ t, 0 ≤ t → 0 < X.s t)
    (hy : ∀ t, 0 ≤ t → 0 < Y.s t)
    (hX : ∀ t, 0 ≤ t → HasDerivAt (pack X) (G (pack X t)) t)
    (hY : ∀ t, 0 ≤ t → HasDerivAt (pack Y) (G (pack Y t)) t)
    (hz : X.z 0 = Y.z 0) (h₁ : X.Y 0 = Y.Y 0) (h₂ : X.T 0 = Y.T 0)
    (t : ℝ) (ht : 0 ≤ t) :
    X.z t = Y.z t ∧ X.Y t = Y.Y t ∧ X.T t = Y.T t := by
  have hc : ContinuousOn (pack X) (Icc 0 t) :=
    fun s hs => (hX s hs.1).continuousAt.continuousWithinAt
  have hd : ContinuousOn (pack Y) (Icc 0 t) :=
    fun s hs => (hY s hs.1).continuousAt.continuousWithinAt
  let S := pack X '' Icc 0 t ∪ pack Y '' Icc 0 t
  have hs : IsCompact S := (isCompact_Icc.image_of_continuousOn hc).union
    (isCompact_Icc.image_of_continuousOn hd)
  have hu : S ⊆ {x | x ≠ 0} := by
    rintro _ (⟨s,hs,rfl⟩ | ⟨s,hs,rfl⟩)
    · exact pos.mp (hx s hs.1)
    exact pos.mp (hy s hs.1)
  obtain ⟨K,hK⟩ := (h.mono hu).exists_lipschitzOnWith_of_compact hs
  have he : EqOn (pack X) (pack Y) (Icc 0 t) :=
    ODE_solution_unique_of_mem_Icc_right (v := fun _ => G) (s := fun _ => S)
      (fun _ _ => hK) hc (fun s hs => (hX s hs.1).hasDerivWithinAt)
      (fun s hs => .inl ⟨s,Ico_subset_Icc_self hs,rfl⟩)
      hd (fun s hs => (hY s hs.1).hasDerivWithinAt)
      (fun s hs => .inr ⟨s,Ico_subset_Icc_self hs,rfl⟩)
      (Prod.ext hz (Prod.ext h₁ h₂))
  simpa only [pack,Prod.mk.injEq] using he (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩)

theorem unique_of_lip {C : ℝ} {F : ℂ → ℂ}
    (h : LocallyLipschitzOn {x | x ≠ 0} (field C F)) :
    ∀ {X Y : Path}, Physical C F X → Physical C F Y →
      X.z 0 = Y.z 0 → X.Y 0 = Y.Y 0 → X.T 0 = Y.T 0 →
      ∀ t, 0 ≤ t → X.z t = Y.z t ∧ X.Y t = Y.Y t ∧ X.T t = Y.T t := by
  intro X Y hX hY
  exact unique_paths h hX.pos hY.pos
    (fun t ht => (hX.z t ht).prodMk ((hX.Y t ht).prodMk (hX.T t ht)))
    (fun t ht => (hY.z t ht).prodMk ((hY.Y t ht).prodMk (hY.T t ht)))

theorem unique_aux_of_lip {C : ℝ} {F : ℂ → ℂ}
    (h : LocallyLipschitzOn {x | x ≠ 0} (aux C F)) :
    ∀ {X Y : Path}, Orbit C F X → Orbit C F Y →
      X.z 0 = Y.z 0 → X.Y 0 = Y.Y 0 → X.T 0 = Y.T 0 →
      ∀ t, 0 ≤ t → X.z t = Y.z t ∧ X.Y t = Y.Y t ∧ X.T t = Y.T t := by
  intro X Y hX hY
  exact unique_paths h hX.pos hY.pos
    (fun t ht => (hX.z t ht).prodMk ((hX.Y t ht).prodMk (hX.T t ht)))
    (fun t ht => (hY.z t ht).prodMk ((hY.Y t ht).prodMk (hY.T t ht)))

end Stability.Slit.Space
