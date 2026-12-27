import Plane.Orbit

/-! # Stability depends only on the germ of the field

This generalizes the first-exit argument of Plane.AlgebraicSeriesLocal
to real normed spaces. Only one representative needs uniqueness away
from the neighborhood of agreement. -/
noncomputable section
namespace Stability.LocalTaylor
open Plane
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
open Set Plane.ODE

variable {X Y : E → E} {x : E} {r : ℝ} {γ : ℝ → E}

private theorem replace (he : ∀ z, ‖z‖ < r → X z = Y z)
    (hγ : Solves X x γ) (hb : ∀ t, 0 ≤ t → ‖γ t‖ < r) : Solves Y x γ := by
  refine ⟨hγ.1,fun t ht => ?_⟩
  change HasDerivWithinAt γ (Y (γ t)) (Ici 0) t
  rw [← he _ (hb t ht)]
  exact hγ.2 t ht

private theorem agree (hX : LocallyLipschitz X) (he : ∀ z, ‖z‖ < r → X z = Y z)
    (hγ : Solves X x γ) (hb : ∀ t, 0 ≤ t → ‖γ t‖ < r) (η : ℝ → E) :
    Solves X x η ↔ Solves Y x η := by
  constructor
  · intro hη
    exact replace he hη (fun t ht => (congrArg norm (hη.unique hγ hX ht)).trans_lt (hb t ht))
  intro hη
  apply replace (fun z hz => (he z hz).symm) hη
  intro t ht
  by_contra! hbad
  have hc : ContinuousOn η (Icc 0 t) := hη.2.continuousOn.mono Icc_subset_Ici_self
  let B := Icc (0:ℝ) t ∩ (fun s => ‖η s‖) ⁻¹' Ici r
  have hB : IsCompact B := isCompact_Icc.of_isClosed_subset
    (hc.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨s,hs,hs'⟩ := hB.exists_isLeast ⟨t,right_mem_Icc.mpr ht,hbad⟩
  have hprev (u : ℝ) (hu : u ∈ Ico 0 s) : ‖η u‖ < r := by
    by_contra! hn
    exact (not_le.mpr hu.2) (hs' ⟨⟨hu.1,hu.2.le.trans hs.1.2⟩,hn⟩)
  have h₁ : ContinuousOn γ (Icc 0 s) := hγ.2.continuousOn.mono Icc_subset_Ici_self
  have h₂ : ContinuousOn η (Icc 0 s) := hη.2.continuousOn.mono Icc_subset_Ici_self
  let U := γ '' Icc 0 s ∪ η '' Icc 0 s
  have hU : IsCompact U := (isCompact_Icc.image_of_continuousOn h₁).union
    (isCompact_Icc.image_of_continuousOn h₂)
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hU
    hX.locallyLipschitzOn
  have hu := ODE_solution_unique_of_mem_Icc_right (v := fun _ => X)
    (s := fun _ => U) (K := L) (fun _ _ => hL)
    h₁ (fun u hu => (hγ.2 u hu.1).mono (Ici_subset_Ici.mpr hu.1))
    (fun u hu => Or.inl ⟨u,Ico_subset_Icc_self hu,rfl⟩)
    h₂ (fun u hu => by
      rw [he _ (hprev u hu)]
      exact (hη.2 u hu.1).mono (Ici_subset_Ici.mpr hu.1))
    (fun u hu => Or.inr ⟨u,Ico_subset_Icc_self hu,rfl⟩) (hγ.1.trans hη.1.symm)
  have hh := hb s hs.1.1
  rw [hu (right_mem_Icc.mpr hs.1.1)] at hh
  exact (not_le.mpr hh) hs.2

private theorem transfer (hs : LS X)
    (ha : ∃ δ > (0:ℝ), ∀ x, ‖x‖ < δ → ∀ γ, Solves X x γ ↔ Solves Y x γ) :
    LS Y ∧ (LAS X → LAS Y) := by
  obtain ⟨δ,hδ,ha⟩ := ha
  have hy : LS Y := by
    intro ε hε
    obtain ⟨d,hd,h⟩ := hs ε hε
    refine ⟨min δ d,lt_min hδ hd,fun x hx => ?_⟩
    simp only [← ha x (lt_min_iff.mp hx).1]
    exact h x (lt_min_iff.mp hx).2
  refine ⟨hy,?_⟩
  rintro ⟨_,d,hd,h⟩
  refine ⟨hy,min δ d,lt_min hδ hd,fun x hx => ?_⟩
  obtain ⟨γ,hγ,ht⟩ := h x (lt_min_iff.mp hx).2
  exact ⟨γ,(ha x (lt_min_iff.mp hx).1 γ).mp hγ,ht⟩

/-- The representative can replace the original germ in both local
stability questions. No regularity away from the germ is needed for Y. -/
theorem stability (hX : LocallyLipschitz X) (hr : 0 < r)
    (he : ∀ z, ‖z‖ < r → X z = Y z) :
    (LS X ↔ LS Y) ∧ (LAS X ↔ LAS Y) := by
  have forward (h : LS X) : LS Y ∧ (LAS X → LAS Y) := by
    obtain ⟨d,hd,hs⟩ := h r hr
    refine transfer h ⟨d,hd,fun x hx => ?_⟩
    obtain ⟨⟨γ,hγ⟩,hb⟩ := hs x hx
    exact agree hX he hγ (hb γ hγ)
  have backward (h : LS Y) : LS X ∧ (LAS Y → LAS X) := by
    obtain ⟨d,hd,hs⟩ := h r hr
    refine transfer h ⟨d,hd,fun x hx => ?_⟩
    obtain ⟨⟨γ,hγ⟩,hb⟩ := hs x hx
    have hγ' := replace (fun z hz => (he z hz).symm) hγ (hb γ hγ)
    exact fun η => (agree hX he hγ' (hb γ hγ) η).symm
  exact ⟨⟨fun h => (forward h).1,fun h => (backward h).1⟩,
    ⟨fun h => (forward h.1).2 h,fun h => (backward h.1).2 h⟩⟩

end Stability.LocalTaylor
