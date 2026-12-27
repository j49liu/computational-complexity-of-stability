import Stability.Section03.LSReparamDefs

/-! Invert the clock on the open interval so that the derivatives are
two-sided at both endpoints of each closed angular slice. -/
noncomputable section
namespace Stability.Pulses.Word
open Filter Topology Real Set Stability.Pulses.Lie Coordinate

variable {S : Set ℝ} {D : Formula} {F : Four} {ℓ e : ℕ} {t : Time}
  {θ φ : ℝ → ℝ} {p : ℝ → Point}

theorem clock_inverse {u : ℝ → ℝ} (ho : IsOpen S) (hc : Convex ℝ S)
    (hd : ∀ s ∈ S, HasDerivAt θ (u s) s) (hu : ContinuousOn u S)
    (hp : ∀ s ∈ S, 0 < u s) :
    StrictMonoOn θ S ∧ ∃ τ : ℝ → ℝ, ∀ s ∈ S,
      τ (θ s) = s ∧ HasDerivAt τ (u s)⁻¹ (θ s) := by
  have hm : StrictMonoOn θ S := strictMonoOn_of_deriv_pos hc (HasDerivAt.continuousOn hd)
    (fun s hs => by
      have hs' := interior_subset hs
      rw [(hd s hs').deriv]
      exact hp s hs')
  let τ := Function.invFunOn θ S
  have ht : ∀ s ∈ S, τ (θ s) = s := fun _ hs => hm.injOn.leftInvOn_invFunOn hs
  refine ⟨hm,τ,fun s hs => ⟨ht s hs,?_⟩⟩
  have hh : HasStrictDerivAt θ (u s) s :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt
      ((ho.eventually_mem hs).mono hd) (hu.continuousAt (ho.mem_nhds hs))
  exact (hh.to_local_left_inverse (hp s hs).ne'
    ((ho.eventually_mem hs).mono ht)).hasDerivAt


theorem parametrized (ho : IsOpen S) (hc : Convex ℝ S) (y : ℝ → Chart)
    (hy : ∀ s ∈ S, (y s).pt = p s ∧ (y s).x = (wSq (p s),φ s) ∧
      (y s).e = e ∧ (y s).t = t ∧ (y s).θ = θ s)
    (hv : ∀ s ∈ S, DifferentiableAt ℝ φ s)
    (hd : ∀ s ∈ S, HasDerivAt (fun u => raw (p u)) (F.read (p s)) s)
    (hθ : ∀ s ∈ S, HasDerivAt θ (value (p s) D * chi ℓ (p s)) s)
    (hu : ContinuousOn (fun s => value (p s) D * chi ℓ (p s)) S)
    (hp : ∀ s ∈ S, 0 < value (p s) D * chi ℓ (p s)) :
    Lifted D F ℓ e t p S θ φ := by
  obtain ⟨hm,τ,hτ⟩ := clock_inverse ho hc hθ hu hp
  let r : ℝ → Chart := y ∘ τ
  have hτ' (s : ℝ) (hs : s ∈ S) : r (θ s) = y s := congrArg y (hτ s hs).1
  refine ⟨hm,hθ,fun a ha b hb hab => ⟨r,?_,(congrArg Chart.x (hτ' a ha)).trans (hy a ha).2.1,
    (congrArg Chart.x (hτ' b hb)).trans (hy b hb).2.1⟩⟩
  have hsub : Icc a b ⊆ S := by
    rw [← uIcc_of_le hab,← segment_eq_uIcc]
    exact hc.segment_subset ha hb
  have surj (u : ℝ) (hu : u ∈ Icc (θ a) (θ b)) : ∃ s ∈ S, θ s = u := by
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc hab
      ((HasDerivAt.continuousOn hθ).mono hsub) hu
    exact ⟨s,hsub hs,he⟩
  constructor
  · intro u hu
    obtain ⟨s,hs,rfl⟩ := surj u hu
    rw [hτ' s hs]
    exact (hy s hs).2.2.1
  · intro u hu
    obtain ⟨s,hs,rfl⟩ := surj u hu
    rw [hτ' s hs]
    exact (hy s hs).2.2.2.1
  · intro u hu
    obtain ⟨s,hs,rfl⟩ := surj u hu
    rw [hτ' s hs]
    exact (hy s hs).2.2.2.2
  · intro u hu
    obtain ⟨s,hs,rfl⟩ := surj u hu
    have he : (fun u => (y u).x.2) =ᶠ[𝓝 s] φ := (ho.eventually_mem hs).mono
      (fun u hu => congrArg Prod.snd (hy u hu).2.1)
    have hφ : DifferentiableAt ℝ (fun u => (y u).x.2) (τ (θ s)) := by
      rw [(hτ s hs).1]
      exact (hv s hs).congr_of_eventuallyEq he
    exact hφ.comp _ (hτ s hs).2.differentiableAt
  · intro u hu
    obtain ⟨s,hs,rfl⟩ := surj u hu
    have he : (fun u => raw (y u).pt) =ᶠ[𝓝 s] (fun u => raw (p u)) :=
      (ho.eventually_mem hs).mono (fun u hu => congrArg raw (hy u hu).1)
    have hz : HasDerivAt (fun u => raw (y u).pt) (F.read (p s)) (τ (θ s)) := by
      rw [(hτ s hs).1]
      exact (hd s hs).congr_of_eventuallyEq he
    rw [hτ' s hs,(hy s hs).1]
    exact hz.scomp _ (hτ s hs).2

end Stability.Pulses.Word
