import Stability.Section06.PeriodSegmentVisits

/-! The compact set used by every lifted arc is known before
choosing a run. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Stack Routing.Cross
open Stability.Period.Section (E)


variable {V J : Type} {b : ℕ} {R η B D : ℝ} {N : Set U} {G : U → U}
  {g : Graph V J b} {n : Network N G R η g} {h : Width b R η}
  {γ : ℝ → U} {i k : V} {u v : Bool → Word b} {l : List J}

theorem Network.Trace.inside (tr : n.Trace h B γ D i u l k v) :
    ∀ t ∈ Icc 0 D, γ t ∈ n.interior := by
  induction tr with
  | @nil γ i u he =>
    intro t ht
    rw [le_antisymm ht.2 ht.1,he]
    exact Or.inl (mem_iUnion.mpr ⟨i,(n.site i).place_mem h⟩)
  | @cons γ δ d D j u v w l k _ _ _ _ _ hp hh _ ih =>
    intro t ht
    rcases le_total t d with he|he
    · obtain ⟨z,hz,hz',_⟩ := hp t ⟨ht.1,he⟩
      exact Or.inr (mem_iUnion.mpr ⟨j,z,hz,hz'.symm⟩)
    · have h' := hh (t-d) (sub_nonneg.mpr he)
      rw [add_sub_cancel] at h'
      rw [h']
      exact ih _ ⟨sub_nonneg.mpr he,by linarith [ht.2]⟩


end Stability.Period.Routing.Chart.Segment

