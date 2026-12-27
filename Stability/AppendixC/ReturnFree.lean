import Stability.AppendixC.ReturnRadius

/-! Stability converts a ball of starts to a ball of entire orbits.
An equilibrium other than the origin would invalidate the return test. -/
namespace Stability.Period
open Plane Euler Set
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Evolution E} {F : E → E} {g : Grid E} {p : Routines} {e j m : ℕ}
open Filter Topology

theorem free_iff (hr : Traces f F) (h : ODE.Realizes f F)
    (hl : ∀ x t, 0 ≤ t → f.live x t) (hs : ODE.LS F) (hu : ∀ x, F x = 0 → x = 0) :
    Free F ↔ Near f := by
  constructor
  · rintro ⟨r,hp,hn⟩
    obtain ⟨δ,hδ,hb⟩ := hs r hp
    refine ⟨δ,hδ,fun x hx hx' d hd hret => ?_⟩
    have ht := h.solve x (hl x)
    have hm : ∃ u ∈ Ioo 0 d, f.run x u ≠ x := by
      by_contra! hno
      have hc : d/2 ∈ Ioo (0:ℝ) d := ⟨half_pos hd,half_lt_self hd⟩
      have he : f.run x =ᶠ[𝓝 (d/2)] fun _ => x := by
        filter_upwards [Ioo_mem_nhds hc.1 hc.2] with u hu
        exact hno u hu
      have hf := hr x (d/2) hc.1.le (hl _ _ hc.1.le)
      rw [hno _ hc] at hf
      exact hx (hu _ (hf.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he)))
    apply hn
    refine ⟨f.run x,d,by rw [f.start]; exact ht,hd,by rw [f.start]; exact hm,?_⟩
    intro t ht'
    refine ⟨?_,(hb x hx').2 _ ht t ht'⟩
    rw [add_comm,f.evolve _ _ _ hd.le ht' (hl _ _ (add_nonneg hd.le ht')),hret]
  rintro ⟨δ,hδ,hn⟩
  refine ⟨δ,hδ,?_⟩
  rintro ⟨γ,d,hγ,hd,⟨u,hu',hne⟩,hb⟩
  have hx : γ 0 ≠ 0 := by
    intro he
    apply hne
    rw [← (h.maximal _ _ hγ _ hu'.1.le).2,he,f.fixed _ hu'.1.le]
  refine hn _ hx (hb _ le_rfl).2 d hd ?_
  rw [(h.maximal _ _ hγ _ hd.le).2]
  simpa using (hb 0 le_rfl).1

end Stability.Period
