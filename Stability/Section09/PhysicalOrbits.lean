import Stability.Section09.Trajectory

/-! # Every forward solution and the exclusion of periodic physical orbits -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open Tests.Data Rates.Universal
namespace Angular
variable {N H : ℕ}

open Plane
namespace Rotor.Shell
variable {A : Rotor N H} {e m : ℕ} {F : Point N H → Point N H} {C : ℝ}
    {v : ℝ → Point N H} {s : ℝ → ℝ} (h : A.Shell e m F)
include h

theorem start (hc : A.Bound C) {x : Point N H} (hx : x ≠ 0) :
    ∃ (ϕ : Flow ℝ (sphere N H)) (y : sphere N H), ∃ s γ,
      let w := fun t => (ϕ t y).val
      Generates ϕ (A.vector e) ∧ A.Radial w C s ∧ ODE.Solves F x γ ∧
        Linked V m γ s ∧ γ 0 = inflate (s 0) (w 0) ∧
        ∀ t, 0 < t → ∃ u, 0 < u ∧ γ t = inflate (s u) (w u) := by
  obtain ⟨ϕ,hϕ⟩ := A.flow e (A.core.β e)
  let y : sphere N H := ⟨normalize x,unit_normalize hx⟩
  have h₀ : inflate (V x) (ϕ 0 y).val = x := by
    rw [ϕ.map_zero]
    exact from_normalize hx
  obtain ⟨s,γ,hs,hr,hγ,hl,ht⟩ :=
    h.realize hc (A.path_of_flow (e := e) hϕ y) (V_pos hx)
  rw [h₀] at hγ
  exact ⟨ϕ,y,s,γ,hϕ,hr,hγ,hl,by rw [hs,h₀,hγ.1],ht⟩

theorem complete (hc : A.Bound C) (x : Point N H) : ∃ γ, ODE.Solves F x γ := by
  by_cases hx : x = 0
  · exact hx.symm ▸ ⟨_,h.trivial⟩
  obtain ⟨_,_,_,γ,_,_,hγ,_⟩ := h.start hc hx
  exact ⟨γ,hγ⟩

theorem no_returns (hc : A.Bound C) (x : Point N H) (γ : ℝ → Point N H)
    (hγ : ODE.Solves F x γ) (T : ℝ) (ht : 0 < T) (he : γ T = x) :
    ∀ t, 0 ≤ t → γ t = 0 := by
  by_cases hx : x = 0
  · rw [hx] at hγ
    exact h.stationary γ hγ
  obtain ⟨ϕ,y,s,η,hϕ,hr,hη,_,h₀,ht'⟩ := h.start hc hx
  obtain ⟨u,hu,hret⟩ := ht' T ht
  have hi := hη.unique hγ h.lip (mem_Ici.mpr ht.le)
  have hh := hret.symm.trans (hi.trans (he.trans (hη.1.symm.trans h₀)))
  obtain ⟨hs,hy⟩ := inflate_inj (hr.1.pos hu.le) hr.1.initial
    (ϕ u y).property (ϕ 0 y).property hh
  have hp : ϕ u y = y := by simpa using (Subtype.ext hy : ϕ u y = ϕ 0 y)
  have hv : Function.Periodic (fun t => (ϕ t y).val) u := by
    intro t
    simp only [ϕ.map_add,hp]
  exact ((A.path_of_flow hϕ y).no_cycle hu hv hr.1 hs).elim

end Rotor.Shell

end Angular
end Stability.Reward
