import Stability.Section09.PhysicalOrbits

/-! # The stability equivalences for a physical realization -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

theorem Track.untagged {q C : ℝ} {H R s : ℝ → ℝ} (h : Track q C H R s) (hq : q = 0) :
    Track q C (fun _ => 0) R s := by
  refine ⟨h.label,h.size,continuousOn_const,h.rc,fun _ _ => by norm_num,h.reward,h.initial,?_⟩
  intro t ht
  apply (h.ode t ht).congr_deriv
  simp [rate,hq]

open Tests.Data Rates.Universal
namespace Angular
variable {N H : ℕ}

open Plane
namespace Rotor.Shell
variable {A : Rotor N H} {e m : ℕ} {F : Point N H → Point N H} {C : ℝ}
    {v : ℝ → Point N H} {s : ℝ → ℝ} (h : A.Shell e m F)
include h

theorem model (hc : A.Bound C) : Model F V (U e) m C := by
  refine ⟨h.lip,h.complete hc,V_zero,V_cont.continuousAt,V_norm,?_,?_⟩
  · intro x γ hγ
    by_cases hx : x = 0
    · rw [hx] at hγ
      exact .inl (h.stationary γ hγ)
    obtain ⟨ϕ,y,s,η,hϕ,hr,hη,hl,_⟩ := h.start hc hx
    let w := fun t => (ϕ t y).val
    have hs : A.Radial w C s := hr
    have hγ' : Linked V m γ s := by
      intro t ht
      have hi : 0 ≤ Track.clock m s t := by
        have hpos (u) (hu : u ∈ Icc 0 t) : 0 ≤ (s u ^ m)⁻¹ :=
          inv_nonneg.mpr (pow_nonneg (hs.1.pos hu.1).le m)
        exact intervalIntegral.integral_nonneg ht hpos
      rw [hγ.unique hη h.lip (mem_Ici.mpr hi)]
      exact hl _ ht
    right
    rcases (ratio_nonneg (w 0)).eq_or_lt with hq|hq
    · exact ⟨_,_,_,_,hs.1.untagged hq.symm,hγ',.inl (fun _ _ => rfl)⟩
    refine ⟨_,_,_,_,hs.1,hγ',?_⟩
    rcases (weight_nonneg (w 0)).eq_or_lt with hw|hw
    · exact .inl (fun t _ => (A.path_of_flow hϕ y).zero hw.symm t)
    right
    by_cases hm : Missing e (ratio (w 0))
    · exact .inl hm
    have he : w 0 = y.val := by simp [w]
    rw [he] at hq hw hm
    exact .inr (mean_negative hϕ hw hq hm)
  · intro n hn
    obtain ⟨v,hv,hq,hh⟩ := A.high hn
    obtain ⟨s,γ,hs,hr,hγ,hl,_⟩ := h.realize hc hv (scale_pos n)
    have ht := hr.1
    rw [hq] at ht
    exact ⟨_,γ,_,_,s,hγ,ht,hl,hs,fun t _ => hh t⟩

end Rotor.Shell

end Angular
end Stability.Reward

