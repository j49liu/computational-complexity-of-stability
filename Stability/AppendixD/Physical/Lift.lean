import Stability.AppendixD.Physical.Angle

/-! Lifts with prescribed or freely chosen initial angles. -/
noncomputable section
namespace Stability.Isolation.Physical
open Plane LocalFlow Stability.Isolation.Geometry Real Set

variable {m : Model} {x : State} {u v t a b : ℝ}

theorem Data.angles_from (d : Data m) (hi : s m.c x < m.c)
    (h₀ : point (√(Z x)) (√(W x)) (u/2) (v/2) = x) :
    ∃ l : Angles m x, l.θ 0 = u ∧ l.p 0 = v := by
  let γ := run m.field x
  have hc : ∀ t, 0 ≤ t → Live m.field x t →
      HasDerivAt (angle m x m.B u) (2*m.B (γ t)) t :=
    fun _ ht hl => d.angle_deriv d.contB u hi ht hl
  have hd : ∀ t, 0 ≤ t → Live m.field x t →
      HasDerivAt (angle m x m.C v) (2*m.C (γ t)) t :=
    fun _ ht hl => d.angle_deriv d.contC v hi ht hl
  refine ⟨⟨_,_,hc,hd,?_⟩,angle_start _ _ _ _,angle_start _ _ _ _⟩
  intro t ht hl
  have live (r) (hr : r ∈ Icc 0 t) := live_earlier hl hr.1 hr.2
  have solve (r) (hr : r ∈ Icc 0 t) :
      HasDerivAt γ (rotate (m.A (γ r)) (m.B (γ r)) (m.C (γ r)) (γ r)) r :=
    solves_lip d.lip (live r hr)
  have zero : γ 0 = x := d.start x
  apply Prod.ext
  · apply reconstruct (θ := angle m x m.B u) (r := Z ∘ γ) (z := fun r => (γ r).1)
      (A := m.A ∘ γ) (B := m.B ∘ γ) ht
    · rw [Function.comp_apply,zero,angle_start]
      exact congrArg Prod.fst h₀
    · exact fun r hr =>
        (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)).hasFDerivAt.comp_hasDerivAt r (solve r hr)
    · exact fun r hr => Z_deriv (solve r hr)
    · exact fun r hr => (d.off_axes hi hr.1 (live r hr)).1
    · exact fun r hr => hc r hr.1 (live r hr)
  apply reconstruct (θ := angle m x m.C v) (r := W ∘ γ) (z := fun r => (γ r).2)
    (A := m.A ∘ γ) (B := m.C ∘ γ) ht
  · rw [Function.comp_apply,zero,angle_start]
    exact congrArg Prod.snd h₀
  · exact fun r hr =>
      (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)).hasFDerivAt.comp_hasDerivAt r (solve r hr)
  · exact fun r hr => W_deriv (solve r hr)
  · exact fun r hr => (d.off_axes hi hr.1 (live r hr)).2
  · exact fun r hr => hd r hr.1 (live r hr)

theorem Data.angles (d : Data m) (hi : s m.c x < m.c) : Nonempty (Angles m x) := by
  obtain ⟨u,v,he⟩ := point_cover x
  obtain ⟨l,-⟩ := d.angles_from hi he
  exact ⟨l⟩

namespace Angles

variable (l : Angles m x)

theorem continuous (ha : 0 ≤ a) (hl : Live m.field x b) :
    ContinuousOn l.θ (Icc a b) := by
  intro t ht
  have hn := ha.trans ht.1
  exact (l.clock t hn (live_earlier hl hn ht.2)).continuousAt.continuousWithinAt

theorem phase_continuous (ha : 0 ≤ a) (hl : Live m.field x b) :
    ContinuousOn l.p (Icc a b) := by
  intro t ht
  have hn := ha.trans ht.1
  exact (l.phase t hn (live_earlier hl hn ht.2)).continuousAt.continuousWithinAt

theorem strict (d : Data m) (hp : 0 < s m.c x) (hi : s m.c x < m.c)
    (ha : 0 ≤ a) (hl : Live m.field x b) : StrictMonoOn l.θ (Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (l.continuous ha hl)
  intro t ht
  have ht' := interior_subset ht
  have hn := ha.trans ht'.1
  have h := live_earlier hl hn ht'.2
  rw [(l.clock t hn h).deriv]
  exact d.clock_pos hp hi hn h

end Angles
end Stability.Isolation.Physical
