import Stability.AppendixD.Physical.Speed
import Stability.Section03.LSAdvance

/-! An orbit cannot stall inside a turn while its squared radius
stays bounded above and away from zero. The proof first rules out
a finite endpoint of the maximal live interval and then uses the
positive minimum speed on a compact annulus. -/
noncomputable section
namespace Stability.Isolation.Physical.Angles
open Plane LocalFlow Stability.Isolation.Geometry Real Set

variable {m : Model} {x : State} (l : Angles m x) {a μ R : ℝ}

theorem advance (d : Data m) (hp : 0 < s m.c x) (hi : s m.c x < m.c)
    (ha : 0 ≤ a) (hl : Live m.field x a) (hμ : 0 < μ)
    (hb : ∀ t, a ≤ t → Live m.field x t → l.θ t ≤ l.θ a + 2*π →
      X (run m.field x t) ∈ Icc μ R) :
    ∃ b, a < b ∧ Live m.field x b ∧ l.θ b = l.θ a + 2*π := by
  by_contra! hn
  have hlt (t : ℝ) (ht : a ≤ t) (ht' : Live m.field x t) :
      l.θ t < l.θ a + 2*π := by
    by_contra! h
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc ht (l.continuous ha ht')
      (show l.θ a+2*π ∈ Icc (l.θ a) (l.θ t) from
        ⟨le_add_of_nonneg_right two_pi_pos.le,h⟩)
    have hau := hu.1.lt_of_ne fun h' => by rw [← h'] at he; linarith [two_pi_pos]
    exact hn u hau (live_earlier ht' (ha.trans hu.1) hu.2) he
  obtain ⟨B,hB⟩ := (isCompact_Icc.image_of_continuousOn
    (d.run_cont hl)).isBounded.exists_norm_le
  have all_live : ∀ t, 0 ≤ t → Live m.field x t := by
    apply (evolution_lip d.lip m.field_zero).continuation x (max B (√R))
    intro t ht h
    rcases le_total t a with h'|h'
    · exact (hB _ ⟨t,⟨ht,h'⟩,rfl⟩).trans (le_max_left _ _)
    exact (le_sqrt_of_sq_le ((norm_sq _).trans (hb t h' h (hlt t h' h).le).2)).trans
      (le_max_right _ _)
  obtain ⟨k,hk,hk'⟩ := d.minimum_speed hp hi hμ R
  have hd (u : ℝ) (hu : a ≤ u) := l.clock u (ha.trans hu) (all_live u (ha.trans hu))
  obtain ⟨b,hb',he⟩ := Pulses.Word.next_turn hd hk (by
    intro t ht hh
    have ht' := all_live t (ha.trans ht)
    exact hk' _ (d.parameter (ha.trans ht) ht') (hb t ht ht' hh))
  exact hn b hb' (all_live b (ha.trans hb'.le)) he

end Stability.Isolation.Physical.Angles
