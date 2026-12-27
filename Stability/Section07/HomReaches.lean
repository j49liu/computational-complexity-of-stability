import Stability.Section07.HomUp
import Stability.Section07.UnsignedDecode

/-! An infinite set of upward hits on a half line reaches every
positive turn. No uniform lower bound on the speed is required. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport


open Radial

theorem reaches_turns {g : ℝ → ℝ} {w : ℝ} (hw : 0 < w)
    (hd : ∀ t, 0 ≤ t → HasDerivAt φ (g t) t) (h₀ : φ 0 ∈ Ico 0 w)
    (hp : ∀ t, 0 ≤ t → (∃ j : ℤ, φ t = (j:ℝ)*w) → 0 < g t)
    (hi : {t | 0 ≤ t ∧ ∃ j : ℤ, φ t = (j:ℝ)*w}.Infinite) (i : ℕ) :
    ∃ x, Cut φ ((i+1:ℝ)*w) x := by
  have hc : ContinuousOn φ (Ici 0) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have low (t) (ht : 0 ≤ t) : -w ≤ φ t := by
    have hl := (neg_lt_zero.mpr hw).trans_le h₀.1
    exact no_reverse hc (fun s hs => hd s hs.le) hl.ne'
      (fun s hs he => hp s hs.le ⟨-1,by simp [he]⟩) le_rfl hl.le ht
  obtain ⟨S,hS,hcS⟩ := hi.exists_subset_card_eq (i+2+1)
  let t := S.orderEmbOfFin hcS
  have hh (j) := hS (S.orderEmbOfFin_mem hcS j)
  have hpos : 0 ≤ t 0 := (hh 0).1
  have h := phase_progress (a := t 0) (b := t (Fin.last (i+2)))
    (fun s hs => hd s (hpos.trans hs.1)) hw (fun s hs => hp s (hpos.trans hs.1))
    t t.strictMono (fun j => ⟨⟨t.monotone (Fin.zero_le _),t.monotone (Fin.le_last _)⟩,
      (hh j).2⟩) rfl rfl
  apply Cut.exists_of_reaches hc _ (show 0 ≤ t (Fin.last (i+2)) from (hh _).1)
  · push_cast at h
    linarith [low _ hpos]
  exact h₀.2.le.trans (le_mul_of_one_le_left hw.le (by simp))


end Stability.Homogeneous
