import Stability.Section02.Tests
import Stability.AppendixC.SlitDetection

/-! The shifted set in Appendix C and its two index predicates. -/
namespace Stability.Slit
open Filter Rates.Universal Turns

def Shift (h e m : ℕ) := (0 < m ∧ m ≤ h) ∨ ∃ j, m = h+1+j ∧ U e j

theorem missing_shift_iff {m h e : ℕ} (hm : 0 < m) :
    ¬Shift h e m ↔ ∃ j, m = h+1+j ∧ ¬U e j := by
  constructor
  · intro he
    have hg : h+1 ≤ m := by
      by_contra h'
      exact he (.inl ⟨hm,by omega⟩)
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hg
    exact ⟨j,hj,fun hu => he (.inr ⟨j,hj,hu⟩)⟩
  rintro ⟨j,rfl,hj⟩ (hm' | ⟨k,hk,hu⟩)
  · omega
  exact hj ((Nat.add_left_cancel hk).symm ▸ hu)

theorem missing_double_iff (h e n : ℕ) :
    (∃ m : ℕ, 0 < m ∧ n = 2*m ∧ ¬Shift h e m) ↔
    ∃ j : ℕ, n = 2*(h+1+j) ∧ ¬U e j := by
  constructor
  · rintro ⟨m,hm,rfl,he⟩
    obtain ⟨j,rfl,hj⟩ := (missing_shift_iff hm).mp he
    exact ⟨j,rfl,hj⟩
  rintro ⟨j,rfl,hj⟩
  have hm : 0 < h+1+j := by omega
  exact ⟨_,hm,rfl,(missing_shift_iff hm).mpr ⟨j,rfl,hj⟩⟩

theorem pattern_of_shift {h e : ℕ} {F : ℂ → ℂ}
    (hj : ∀ n : ℕ, 0 < n → (jump n (label n) F = 0 ↔
      ∃ m : ℕ, 0 < m ∧ n = 2*m ∧ ¬Shift h e m)) : Pattern F (U e) h :=
  fun n hn => (hj n hn).trans (missing_double_iff h e n)

theorem eventually_iff_cofinite (e : ℕ) :
    (∀ᶠ j in atTop, U e j) ↔ Plane.Index.Cofinite e := by
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite]
  rfl

theorem forall_iff_total (e : ℕ) : (∀ j, U e j) ↔ Plane.Index.Total e := Iff.rfl

end Stability.Slit
