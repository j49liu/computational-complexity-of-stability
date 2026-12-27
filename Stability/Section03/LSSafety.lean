import Stability.Section03.LSSlot

/-! Uniform control of the derivative along the retained generator and
its time-corrected flow. -/
noncomputable section
namespace Stability.Pulses.Word
open Filter Topology Stability.Pulses.Lie Real Set

def SafeThroughout (l : Letter) (z : Sample) (B : ℝ) :=
  ∀ u ∈ Icc (0:ℝ) c,
    Safe l.k (u*amp l z.1 z.2) z.1.x ∧ |u*amp l z.1 z.2| ≤ B

theorem safe_throughout (l : Letter) :
    ∃ K : ℕ, ∀ᶠ z in regime, SafeThroughout l z (z.1.T^K) := by
  obtain ⟨K,hK⟩ := (PolyBound.const c).mul (amp_tame l).bound
  refine ⟨K,?_⟩
  have hq : ∀ᶠ z in regime, l.k = .quad → c * |amp l z.1 z.2| * |z.1.x.1| < 1/2 := by
    by_cases hk : l.k = .quad
    · exact (safe_quad l hk bounded_unit).mono (fun _ h _ => h)
    exact Eventually.of_forall fun _ h => (hk h).elim
  have hl : ∀ᶠ z in regime, l.k = .lin → |c*amp l z.1 z.2| < 1 := by
    by_cases hk : l.k = .lin
    · have hn : 0 < l.n := by
        by_contra! h
        have h' := l.fixed (Nat.eq_zero_of_le_zero h)
        simp [hk] at h'
      filter_upwards [amp_small l hn (PolyBound.const c) 0] with z hz
      exact fun _ => by simpa [mul_comm] using hz
    exact Eventually.of_forall fun _ h => (hk h).elim
  filter_upwards [hq,hl,hK] with z hq hl hk
  intro u hu
  have h : |u*amp l z.1 z.2| ≤ |c*amp l z.1 z.2| := by
    rw [abs_mul,abs_mul,abs_of_nonneg hu.1,abs_of_pos c_pos]
    exact mul_le_mul_of_nonneg_right hu.2 (abs_nonneg _)
  refine ⟨⟨fun h' => ?_,fun h' => (le_abs_self _).trans (h.trans (hl h').le)⟩,h.trans hk⟩
  have hh := mul_le_mul_of_nonneg_right h (abs_nonneg z.1.x.1)
  rw [← abs_mul,abs_mul c,abs_of_pos c_pos] at hh
  linarith [hq h',le_abs_self (u*amp l z.1 z.2*z.1.x.1)]

theorem safe_list (w : List Letter) :
    ∃ K : ℕ, ∀ᶠ z in regime, ∀ l ∈ w, SafeThroughout l z (z.1.T^K) := by
  induction w with
  | nil => exact ⟨0,by simp⟩
  | cons l w ih =>
    obtain ⟨K,hK⟩ := ih
    obtain ⟨M,hM⟩ := safe_throughout l
    refine ⟨max M K,?_⟩
    filter_upwards [hK,hM,large 1] with z hk hm ht
    intro a ha u hu
    rcases List.mem_cons.mp ha with rfl|h
    · exact ⟨(hm u hu).1,(hm u hu).2.trans (pow_le_pow_right₀ ht (le_max_left _ _))⟩
    · exact ⟨(hk a h u hu).1,(hk a h u hu).2.trans (pow_le_pow_right₀ ht (le_max_right _ _))⟩

theorem scaled_bounds (w : List Letter) :
    ∃ K L H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∀ p : Input, H₀+2 ≤ p.T →
      p.e ≤ p.T → |p.x.1| ≤ p.T →
      Controlled w K H p ∧ ∀ l ∈ w, SafeThroughout l (p,small p H) (p.T^L) := by
  obtain ⟨K,hK⟩ := list_bound w
  obtain ⟨L,hL⟩ := safe_list w
  obtain ⟨N,hN⟩ := hK.and hL
  refine ⟨K,L,N+1,fun H hH p ht he hx => ?_⟩
  have hp := p.pos
  have h₁ : 1 < p.T := by push_cast at ht; linarith
  have hε : 0 < small p H := by unfold small; positivity
  apply hN (p,small p H)
  refine ⟨?_,he,hx,?_⟩
  · push_cast at ht; dsimp; linarith
  · dsimp only
    rw [abs_of_pos hε]
    exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr
      (pow_lt_pow_right₀ h₁ (by omega : N < H))

end Stability.Pulses.Word
