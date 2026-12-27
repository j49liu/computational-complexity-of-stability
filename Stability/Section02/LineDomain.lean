import Stability.Section02.LineProgram
import Stability.Section02.LocalConvergence

/-! # Validity of scalar programs from the two output guarantees -/
noncomputable section
namespace Stability.Line
open Plane Pad Power Filter LocalTaylor Scalar.Numeric
variable {e : ℕ} {D : ℕ → Prop} {A : ℕ → ℝ}

structure Table (e : ℕ) (D : ℕ → Prop) (A : ℕ → ℝ) : Prop where
  constant : A 0 = 0
  get : ∀ k, ∃ v, coefficient e k v
  exactCoeff : ∀ k v, coefficient e k v → val v = A k
  stop : ∀ u, D u → ∀ j, ∃ m, cutoff e u j m
  tail : ∀ u, D u → ∀ j m, cutoff e u j m → Tail A (rat u) j m

def evaluate (A : ℕ → ℝ) (x : ℝ) := ∑' k, x ^ k * A k

theorem evaluate_zero (A : ℕ → ℝ) : evaluate A 0 = A 0 := by
  rw [evaluate,tsum_eq_single 0]
  · simp
  exact fun _ h => by rw [zero_pow h,zero_mul]

theorem Table.sum (h : Table e D A) {u : ℕ} (hu : D u) (x : ℝ) (hx : ‖x‖ ≤ rat u) :
    HasSum (fun k => x ^ k * A k) (evaluate A x) := by
  obtain ⟨m,hm⟩ := h.stop u hu 0
  have hs := (h.tail u hu 0 m hm).1
  apply Summable.hasSum
  apply Summable.of_norm_bounded_eventually hs
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop m] with k hk
  rw [norm_mul,norm_pow,term,ite_eq_left hk,Real.norm_eq_abs (A k),mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx _) (abs_nonneg _)

theorem local_domain (e : ℕ) :
    (∃ F, Local e F) ↔ ∃ A, Table e.unpair.2 (fun u => rat u < radius e) A := by
  constructor
  · rintro ⟨F,hz,A,h⟩
    have he : evaluate A 0 = F 0 :=
      (h.represents 0 (by rw [norm_zero]; exact rat_pos _)).tsum_eq
    exact ⟨A,(evaluate_zero A).symm.trans (he.trans hz),h.get,h.exactCoeff,h.stop,h.tail⟩
  rintro ⟨A,h⟩
  refine ⟨_,(evaluate_zero A).trans h.constant,A,?_,h.get,h.exactCoeff,h.stop,h.tail⟩
  intro x hx
  obtain ⟨u,hu,hr⟩ := rat_between (norm_nonneg x) hx
  exact h.sum hr x hu.le

theorem entire_domain (e : ℕ) :
    (∃ F, Entire e F) ↔ ∃ A, Table e (fun _ => True) A := by
  constructor
  · rintro ⟨F,hz,A,h⟩
    have he : evaluate A 0 = F 0 := (h.represents 0).tsum_eq
    exact ⟨A,(evaluate_zero A).symm.trans (he.trans hz),h.get,h.exactCoeff,
      fun u _ => h.stop u,fun u _ => h.tail u⟩
  rintro ⟨A,h⟩
  refine ⟨_,(evaluate_zero A).trans h.constant,A,?_,h.get,h.exactCoeff,
    fun u => h.stop u trivial,fun u => h.tail u trivial⟩
  intro x
  obtain ⟨u,hu,_⟩ := rat_between (norm_nonneg x) (lt_add_one ‖x‖)
  exact h.sum (u := u) trivial x hu.le

end Stability.Line
