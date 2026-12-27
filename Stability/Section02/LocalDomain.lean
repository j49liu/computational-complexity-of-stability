import Stability.Section02.LocalComponents
import Stability.Section02.LocalConvergence

/-! # Validity without a supplied field

Membership of the domain is equivalent to giving only the exact
coefficient table, equilibrium constant and cutoff guarantees. In
particular, existence of a realizing field is a consequence of those
guarantees. -/
noncomputable section
namespace Stability.StrictTaylor
open Plane Pad Power LocalTaylor

variable {n e : ℕ} {A : Multi n → Space n} {F : Space n → Space n}

/-- The argument D selects the radius queries that must terminate. -/
structure Table (n e : ℕ) (D : ℕ → Prop) (A : Multi n → Space n) : Prop where
  constant : A 0 = 0
  get : ∀ k, ∃ v, (decoder n).coeff e k v
  exactCoeff : ∀ k v, (decoder n).coeff e k v → Power.read v = A k
  stop : ∀ u, D u → ∀ j, ∃ m, (decoder n).cutoff e u j m
  tail : ∀ u, D u → ∀ j m, (decoder n).cutoff e u j m → StrictTail A (rat u) j m

theorem Table.majorant {D : ℕ → Prop} (h : Table n e D A) (u : ℕ) (hu : D u) :
    ∃ N, Tail A (rat u) 1 N := by
  obtain ⟨m,hm⟩ := h.stop u hu (1+(n+2))
  exact ⟨m+1,(h.tail u hu _ m hm).vector (rat_pos _).le⟩

theorem Table.local_name (h : Table n e.unpair.2 (fun u => rat u < radius e) A) :
    Name (decoder n) e A (evaluate A) :=
  ⟨local_sum h.majorant,h.get,h.exactCoeff,h.stop,h.tail⟩

theorem Table.entire_name (h : Table n e (fun _ => True) A) :
    EntireName (decoder n) e A (evaluate A) :=
  ⟨entire_sum (fun u => h.majorant u trivial),h.get,h.exactCoeff,
    fun u => h.stop u trivial,fun u => h.tail u trivial⟩

private theorem constant {F : Space n → Space n}
    (hz : F 0 = 0) (h : HasSum (fun k => monomial (0 : Space n) k • A k) (F 0)) :
    A 0 = 0 := by
  rw [← evaluate_zero A,evaluate,h.tsum_eq,hz]

theorem local_domain (n e : ℕ) :
    (∃ F : Space n → Space n, Accepts e F) ↔
      ∃ A, Table n e.unpair.2 (fun u => rat u < radius e) A := by
  constructor
  · rintro ⟨F,hz,A,h⟩
    have hx : ‖(0 : Space n)‖ < radius e := by rw [norm_zero]; exact rat_pos _
    exact ⟨A,constant hz (h.represents _ hx),h.get,h.exactCoeff,h.stop,h.tail⟩
  rintro ⟨A,h⟩
  exact ⟨_,(evaluate_zero A).trans h.constant,A,h.local_name⟩

theorem entire_domain (n e : ℕ) :
    (∃ F : Space n → Space n, Entire e F) ↔ ∃ A, Table n e (fun _ => True) A := by
  constructor
  · rintro ⟨F,hz,A,h⟩
    exact ⟨A,constant hz (h.represents _),h.get,h.exactCoeff,
      fun u _ => h.stop u,fun u _ => h.tail u⟩
  rintro ⟨A,h⟩
  exact ⟨_,(evaluate_zero A).trans h.constant,A,h.entire_name⟩

end Stability.StrictTaylor
