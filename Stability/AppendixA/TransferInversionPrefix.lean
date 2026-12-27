import Stability.AppendixA.TransferInversion
import Stability.AppendixA.TransferProjection

/-! # Recovering every logical observation from an arbitrary completed scan

A deterministic logical prefix dictates a sequence of instructions on a
possibly malformed tape. Uniqueness in reverse identifies the physical
prefix ending at the resulting observation. -/
namespace Stability.Transfer

variable {Q I A H : Type} [DecidableEq I] {g : Graph Q I A} {m n : ℕ}
  {q r t : State Q I} {x y z : Tape I A}

/-- Cancel a known prefix of a deterministic path. -/
theorem Run.after (hg : Branch g) (h : Run g n q x t y)
    (hp : Run g m q x r z) (hm : m ≤ n) : ∃ k, n = k+m ∧ Run g k r z t y := by
  induction hp generalizing n with
  | nil => exact ⟨_,rfl,h⟩
  | cons e a _ ih =>
    cases h with
    | nil => omega
    | cons f b h =>
      rcases branch hg e f with ⟨rfl,rfl⟩ | hn
      · obtain rfl := a.det b
        obtain ⟨k,hk,hr⟩ := ih h (Nat.le_of_succ_le_succ hm)
        exact ⟨k,by omega,hr⟩
      exact (hn.excludes a b).elim

/-- The same cancellation in the reverse graph finds the physical prefix. -/
theorem Run.before (hg : Branch (converse g)) (h : Run g n q x t y)
    (hs : Run g m r z t y) (hm : m ≤ n) : ∃ k, n = m+k ∧ Run g k q x r z := by
  obtain ⟨k,hk,hp⟩ := h.backward.after hg hs.backward hm
  exact ⟨k,by omega,by simpa only [converse_converse,reflect_reflect] using hp.backward⟩

variable {read : Media I A H → Rows I A H} {b : Logical.Block Q I A H}
  {u v : Media I A H} {s w : Q} {a : Logical.Mem I A H}

/-- Each logical step consumes at least one transfer. The remainder
starts at a tape projecting to the specified intermediate memory. -/
theorem Run.remainder (hf : Faithful read)
    (h : Run (compile b.edge) n (.base s) u (.base b.stop) v)
    (hp : Logical.Run b.edge m s (project (read u)) w a) :
    ∃ k z, k+m ≤ n ∧ project (read z) = a ∧
      Run (compile b.edge) k (.base w) z (.base b.stop) v := by
  induction m generalizing n s u with
  | zero =>
    cases hp
    exact ⟨_,_,le_rfl,rfl,h⟩
  | succ m ih =>
    cases hp with
    | cons e ha hp =>
      rcases h.invert with ⟨rfl,_,_⟩ | ⟨r,_,z,k,hk,⟨c,hc,rfl⟩,hu,hr⟩
      · exact (b.last e).elim
      have hv := hf.acts hu
      rcases b.branch e hc with ⟨rfl,rfl⟩ | hn
      · obtain rfl := ha.det hv
        obtain ⟨j,l,hj,he,hp⟩ := ih hr hp
        exact ⟨j,l,by omega,he,hp⟩
      exact (hn.excludes ha hv).elim

/-- An actual visit to the specified control and projected memory
occurs along this very physical run. -/
theorem Run.observe (hf : Faithful read)
    (h : Run (compile b.edge) n (.base s) u (.base b.stop) v)
    (hp : Logical.Run b.edge m s (project (read u)) w a) :
    ∃ i j z, m ≤ i ∧ n = j+i ∧ project (read z) = a ∧
      Run (compile b.edge) i (.base s) u (.base w) z ∧
      Run (compile b.edge) j (.base w) z (.base b.stop) v := by
  obtain ⟨j,z,hj,he,hr⟩ := h.remainder hf hp
  obtain ⟨i,hi,hp⟩ := h.before (compile_merge b) hr (by omega)
  exact ⟨i,j,z,by omega,hi,he,hp,hr⟩

end Stability.Transfer
