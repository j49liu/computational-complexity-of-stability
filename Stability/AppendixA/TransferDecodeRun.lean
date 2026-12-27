import Stability.AppendixA.TransferDecodeFrame
import Stability.AppendixA.TransferInversion
import Stability.AppendixA.TransferProjection

/-! # Complete physical computations and their running time

An arbitrary completed run preserves every exterior stream of a
proper frame. Even on malformed inputs the scan count is bounded
in terms of the initial occupied prefixes and the number of decoded
instructions. The latter bound counts any wrongly tagged symbols. -/
namespace Stability.Transfer

variable {Q I A H : Type} [DecidableEq I] {x y : Tape I A} {n m : ℕ}
    {g : Graph Q I A} {q t : Q} {c : Op I A}

theorem Instruction.time_eq (h : Instruction c x y n) :
    duration c x y = n := by
  cases h with
  | idle => rfl
  | push hp hc _ | pop hp hc _ =>
    simp only [duration,contents_length hp hc]

theorem instruction_iff :
    Instruction c x y n ↔ Physical c x y ∧ n = duration c x y := by
  refine ⟨fun h => ⟨h.physical,h.time_eq.symm⟩,?_⟩
  rintro ⟨h,rfl⟩
  cases c with
  | idle =>
    obtain rfl : y = x := h
    exact .idle
  | use p i a =>
    cases p with
    | true =>
      obtain ⟨xs,w,d,l,r,hp,hc,hd,rfl,rfl⟩ := (show Writes i a x y from h)
      rw [duration,contents_length hp hc]
      exact .push hp hc hd
    | false =>
      obtain ⟨xs,w,d,l,r,hp,hc,hd,rfl,rfl⟩ := (show Writes i a y x from h)
      rw [duration,contents_length hp hc]
      exact .pop hp hc hd

/-- An exact first-instruction decomposition for an arbitrary graph.
The converse realizes the instruction in the given time. -/
theorem run_iff :
    Run g n (.base q) x (.base t) y ↔
    (q = t ∧ x = y ∧ n = 0) ∨
    ∃ u c z k, n = k + duration c x z ∧ g q c u ∧ Physical c x z ∧
      Run g k (.base u) z (.base t) y := by
  constructor
  · intro h
    rcases h.invert_time with hh | ⟨u,c,z,k,j,rfl,he,hi,h'⟩
    · exact Or.inl hh
    exact Or.inr ⟨u,c,z,k,by rw [hi.time_eq],he,hi.physical,h'⟩
  rintro (⟨rfl,rfl,rfl⟩|⟨u,c,z,k,rfl,he,hc,hk⟩)
  · exact .nil
  · exact (hc.run he).append hk

theorem Run.preserves {s : I → List A} {l r : Word I A}
    (h : Run g n (.base q) (frame (columns s m) l r) (.base t) y)
    (hm : ∀ j, (s j).length < m) :
    y = frame (columns (contents y) m) l r ∧ ∀ j, (contents y j).length < m := by
  induction n using Nat.strong_induction_on generalizing q s with
  | h n ih =>
    rcases h.invert with ⟨_,he,_⟩ | ⟨u,c,z,k,hk,_,hc,hr⟩
    · rw [← he,contents_frame s hm]
      exact ⟨rfl,hm⟩
    obtain ⟨hz,hs⟩ := hc.preserves hm
    rw [hz] at hr
    exact ih k hk hr hs

theorem Instruction.bound (h : Instruction c x y n)
    (hm : ∀ i, (contents x i).length ≤ m) :
    n ≤ 2*m+6 ∧ ∀ i, (contents y i).length ≤ m+1 := by
  rw [← h.time_eq]
  have hc := h.physical
  cases c with
  | idle =>
    obtain rfl : y = x := hc
    exact ⟨by simp [duration],fun i => Nat.le_succ_of_le (hm i)⟩
  | use p i a =>
    cases p with
    | true =>
      refine ⟨by rw [duration]; gcongr; exact hm i,fun j => ?_⟩
      rw [hc.push]
      by_cases he : j = i
      · subst j; simpa using hm i
      rw [Logical.put_away _ he]
      exact Nat.le_succ_of_le (hm j)
    | false =>
      have hs := hm i
      rw [hc.pop,Logical.put_at,List.length_cons] at hs
      refine ⟨by rw [duration]; omega,fun j => ?_⟩
      by_cases he : j = i
      · subst j; omega
      have hj := hm j
      rw [hc.pop,Logical.put_away _ he] at hj
      exact Nat.le_succ_of_le hj

variable {b : Logical.Graph Q I A H} {u v : Media I A H}

theorem Run.decode_bound (h : Run (compile b) n (.base q) u (.base t) v)
    (hm : ∀ i, (contents u i).length ≤ m) :
    ∃ j ≤ n, n ≤ j*(2*(m+j)+6) ∧
      (∀ i, (contents v i).length ≤ m+j) ∧
      Logical.Run b j q (project (contents u)) t (project (contents v)) := by
  have hf : Faithful (contents (I := Option I) (A := A ⊕ H)) := fun _ _ _ _ h => h.contents
  induction n using Nat.strong_induction_on generalizing q u m with
  | h n ih =>
    rcases h.invert_time with ⟨rfl,rfl,rfl⟩ | ⟨r,_,z,k,a,rfl,⟨c,he,rfl⟩,hi,hk⟩
    · exact ⟨0,le_rfl,by simp,hm,.nil⟩
    obtain ⟨ha,hz⟩ := hi.bound hm
    obtain ⟨j,hj,hk',hv,hr⟩ := ih k (Nat.lt_add_of_pos_right hi.positive) hk hz
    rw [show m+1+j = m+(j+1) by omega] at hk' hv
    refine ⟨j+1,by have := hi.positive; omega,?_,hv,.cons he (hf.acts hi.physical) hr⟩
    rw [Nat.succ_mul]
    exact Nat.add_le_add hk' (by omega)

end Stability.Transfer
