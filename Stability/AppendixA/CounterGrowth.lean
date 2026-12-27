import Stability.AppendixA.CounterCeiling

/-! # Strict improvement of every proposed ceiling

A successful group consumes d zeros from the right and creates d+1 on
the left. Failure joins the two blocks and returns to the saved scan.
A failed divisibility test strictly advances the instruction index.
These three facts exclude infinite runs starting inside an instruction.
-/
namespace Stability.Counter
open Exchange Stack

variable {N : ℕ} {P : Program N} {m u M : ℕ} {l r : Tape} {i : Fin N}

/-- The sum of the two known prefixes cannot exceed the ceiling.
There is slack whenever the right prefix is nonempty. -/
theorem Live.inc_size {u m : ℕ} {l r : Tape} (h : Live P (.inc i,z u l,z m r)) (hp : Halts P) (hc : Ceiling P M) :
    u+m ≤ M ∧ (0 < m → u+m < M) ∧ 0 < M := by
  rcases h.inc with ⟨v,hv⟩|⟨w,hw⟩
  · have hm := prefix_le (m := m) (x := r) (n := 0) (y := v) (by rw [bar,z_zero];exact hv)
    rw [hv] at h
    have hh := (h.to (jump P i _ _)).exec_le hc
    omega
  obtain ⟨v,rfl⟩ := remaining hw
  rw [hw] at h
  have ha := h.to (group P i _ _)
  rw [z_add] at ha
  obtain ⟨k,hk,y,hy⟩ := ha.traverse hp
  change Live P (.check i,one y,z k (one (z (m-den P i) v))) at hy
  have hb := hy.check_lt hc
  obtain ⟨b,y',he⟩ := hy.check
  rw [he] at hy
  have hr := hy.to (grow P i b y' _)
  rw [nil_z] at hr
  have hd := Live.traverse_bar (m := k+1) (r := z (m-den P i) v) hr hp
  have hs : den P i + u ≤ k+1 := by unfold den;omega
  cases b
  · have hn := hd.to (success P i _ _)
    rw [nil_z] at hn
    have hh := Live.inc_size hn hp hc
    omega
  · have hn := hd.to (failure P _ _)
    rw [nil_z] at hn
    obtain ⟨j,hj,a,ha⟩ := hn.traverse hp
    rw [z_add] at ha
    change Live P (.done,_,_) at ha
    have hh := ha.done_lt hc
    omega
termination_by M-u
decreasing_by omega

theorem Live.inc_lt (h : Live P (.inc i,l,z m r)) (hp : Halts P) (hc : Ceiling P M) : m < M := by
  have hh := Live.inc_size (i := i) (u := 0) (m := m) (l := l) (r := r) (by rw [z_zero]; exact h) hp hc
  omega

theorem Live.good_lt (h : Live P (.good i,l,z m r)) (hp : Halts P) (hc : Ceiling P M) :
    m < M := by
  obtain ⟨v,rfl⟩ := h.good
  have hx := h.to (success P i v _)
  rw [nil_z] at hx
  have hs := Live.inc_size (i := i) (u := m+1) (l := r) (m := 0) (r := v) (by rw [z_zero]; exact hx) hp hc
  omega

theorem Live.exec_some_lt {i : Fin N} {m : ℕ} {l r : Tape} (h : Live P (.exec (some i),l,z m r))
    (hp : Halts P) (hc : Ceiling P M) : m < M := by
  obtain ⟨j,v,w,he,rfl,hw⟩ := h.exec
  obtain rfl := Option.some.inj he
  rw [hw] at h
  have hx := h.to (enter P i v w)
  rw [← hw] at hx
  obtain ⟨k,hk,a,ha⟩ := hx.traverse hp
  rw [Tag.finish] at ha
  split at ha
  · exact hk.trans_lt (ha.inc_lt hp hc)
  have hh := Live.traverse_bar (m := k) (r := v) ha hp
  rw [Tag.finish,pc] at hh
  split at hh
  · exact hk.trans_lt (Live.exec_some_lt hh hp hc)
  exact hh.not_stop.elim
termination_by N-i.val
decreasing_by omega

theorem Live.exec_lt {q : PC N} (h : Live P (.exec q,l,z m r)) (hp : Halts P)
    (hc : Ceiling P M) : m < M := by
  cases q
  · exact h.not_stop.elim
  · exact h.exec_some_lt hp hc

theorem Live.back_lt (h : Live P (.scan (.back i),l,z m r)) (hp : Halts P)
    (hc : Ceiling P M) : m < M := by
  obtain ⟨k,hk,v,hv⟩ := h.traverse hp
  rw [Tag.finish] at hv
  exact hk.trans_lt (hv.exec_lt hp hc)

theorem Live.scan_lt {t : Tag N} (h : Live P (.scan t,l,z m r)) (hp : Halts P)
    (hc : Ceiling P M) : m < M := by
  obtain ⟨k,hk,v,hv⟩ := h.traverse hp
  apply hk.trans_lt
  cases t <;> rw [Tag.finish] at hv
  · split at hv
    · exact hv.inc_lt hp hc
    · exact hv.back_lt hp hc
  · exact hv.exec_lt hp hc
  · exact hv.check_lt hc
  · exact hv.good_lt hp hc
  · exact hv.fail_lt hp hc
  · exact hv.done_lt hc

theorem zero_ceiling (hp : Halts P) : Ceiling P 0 := by
  obtain ⟨n,hn⟩ := hp
  have h : Halts P := ⟨n,hn⟩
  suffices ∀ k, Ceiling P k → Ceiling P 0 from this _ (ceiling hn)
  intro k
  induction k with
  | zero => exact id
  | succ k ih =>
    intro hc
    exact ih (fun _ _ _ _ ht => Nat.le_of_lt_succ (ht.scan_lt h hc))

theorem Live.basic_pos {s : State N} (h : Live P (s,l,r)) (hp : Halts P)
    (hc : Ceiling P M) (hs : s ≠ .ask) : 0 < M := by
  have hh : Live P (s,l,z 0 r) := by rwa [z_zero]
  cases s
  · exact hh.exec_lt hp hc
  · exact hh.inc_lt hp hc
  · exact hh.check_lt hc
  · exact hh.good_lt hp hc
  · exact hh.fail_lt hp hc
  · contradiction
  · exact hh.done_lt hc
  · exact hh.scan_lt hp hc

theorem no_immortal (P : Program N) (hp : Halts P) : ¬Immortal (InfStep (table P)) := by
  intro hi
  obtain ⟨⟨s,l,r⟩,h⟩ := live_exists hi
  have hc := zero_ceiling hp
  by_cases hs : s = .ask
  · subst s
    obtain ⟨w,rfl⟩ := h.ask
    obtain ⟨b,u,rfl⟩ := tape_cases l
    cases b
    · obtain ⟨a,v,rfl⟩ := tape_cases u
      cases a
      · exact (Nat.lt_irrefl 0) ((h.to (query_two P w v)).basic_pos hp hc (by simp))
      · exact (Nat.lt_irrefl 0) ((h.to (query_one P w v)).basic_pos hp hc (by simp))
    exact (Nat.lt_irrefl 0) ((h.to (query_zero P w u)).basic_pos hp hc (by simp))
  exact (Nat.lt_irrefl 0) (h.basic_pos hp hc hs)

end Stability.Counter

