import Stability.AppendixA.CounterLive

/-! # The upper limit on scans in an immortal computation

If the initial counter machine halts at counter C, a query on any
block of C+1 zeros reaches the terminal instruction. Consequently a
live scan sees a delimiter within the first width+C+1 cells. This gives
a single ceiling for all live scans, regardless of the starting state.
-/
namespace Stability.Counter
open Exchange Stack

variable {N : ℕ} {P : Program N} {n m M : ℕ} {l r : Tape} {t : Tag N}

theorem query_stop (hn : (run P n).1 = none)
    (h : Live P (.ask,z ((run P n).2+1) r,l)) : False := by
  obtain ⟨u,rfl⟩ := h.ask
  have hp := positive P n
  have hq := query_two P u (z ((run P n).2-1) r)
  rw [nil_z,nil_z, Nat.sub_add_cancel (show 1 ≤ (run P n).2 from hp)] at hq
  have he := run_reach (ready_at P Tape n) n le_rfl u r
  rw [hn,bar,z_succ,z_zero] at he
  exact (h.to (hq.trans he)).not_stop

theorem not_far (hn : (run P n).1 = none)
    (h : Live P (.scan t,l,z (width N+((run P n).2+1)) r)) : False := by
  rw [← z_add] at h
  exact query_stop hn (h.to (save P t _ _))

theorem Live.read_block (h : Live P (.scan t,l,r)) (hp : Halts P) :
    ∃ k : ℕ, ∃ v, r = bar k v ∧ Live P (t.finish P k,one v,z k l) := by
  obtain ⟨n,hn⟩ := hp
  rcases split_tape (width N+((run P n).2+1)) r with ⟨k,hk,v,rfl⟩|⟨v,rfl⟩
  · refine ⟨k,v,rfl,h.to (scan_eval ?_ t k hk l v)⟩
    exact fun i hi => answer P Tape i ⟨n,Nat.le_of_lt_succ hi⟩
  exact (not_far hn h).elim

theorem Live.traverse (h : Live P (.scan t,l,z m r)) (hp : Halts P) :
    ∃ k ≥ m, ∃ v, Live P (t.finish P k,one v,z k l) := by
  obtain ⟨k,v,he,hv⟩ := h.read_block hp
  exact ⟨k,prefix_le he,v,hv⟩

theorem Live.traverse_bar (h : Live P (.scan t,l,bar m r)) (hp : Halts P) :
    Live P (t.finish P m,one r,z m l) := by
  obtain ⟨n,hn⟩ := hp
  by_cases hm : m < width N+((run P n).2+1)
  · exact h.to (scan_eval (fun i hi => answer P Tape i ⟨n,Nat.le_of_lt_succ hi⟩) t m hm l r)
  have hh := Nat.le_of_not_gt hm
  rw [bar,← Nat.add_sub_of_le hh,← z_add] at h
  exact (not_far hn h).elim

def Ceiling (P : Program N) (M : ℕ) :=
  ∀ ⦃t : Tag N⦄ ⦃l r : Tape⦄ ⦃m : ℕ⦄, Live P (.scan t,l,z m r) → m ≤ M

theorem ceiling (hn : (run P n).1 = none) :
    Ceiling P (width N+(run P n).2) := by
  intro t l r m h
  by_contra! hb
  have hh : width N+((run P n).2+1) ≤ m := by omega
  rw [← Nat.add_sub_of_le hh,← z_add] at h
  exact not_far hn h

theorem Live.exec_le {q : PC N} (h : Live P (.exec q,l,z m r)) (hc : Ceiling P M) :
    m ≤ M ∧ 0 < M := by
  obtain ⟨i,v,w,rfl,rfl,he⟩ := h.exec
  rw [he] at h
  have ht := h.to (enter P i v w)
  constructor
  · rw [← he] at ht
    exact hc ht
  · exact hc (m := 1) ht

theorem Live.done_lt (h : Live P (.done,l,z m r)) (hc : Ceiling P M) : m < M := by
  obtain ⟨t,v,rfl⟩ := h.done
  have hr := h.to (restore P t _ _)
  rw [z_add] at hr
  have hh := hc hr
  have := t.legal P
  omega

theorem Live.check_lt {i : Fin N} (h : Live P (.check i,l,z m r)) (hc : Ceiling P M) :
    m < M := by
  obtain ⟨b,v,rfl⟩ := h.check
  have hh := h.to (grow P i b v _)
  rw [nil_z] at hh
  exact hc hh

theorem Live.fail_lt (h : Live P (.fail,l,z m r)) (hp : Halts P) (hc : Ceiling P M) :
    m < M := by
  obtain ⟨v,rfl⟩ := h.fail
  have hh := h.to (failure P _ _)
  obtain ⟨k,u,_,he⟩ := hh.read_block hp
  rw [nil_z, z_add] at he
  change Live P (.done,_,_) at he
  have hm := he.done_lt hc
  omega

theorem remaining {d : ℕ} (h : z m r = z d l) : ∃ u, l = z (m-d) u := by
  induction d generalizing m l r with
  | zero => exact ⟨r,by simpa using h.symm⟩
  | succ d ih =>
    cases m with
    | zero => exact ⟨l,by simp⟩
    | succ m =>
      rw [z_succ,z_succ] at h
      simpa using ih (Separated.inj h).2

end Stability.Counter

