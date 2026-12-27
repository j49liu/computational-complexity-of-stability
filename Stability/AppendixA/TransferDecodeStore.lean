import Stability.AppendixA.TransferDecodeRun

/-! # Exact simulation on a finite window

A compiled base-to-base path from a typed store is equivalent to a
logical path with the same scan time in which every individual track
has a spare cell. The condition only concerns the chosen path. There
is no determinism requirement on the graph. -/
namespace Stability.Transfer

variable {Q I A H : Type}

def Fits (m : ℕ) (x : Logical.Mem I A H) := ∀ i, (tracks x i).length < m

def ticks : Logical.Cmd I A H → Logical.Mem I A H → Logical.Mem I A H → ℕ
  | .idle, _, _ => 1
  | .push i _, x, _ => 2*(x.1 i).length + 6
  | .pop i _, _, y => 2*(y.1 i).length + 6
  | .record _, x, _ => 2*x.2.length + 6
  | .erase _, _, y => 2*y.2.length + 6

variable {x y : Logical.Mem I A H} {l r : Tail I A H} {m n : ℕ} {c : Logical.Cmd I A H}

theorem contents_store (h : Fits m x) (l r : Tail I A H) :
    contents (store x m l r) = tracks x :=
  contents_frame (tracks x) h l r

theorem duration_store (c : Logical.Cmd I A H) (hx : Fits m x) (hy : Fits m y)
    (l r : Tail I A H) :
    duration (encode c) (store x m l r) (store y m l r) = ticks c x y := by
  cases c <;> simp [encode,duration,ticks,contents_store hx,contents_store hy,tracks]

variable [DecidableEq I]

theorem Physical.stored {v : Media I A H} (h : Physical (encode c) (store x m l r) v)
    (hx : Fits m x) : ∃ y, Logical.Acts c x y ∧ Fits m y ∧ v = store y m l r := by
  have hf : Faithful (contents (I := Option I) (A := A ⊕ H)) := fun _ _ _ _ h => h.contents
  obtain ⟨hv,hw⟩ := h.preserves hx
  have ha := hf.acts h
  rw [contents_store hx,project_tracks] at ha
  let y := project (contents v)
  have he : tracks y = contents v := by
    change Logical.Acts c x y at ha
    cases c with
    | idle =>
      change v = store x m l r at h
      rw [show y = x from ha,h,contents_store hx]
    | push i a =>
      have hp := Physical.push (i:=some i) (a:=Sum.inl a) h
      rw [contents_store hx] at hp
      rw [show y = _ from ha,tracks_put,hp]
    | record a =>
      have hp := Physical.push (i:=none) (a:=Sum.inr a) h
      rw [contents_store hx] at hp
      rw [show y = _ from ha,tracks_rec,hp]
    | pop i a =>
      have hp := Physical.pop (i:=some i) (a:=Sum.inl a) h
      rw [contents_store hx,show x = _ from ha,tracks_put] at hp
      exact (Logical.put_inj hp).2
    | erase a =>
      have hp := Physical.pop (i:=none) (a:=Sum.inr a) h
      rw [contents_store hx,show x = _ from ha,tracks_rec] at hp
      exact (Logical.put_inj hp).2
  exact ⟨y,ha,by unfold Fits; rw [he]; exact hw,by rw [store,he]; exact hv⟩

theorem stored_step (h : Logical.Acts c x y) (hx : Fits m x) (hy : Fits m y)
    (l r : Tail I A H) :
    Physical (encode c) (store x m l r) (store y m l r) := by
  have write {u v : Logical.Mem I A H} {i : Option I} {a : A ⊕ H}
      (hv : Fits m v) (he : tracks v = Logical.put (tracks u) i a) :
      Writes i a (store u m l r) (store v m l r) := by
    have hs := hv i
    rw [he,Logical.put_at,List.length_cons] at hs
    unfold store
    rw [he]
    exact writes_frame _ _ _ hs l r
  cases c <;> simp only [Logical.Acts] at h
  · subst y; exact rfl
  · subst y; exact write hy (tracks_put x _ _)
  · subst x; exact write hx (tracks_put y _ _)
  · subst y; exact write hy (tracks_rec x _)
  · subst x; exact write hx (tracks_rec y _)

inductive Timed (g : Logical.Graph Q I A H) (m : ℕ) :
    ℕ → Q → Logical.Mem I A H → Q → Logical.Mem I A H → Prop
  | nil {q x} (h : Fits m x) : Timed g m 0 q x q x
  | cons {n q c u t x y z} (h : Fits m x) (e : g q c u) (a : Logical.Acts c x y)
      (tail : Timed g m n u y t z) : Timed g m (n + ticks c x y) q x t z

variable {g : Logical.Graph Q I A H} {q t : Q}

theorem Timed.source (h : Timed g m n q x t y) : Fits m x := by
  cases h <;> assumption

theorem Timed.run (h : Timed g m n q x t y) (l r : Tail I A H) :
    Run (compile g) n (.base q) (store x m l r) (.base t) (store y m l r) := by
  induction h with
  | nil => exact .nil
  | cons hx e a tail ih =>
    rw [← duration_store _ hx tail.source l r]
    exact ((stored_step a hx tail.source l r).run ⟨_,e,rfl⟩).append ih

theorem store_iff {v : Media I A H} (hx : Fits m x) :
    Run (compile g) n (.base q) (store x m l r) (.base t) v ↔
      ∃ y, v = store y m l r ∧ Timed g m n q x t y := by
  refine ⟨?_,fun ⟨_,hv,h⟩ => hv.symm ▸ h.run l r⟩
  intro h
  induction n using Nat.strong_induction_on generalizing q x with
  | h n ih =>
    rcases h.invert_time with ⟨rfl,hv,rfl⟩ | ⟨u,_,z,k,i,rfl,⟨c,e,rfl⟩,hi,hk⟩
    · exact ⟨_,hv.symm,.nil hx⟩
    obtain ⟨y,ha,hy,rfl⟩ := hi.physical.stored hx
    obtain ⟨w,hw,ht⟩ := ih k (Nat.lt_add_of_pos_right hi.positive) hy hk
    rw [← hi.time_eq,duration_store c hx hy]
    exact ⟨w,hw,.cons hx e ha ht⟩


omit [DecidableEq I] in
theorem Fits.mono {k : ℕ} (hx : Fits m x) (h : m ≤ k) : Fits k x :=
  fun i => (hx i).trans_le h

theorem Fits.put {i : Option I} {a : A ⊕ H} (hx : Fits m x)
    (he : tracks y = Logical.put (tracks x) i a) : Fits (m+1) y := by
  intro j
  rw [he]
  by_cases hj : j = i
  · subst j; simpa using hx i
  rw [Logical.put_away _ hj]
  exact (hx j).trans (Nat.lt_succ_self _)

theorem Fits.remove {i : Option I} {a : A ⊕ H} (hx : Fits m x)
    (he : tracks x = Logical.put (tracks y) i a) : Fits m y := by
  intro j
  have hs := hx j
  rw [he] at hs
  by_cases hj : j = i
  · subst j; rw [Logical.put_at,List.length_cons] at hs; omega
  rwa [Logical.put_away _ hj] at hs

theorem Fits.next (hx : Fits m x) (h : Logical.Acts c x y) : Fits (m+1) y := by
  cases c <;> simp only [Logical.Acts] at h
  · subst y; exact hx.mono (Nat.le_succ _)
  · subst y; exact hx.put (tracks_put x _ _)
  · subst x; exact (hx.remove (tracks_put y _ _)).mono (Nat.le_succ _)
  · subst y; exact hx.put (tracks_rec x _)
  · subst x; exact (hx.remove (tracks_rec y _)).mono (Nat.le_succ _)

theorem ticks_bounds (h : Logical.Acts c x y) (hx : Fits m x) (hy : Fits m y) :
    0 < ticks c x y ∧ ticks c x y ≤ 2*m+2 := by
  cases c <;> simp only [Logical.Acts] at h <;> simp only [ticks]
  · omega
  · rename_i i a
    have hh := hy (some i)
    simp only [h,tracks,Logical.put_at,List.length_map,List.length_cons] at hh
    omega
  · rename_i i a
    have hh := hx (some i)
    simp only [h,tracks,Logical.put_at,List.length_map,List.length_cons] at hh
    omega
  · have hh := hy none
    simp only [h,tracks,List.length_map,List.length_cons] at hh
    omega
  · have hh := hx none
    simp only [h,tracks,List.length_map,List.length_cons] at hh
    omega

theorem Timed.summary (h : Timed g m n q x t y) :
    Fits m y ∧ ∃ j ≤ n, n ≤ j*(2*m+2) ∧ Logical.Run g j q x t y := by
  induction h with
  | nil hx => exact ⟨hx,0,le_rfl,by simp,.nil⟩
  | cons hx e a tail ih =>
    obtain ⟨hy,j,hj,hb,hr⟩ := ih
    obtain ⟨h₁,h₂⟩ := ticks_bounds a hx tail.source
    exact ⟨hy,j+1,by omega,by rw [Nat.succ_mul]; omega,.cons e a hr⟩

/-- One running time works for all sufficiently wide windows and all
outside streams. It depends only on the chosen logical path. -/
theorem lift_path {j : ℕ} (h : Logical.Run g j q x t y) (hx : Fits m x) :
    ∃ n, j ≤ n ∧ n ≤ j*(2*(m+j)+2) ∧
      ∀ k ≥ m+j, Timed g k n q x t y := by
  induction h generalizing m with
  | nil => exact ⟨0,le_rfl,by simp,fun _ hk => .nil (hx.mono hk)⟩
  | @cons q c r x z j t y e a _ ih =>
    have hz := hx.next a
    obtain ⟨n,h₁,h₂,ht⟩ := ih hz
    obtain ⟨ha,hb⟩ := ticks_bounds a (hx.mono (Nat.le_succ m)) hz
    refine ⟨n + ticks c x z,by omega,?_,fun k hk =>
      .cons (hx.mono (by omega)) e a (ht k (by omega))⟩
    rw [Nat.succ_mul]
    rw [show m + 1 + j = m + (j+1) by omega] at h₂
    exact Nat.add_le_add h₂ (by omega)

theorem simulation_uniform {j : ℕ} (h : Logical.Run g j q x t y) (hx : Fits m x) :
    ∃ n, j ≤ n ∧ n ≤ j*(2*(m+j)+2) ∧
      ∀ k ≥ m+j, ∀ l r, Run (compile g) n (.base q) (store x k l r) (.base t) (store y k l r) := by
  obtain ⟨n,hj,hb,ht⟩ := lift_path h hx
  exact ⟨n,hj,hb,fun k hk => (ht k hk).run⟩

end Stability.Transfer
