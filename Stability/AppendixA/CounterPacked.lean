import Stability.AppendixA.CounterOrdered

/-! # The partial injection on packed three-cell records

An input holds a window centered on the current head, its arrival
displacement and a port name. The output stores the updated three
letters in the old absolute positions. A port name is either the
outgoing port or the name of the incoming rule.
-/

namespace Stability.Counter.Print.Ordered
open PortWalk PortWalk.Tape

abbrev Record (N : ℕ) := Frame N × ℤ × Option (Rule N)

variable {N : ℕ} (M : Machine (Fin N))

def label (w : Frame N) : ℕ → Option (Rule N)
  | 0 => none
  | i+1 => (incoming M w)[i]?

def rank (w : Frame N) : Option (Rule N) → Option ℕ
  | none => some 0
  | some r =>
    if r ∈ incoming M w then some ((incoming M w).idxOf r + 1) else none

theorem rank_label (w : Frame N) (i : ℕ) (h : i ≤ (incoming M w).length) :
    rank M w (label M w i) = some i := by
  cases i with
  | zero => rfl
  | succ i =>
    have hi : i < (incoming M w).length := h
    rw [label,List.getElem?_eq_getElem hi,rank,ite_eq_left (List.getElem_mem hi),
      (unique M w).idxOf_getElem]

theorem label_rank (w : Frame N) (l : Option (Rule N)) (i : ℕ)
    (h : rank M w l = some i) : i ≤ (incoming M w).length ∧ label M w i = l := by
  cases l with
  | none =>
    rw [rank] at h
    cases h
    exact ⟨Nat.zero_le _,rfl⟩
  | some r =>
    rw [rank] at h
    split at h
    next hr =>
      cases h
      have hi := List.idxOf_lt_length_of_mem hr
      exact ⟨hi,by rw [label,List.getElem?_eq_getElem hi,List.getElem_idxOf hi]⟩
    contradiction

def entry (w : Frame N) (i : ℕ) : Record N :=
  (w,M.arrival w (label M w i),label M w i)

def parse (z : Record N) : Option ℕ :=
  if M.arrival z.1 z.2.2 = z.2.1 then rank M z.1 z.2.2 else none

theorem parse_iff (z : Record N) (i : ℕ) :
    parse M z = some i ↔ i ≤ (incoming M z.1).length ∧ z = entry M z.1 i := by
  rcases z with ⟨w,d,l⟩
  change (if M.arrival w l = d then rank M w l else none) = some i ↔
    i ≤ (incoming M w).length ∧ (w,d,l) = entry M w i
  constructor
  · intro h
    split at h
    next hd =>
      obtain ⟨hi,hl⟩ := label_rank M w l i h
      exact ⟨hi,by rw [entry,hl,hd]⟩
    contradiction
  · rintro ⟨hi,e⟩
    rw [entry] at e
    obtain ⟨_,rfl,rfl⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
    rw [ite_eq_left rfl,rank_label _ _ _ hi]

/-- Reversing a rule restores the bit at the new head. -/
def retreat (w : Frame N) (r : Rule N) : Record N :=
  let d := -delta (M.move r)
  ((r.1,fun k => if -delta k = d then r.2 else w.2 k),d,none)

/-- Applying a rule changes only the cell at the old head. -/
def advance (w : Frame N) : Record N :=
  let r := Machine.scanned w
  ((M.target r,fun k => if -delta k = 0 then M.write r else w.2 k),delta (M.move r),some r)

def depart (w : Frame N) (i : ℕ) : Option (Record N) :=
  if h : i < (incoming M w).length then some (retreat M w (incoming M w)[i])
  else if i = (incoming M w).length ∧ M.enabled (Machine.scanned w) then some (advance M w)
  else none

def update (z : Record N) : Option (Record N) :=
  (parse M z).bind (depart M z.1)

theorem update_entry (w : Frame N) (i : ℕ) (h : i ≤ (incoming M w).length) :
    update M (entry M w i) = depart M w i := by
  rw [update,(parse_iff _ _ _).mpr ⟨h,rfl⟩]
  rfl

def slot (d : ℤ) : Fin 3 := if d = 1 then 0 else if d = 0 then 1 else 2

theorem slot_eq (k : Fin 3) : slot (-delta k) = k := by
  fin_cases k <;> decide

def unturn (z : Record N) : Frame N × ℕ :=
  let w := z.1
  let d := z.2.1
  match z.2.2 with
  | none =>
    let r : Rule N := (w.1,w.2 (slot d))
    let v : Frame N := (M.target r,fun k => if -delta k = d then M.write r else w.2 k)
    (v,(incoming M v).idxOf r)
  | some r =>
    let v : Frame N := (r.1,fun k => if -delta k = 0 then r.2 else w.2 k)
    (v,(incoming M v).length)

theorem unturn_retreat {w : Frame N} {r : Rule N} (hr : M.Incoming w r) :
    unturn M (retreat M w r) = (w,(incoming M w).idxOf r) := by
  let d := -delta (M.move r)
  let u := (retreat M w r).1
  have e : (u.1,u.2 (slot d)) = r := by simp [u,retreat,d,slot_eq]
  have h : (M.target r,fun k => if -delta k = d then M.write r else u.2 k) = w := by
    refine Prod.ext hr.2.1 (funext fun k => ?_)
    change (if -delta k = d then M.write r else u.2 k) = w.2 k
    by_cases he : -delta k = d
    · have hk : k = M.move r := by
        have := congrArg slot he
        simpa [d,slot_eq] using this
      rw [ite_eq_left he,hk,hr.2.2]
    rw [ite_eq_right he]
    exact ite_eq_right he
  let f (s : Rule N) : Frame N :=
    (M.target s,fun k => if -delta k = d then M.write s else u.2 k)
  let g (s : Rule N) := (f s,(incoming M (f s)).idxOf s)
  change g (u.1,u.2 (slot d)) = _
  rw [e]
  exact congrArg (fun v => (v,(incoming M v).idxOf r)) h

theorem unturn_advance (w : Frame N) :
    unturn M (advance M w) = (w,(incoming M w).length) := by
  have he : ((Machine.scanned w).1,fun k => if -delta k = 0 then (Machine.scanned w).2
      else (advance M w).1.2 k) = w := by
    refine Prod.ext rfl (funext fun k => ?_)
    fin_cases k <;> simp [advance,Machine.scanned,delta]
  exact congrArg (fun v => (v,(incoming M v).length)) he

theorem unturn_depart {w : Frame N} {i : ℕ} {z : Record N}
    (h : depart M w i = some z) : unturn M z = (w,i) := by
  unfold depart at h
  split at h
  next hi =>
    cases h
    have hm := (mem_incoming M w _).mp (List.getElem_mem hi)
    rw [unturn_retreat _ hm,(unique M w).idxOf_getElem]
  split at h
  next hi =>
    cases h
    rw [unturn_advance,hi.1]
  contradiction

def restore (z : Record N) : Record N := entry M (unturn M z).1 (unturn M z).2

theorem restore_update {x y : Record N} (h : update M x = some y) :
    restore M y = x := by
  unfold update at h
  cases e : parse M x with
  | none => simp [e] at h
  | some i =>
    rw [e] at h
    rw [restore,unturn_depart M (w := x.1) (i := i) h]
    exact ((parse_iff _ _ _).mp e).2.symm

theorem update_injective {x x' y : Record N}
    (h : update M x = some y) (h' : update M x' = some y) : x = x' :=
  (restore_update M h).symm.trans (restore_update M h')

end Stability.Counter.Print.Ordered
