import Stability.AppendixA.CounterRecords

/-! # A single packed update algorithm for all table sizes

The tests check the state, arrival displacement, and port name.
Searching past the final predecessor rejects a missing rule.
-/
namespace Stability.Counter.Print.Ordered
open PortWalk PortWalk.Tape

def replace (w : Header) (j : Fin 3) (b : Bool) : Cells :=
  fun k => if k = j then b else w.2 k

def rawRetreat (l : Table) (w : Header) (r : ℕ) : Data :=
  let d := (row l r).2.2.2
  ((r/2,replace w d (letter r)),-delta d,0)

def rawAdvance (l : Table) (w : Header) : Data :=
  let t := row l (scanned w)
  ((t.2.1,replace w 1 t.2.2.1),delta t.2.2.2,scanned w+1)

def rawDepart (l : Table) (w : Header) (i : ℕ) : Option Data :=
  let s := predList l w
  if i < s.length then some (rawRetreat l w (s.getD i 0))
  else if i = s.length ∧ (row l (scanned w)).1 then some (rawAdvance l w)
  else none

def forward (l : Table) (z : Data) : Option Data :=
  if 2*z.1.1 < l.length ∧ direction l z.1 z.2.2 = z.2.1 then
    rawDepart l z.1 (position l z.1 z.2.2) else none

variable {N : ℕ} (M : Machine (Fin N))

theorem retreat_eq (w : Frame N) (r : Rule N) :
    rawRetreat (matrix M) (headCode w) (number r) = code (retreat M w r) := by
  rw [rawRetreat,row_eq,source_eq,letter_eq]
  have he : replace (headCode w) (M.move r) r.2 =
      fun k => if -delta k = -delta (M.move r) then r.2 else w.2 k := by
    funext k
    have h : -delta k = -delta (M.move r) ↔ k = M.move r :=
      ⟨fun e => by simpa [slot_eq] using congrArg slot e,by rintro rfl;rfl⟩
    simp only [replace,h,headCode]
  simp only [transition,Prod.mk.eta,he]
  rfl

theorem advance_eq (w : Frame N) :
    rawAdvance (matrix M) (headCode w) = code (advance M w) := by
  rw [rawAdvance,scan_eq,row_eq]
  have he (b : Bool) : replace (headCode w) 1 b =
      fun k => if -delta k = 0 then b else w.2 k := by
    funext k
    fin_cases k <;> simp [replace,headCode,delta]
  simp only [transition,Prod.mk.eta,he]
  rfl

theorem depart_eq (w : Frame N) (i : ℕ) :
    rawDepart (matrix M) (headCode w) i = (depart M w i).map code := by
  simp only [rawDepart,pred_eq,List.length_map,scan_eq,row_eq,transition]
  by_cases hi : i < (incoming M w).length
  · rw [ite_eq_left hi,List.getD_eq_getElem?_getD,List.getElem?_map,
      List.getElem?_eq_getElem hi,depart,dite_eq_left hi]
    exact congrArg some (retreat_eq M w (incoming M w)[i])
  rw [ite_eq_right hi,depart,dite_eq_right hi]
  split <;> simp [*,advance_eq]

theorem forward_entry (w : Frame N) (i : ℕ) (hi : i ≤ (incoming M w).length) :
    forward (matrix M) (code (entry M w i)) = (depart M w i).map code := by
  have hs : 2*(headCode w).1 < (matrix M).length := by
    rw [matrix_length]
    exact Nat.mul_lt_mul_of_pos_left w.1.isLt (by decide)
  simp only [forward,code,entry,hs,direction_eq,position_eq _ _ _ hi,and_self,ite_true]
  exact depart_eq _ _ _

theorem forward_step {x y : Cfg N} {i j : ℕ} (h : (ports M).step (x,i) = some (y,j)) :
    forward (matrix M) (code (entry M (view x) i)) = some (code (output M y j)) := by
  rw [forward_entry _ _ _ (valid_step M h),(depart_iff _ _ _ _).mpr ⟨_,_,h,rfl⟩]
  rfl

theorem rawDepart_bound {l : Table} {w : Header} {i : ℕ} {z : Data}
    (h : rawDepart l w i = some z) : i ≤ (predList l w).length := by
  by_contra! hi
  simp [rawDepart,hi.not_gt,hi.ne'] at h

theorem rank_exists (w : Frame N) (a : ℕ)
    (h : position (matrix M) (headCode w) a ≤ (incoming M w).length) :
    ∃ i, i ≤ (incoming M w).length ∧ name (label M w i) = a := by
  cases a with
  | zero => exact ⟨0,Nat.zero_le _,rfl⟩
  | succ a =>
    rw [position,ite_eq_right (by omega),Nat.add_sub_cancel,pred_eq] at h
    have hm : a ∈ (incoming M w).map number := by
      apply List.idxOf_lt_length_iff.mp
      rw [List.length_map]
      exact h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
    have ht := List.idxOf_lt_length_of_mem hr
    exact ⟨_,ht,by rw [label,List.getElem?_idxOf hr];rfl⟩

theorem forward_valid {x y : Data} (h : forward (matrix M) x = some y) :
    ∃ w i, i ≤ (incoming M w).length ∧ x = code (entry M w i) := by
  rcases x with ⟨⟨q,b⟩,d,a⟩
  unfold forward at h
  split at h
  next e =>
    have hq : q < N := by
      have hs : 2*q < (matrix M).length := e.1
      rw [matrix_length] at hs
      omega
    let w : Frame N := (⟨q,hq⟩,b)
    have ht : position (matrix M) (headCode w) a ≤ (predList (matrix M) (headCode w)).length :=
      rawDepart_bound h
    rw [pred_eq,List.length_map] at ht
    obtain ⟨i,hi,he⟩ := rank_exists M w a ht
    have hd : direction (matrix M) (headCode w) a = d := e.2
    rw [← he,direction_eq] at hd
    refine ⟨w,i,hi,?_⟩
    simp only [code,entry,he,hd]
    rfl
  contradiction

theorem forward_sound {x y : Data} (h : forward (matrix M) x = some y) :
    ∃ u v : Record N, x = code u ∧ y = code v ∧ update M u = some v := by
  obtain ⟨w,i,hi,rfl⟩ := forward_valid M h
  rw [forward_entry M w i hi] at h
  obtain ⟨v,he,hy⟩ := Option.map_eq_some_iff.mp h
  exact ⟨_,v,rfl,hy.symm,by rw [update_entry M w i hi,he]⟩

theorem forward_injective {x x' y : Data}
    (h : forward (matrix M) x = some y) (h' : forward (matrix M) x' = some y) :
    x = x' := by
  obtain ⟨u,v,rfl,rfl,hu⟩ := forward_sound M h
  obtain ⟨u',v',rfl,he,hu'⟩ := forward_sound M h'
  obtain rfl := code_inj he
  exact congrArg code (update_injective M hu hu')

end Stability.Counter.Print.Ordered
