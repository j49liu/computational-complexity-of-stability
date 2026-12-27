import Stability.AppendixA.CounterPacked

/-! # Exact simulation by the packed record update

Inputs with an incompatible port, displacement, or dummy exit are
rejected. Whenever the update succeeds it agrees with the ordered
port walk on every infinite tape sharing the same three cells.
-/
namespace Stability.Counter.Print.Ordered
open PortWalk PortWalk.Tape

variable {N : ℕ} (M : Machine (Fin N))

def output (y : Cfg N) (j : ℕ) : Record N :=
  let z := entry M (view y) j
  (Machine.packed y z.2.1,z.2)

theorem output_range (y : Cfg N) (j : ℕ) :
    -1 ≤ (output M y j).2.1 ∧ (output M y j).2.1 ≤ 1 :=
  M.arrival_bounds _ _

theorem retreat_output {x : Cfg N} {r : Rule N} (hr : M.Incoming (view x) r) :
    retreat M (view x) r = output M (M.undo r x) 0 := by
  have hd : M.arrival (view (M.undo r x)) none = -delta (M.move r) := by
    rw [Machine.arrival,Machine.scanned_view,Machine.key_undo,ite_eq_left hr.1]
  unfold output
  simp only [entry,label,hd]
  refine Prod.ext (Prod.ext rfl (funext fun k => ?_)) rfl
  simp only [retreat,Machine.packed,Machine.undo,view]
  by_cases he : -delta k = -delta (M.move r)
  · rw [ite_eq_left he,ite_eq_left (by omega)]
  rw [ite_eq_right he,ite_eq_right (by omega)]
  exact congrArg x.2 (show -delta k = -delta k - -delta (M.move r) - delta (M.move r) by ring)

theorem label_index {x y : Cfg N} (h : M.run x = some y) :
    label M (view y) (index M x + 1) = some (key x) := by
  have hi := (next_spec M x y h).1
  rw [index_eq _ h] at hi ⊢
  rw [label,List.getElem?_eq_getElem hi,List.getElem_idxOf hi]

theorem advance_output {x y : Cfg N} (h : M.run x = some y) :
    advance M (view x) = output M y (index M x + 1) := by
  have he := label_index M h
  unfold output
  simp only [entry,he,Machine.arrival]
  obtain ⟨_,rfl⟩ := (M.run_iff _ _).mp h
  simp only [advance,Machine.scanned_view,Machine.packed,Machine.applyRule,sub_add_cancel]
  rfl

theorem valid_step {x y : Cfg N} {i j : ℕ} (h : (ports M).step (x,i) = some (y,j)) :
    i ≤ (incoming M (view x)).length := by
  by_contra! ht
  simp [Ports.step,ports,ht.not_gt,ht.ne'] at h

theorem valid_arrival {x y : Cfg N} {i j : ℕ} (h : (ports M).step (x,i) = some (y,j)) :
    j ≤ (incoming M (view y)).length := by
  rcases (valid_step M h).eq_or_lt with rfl | hi
  · cases e : M.run x with
    | none => simp [Ports.step,ports,e] at h
    | some u =>
      change (ports M).step (x,(ports M).degree x) = _ at h
      rw [(ports M).step_up x u e] at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact (next_spec M _ _ e).1
  rw [(ports M).step_down x i hi] at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact Nat.zero_le _

theorem depart_iff (x : Cfg N) (i : ℕ) (z : Record N) :
    depart M (view x) i = some z ↔
      ∃ y j, (ports M).step (x,i) = some (y,j) ∧ z = output M y j := by
  by_cases hi : i < (incoming M (view x)).length
  · have hm := (mem_incoming M (view x) _).mp (List.getElem_mem hi)
    rw [depart,dite_eq_left hi,retreat_output M hm]
    simp only [(ports M).step_down x i hi,Option.some.injEq,Prod.mk.injEq]
    constructor
    · rintro rfl
      exact ⟨_,_,⟨rfl,rfl⟩,by simp [ports,previous,hi]⟩
    · rintro ⟨_,_,⟨rfl,rfl⟩,rfl⟩
      simp [ports,previous,hi]
  rw [depart,dite_eq_right hi,Machine.scanned_view]
  by_cases he : i = (incoming M (view x)).length
  · subst i
    by_cases ha : M.enabled (key x) = true
    · have h : M.run x = some (M.applyRule (key x) x) :=
        (M.run_iff _ _).mpr ⟨ha,rfl⟩
      rw [ite_eq_left ⟨rfl,ha⟩,advance_output M h]
      change _ ↔ ∃ y j, (ports M).step (x,(ports M).degree x) = some (y,j) ∧ _
      simp only [(ports M).step_up _ _ h,Option.some.injEq,Prod.mk.injEq]
      constructor
      · rintro rfl
        exact ⟨_,_,⟨rfl,rfl⟩,rfl⟩
      · rintro ⟨_,_,⟨rfl,rfl⟩,rfl⟩
        rfl
    simp [ha,Ports.step,ports,Machine.run]
  simp [hi,he,Ports.step,ports]

theorem update_iff (x : Cfg N) (d : ℤ) (l : Option (Rule N)) (z : Record N) :
    update M (view x,d,l) = some z ↔
      ∃ i y j, (view x,d,l) = entry M (view x) i ∧
        (ports M).step (x,i) = some (y,j) ∧ z = output M y j := by
  constructor
  · intro h
    unfold update at h
    cases e : parse M (view x,d,l) with
    | none => simp [e] at h
    | some i =>
      rw [e] at h
      obtain ⟨y,j,hj,he⟩ := (depart_iff M x i z).mp h
      exact ⟨_,_,_,((parse_iff _ _ _).mp e).2,hj,he⟩
  rintro ⟨i,y,j,e,hj,he⟩
  rw [e,update_entry M _ _ (valid_step M hj)]
  exact (depart_iff _ _ _ _).mpr ⟨_,_,hj,he⟩

theorem update_step {x y : Cfg N} {i j : ℕ} (h : (ports M).step (x,i) = some (y,j)) :
    update M (entry M (view x) i) = some (output M y j) := by
  rw [update_entry _ _ _ (valid_step M h)]
  exact (depart_iff _ _ _ _).mpr ⟨_,_,h,rfl⟩

theorem recover_step {x y : Cfg N} {i j : ℕ} (h : (ports M).step (x,i) = some (y,j)) :
    restore M (output M y j) = entry M (view x) i :=
  restore_update M (update_step M h)

end Stability.Counter.Print.Ordered
