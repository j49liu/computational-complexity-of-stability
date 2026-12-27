import Stability.AppendixA.CounterRows

/-! # Reading printed tables as machines on finite ordinals

Every row is a possible initial state. A jump searches for the first row
with the target label. If several rows have that label they encode the
same abstract state and the same transition.
-/
namespace Stability.Counter.Print
open PortWalk PortWalk.Tape

variable (l : List Row)

def resolve (i : Fin l.length) (n : ℕ) : Fin l.length :=
  if h : (l.map Prod.fst).idxOf n < l.length then ⟨_,h⟩ else i

def readRow (a : Key (Fin l.length)) := l.get a.1

def decode : Machine (Fin l.length) where
  enabled a := (readRow l a).2.1
  move a := (readRow l a).2.2.1
  write a := if a.2 then (readRow l a).2.2.2.2.1 else (readRow l a).2.2.2.1
  target a := resolve l a.1
    (if a.2 then (readRow l a).2.2.2.2.2.2 else (readRow l a).2.2.2.2.2.1)

theorem resolve_correct {n : ℕ} (h : n ∈ l.map Prod.fst) (i : Fin l.length) :
    (l.get (resolve l i n)).1 = n := by
  have ht := List.idxOf_lt_length_of_mem h
  have he : (l.map Prod.fst).idxOf n < l.length := by simpa using ht
  rw [resolve,dite_eq_left he]
  have hq := List.getElem_idxOf ht
  rw [List.getElem_map] at hq
  exact hq

variable {Q : Type} {M : Machine Q} {f : Q → ℕ} {l}

def Same (l : List Row) (f : Q → ℕ) (x : Config (Fin l.length)) (y : Config Q) :=
  (l.get x.1).1 = f y.1 ∧ x.2 = y.2

theorem enabled_same
    (ht : ∀ q, M.enabled (q,false) = M.enabled (q,true) ∧ M.move (q,false) = M.move (q,true))
    {i : Fin l.length} {q : Q} (he : l.get i = printRow M f q) (a : Bool) :
    (decode l).enabled (i,a) = M.enabled (q,a) := by
  cases a <;> simp only [decode,readRow,he,printRow,(ht q).1]

theorem move_same
    (ht : ∀ q, M.enabled (q,false) = M.enabled (q,true) ∧ M.move (q,false) = M.move (q,true))
    {i : Fin l.length} {q : Q} (he : l.get i = printRow M f q) (a : Bool) :
    (decode l).move (i,a) = M.move (q,a) := by
  cases a <;> simp only [decode,readRow,he,printRow,(ht q).2]

theorem write_same {i : Fin l.length} {q : Q} (he : l.get i = printRow M f q) (a : Bool) :
    (decode l).write (i,a) = M.write (q,a) := by
  cases a <;> simp only [decode,readRow,he,printRow,Bool.false_eq_true,ite_false,ite_true]

theorem target_same
    (hr : ∀ r, r ∈ l ↔ ∃ q, printRow M f q = r)
    {i : Fin l.length} {q : Q} (he : l.get i = printRow M f q) (a : Bool) :
    (l.get ((decode l).target (i,a))).1 = f (M.target (q,a)) := by
  have hm : f (M.target (q,a)) ∈ l.map Prod.fst :=
    List.mem_map_of_mem (f := Prod.fst) ((hr _).mpr ⟨M.target (q,a),rfl⟩)
  have h := resolve_correct l hm i
  cases a <;> simpa only [decode,readRow,he,printRow,Bool.false_eq_true,ite_false,ite_true] using h

theorem same_step
    (hf : Function.Injective f)
    (ht : ∀ q, M.enabled (q,false) = M.enabled (q,true) ∧ M.move (q,false) = M.move (q,true))
    (hr : ∀ r, r ∈ l ↔ ∃ q, printRow M f q = r)
    {x : Config (Fin l.length)} {y : Config Q} (h : Same l f x y) :
    (decode l).enabled (key x) = M.enabled (key y) ∧
    Same l f ((decode l).applyRule (key x) x) (M.applyRule (key y) y) := by
  rcases x with ⟨i,b⟩
  rcases y with ⟨q,c⟩
  change (l.get i).1 = f q ∧ b = c at h
  obtain ⟨e,rfl⟩ := h
  obtain ⟨t,ht'⟩ := (hr _).mp (l.get_mem i)
  rw [← ht'] at e
  have : t = q := hf e
  subst t
  refine ⟨enabled_same ht ht'.symm _,target_same hr ht'.symm _,?_⟩
  simp only [Machine.applyRule,key,move_same ht ht'.symm,write_same ht'.symm]
  rfl

theorem Prints.infinite_iff (h : Prints l M) :
    (∃ x, Infinite (decode l).run x) ↔ ∃ y, Infinite M.run y := by
  obtain ⟨f,hf,ht,hr⟩ := h
  constructor
  · rintro ⟨⟨i,b⟩,hx⟩
    obtain ⟨q,he⟩ := (hr _).mp (l.get_mem i)
    refine ⟨(q,b),infinite_of_invariant
      (P := fun y => ∃ x, Same l f x y ∧ Infinite (decode l).run x)
      ?_ ⟨_,⟨congrArg Prod.fst he.symm,rfl⟩,hx⟩⟩
    rintro y ⟨x,hs,hi⟩
    obtain ⟨z,hz,hz'⟩ := hi.next
    obtain ⟨hen,rfl⟩ := (Machine.run_iff _ _ _).mp hz
    obtain ⟨hen',hs'⟩ := same_step hf ht hr hs
    exact ⟨_,(Machine.run_iff _ _ _).mpr ⟨hen'.symm.trans hen,rfl⟩,_,hs',hz'⟩
  · rintro ⟨⟨q,b⟩,hy⟩
    obtain ⟨i,he⟩ := List.mem_iff_get.mp ((hr _).mpr ⟨q,rfl⟩)
    refine ⟨(i,b),infinite_of_invariant
      (P := fun x => ∃ y, Same l f x y ∧ Infinite M.run y)
      ?_ ⟨(q,b),⟨congrArg Prod.fst he,rfl⟩,hy⟩⟩
    rintro x ⟨y,hs,hi⟩
    obtain ⟨z,hz,hz'⟩ := hi.next
    obtain ⟨hen,rfl⟩ := (Machine.run_iff _ _ _).mp hz
    obtain ⟨hen',hs'⟩ := same_step hf ht hr hs
    exact ⟨_,(Machine.run_iff _ _ _).mpr ⟨hen'.trans hen,rfl⟩,_,hs',hz'⟩

end Stability.Counter.Print
