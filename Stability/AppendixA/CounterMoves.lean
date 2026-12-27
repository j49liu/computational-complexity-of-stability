import Stability.AppendixA.CounterTable

/-! # Elementary stack moves on finite words and on streams -/

namespace Stability.Counter
open Exchange Stack

variable {N : ℕ} {S : Type} [Stack S] (P : Program N)

theorem enter (i : Fin N) (l r : S) :
    Reach P (.exec (some i),one l,nilbit r) (.scan (.test i),one l,nilbit r) :=
  fire P (.enter i) l r

theorem jump (i : Fin N) (l r : S) :
    Reach P (.inc i,l,one r) (.exec (P i).1,one r,l) := by
  simpa [before,after,table,Stack.empty,one,bit] using fire P (.jump i) l r

theorem group (i : Fin N) (l r : S) :
    Reach P (.inc i,l,z (den P i) r) (.scan (.more i),one r,z (P i).2.val l) := by
  simpa [before,after,table,Stack.empty,one,bit,z] using fire P (.group i) l r

theorem grow (i : Fin N) (b : Bool) (l r : S) :
    Reach P (.check i,one (bit b l),r) (.scan (if b then .bad else .ok i),one l,nilbit r) := by
  rw [show one (bit b l) = ap [true,b] l from (Stack.assoc [true] [b] l).symm]
  simpa [before,after,table,Stack.empty,one,nilbit,bit] using fire P (.grow i b) l r

theorem success (i : Fin N) (l r : S) :
    Reach P (.good i,one l,r) (.inc i,nilbit r,l) := by
  simpa [before,after,table,Stack.empty,one,nilbit,bit] using fire P (.success i) l r

theorem failure (l r : S) :
    Reach P (.fail,one l,r) (.scan .exit,nilbit r,l) := by
  simpa [before,after,table,Stack.empty,one,nilbit,bit] using fire P .failure l r

theorem save (t : Tag N) (l r : S) :
    Reach P (.scan t,l,z (width N) r) (.ask,r,ap (memory t) l) := by
  simpa [before,after,table,Stack.empty,z] using fire P (.save t) l r

theorem short (t : Tag N) {m : ℕ} (hm : m < width N) (l r : S) :
    Reach P (.scan t,l,bar m r) (t.finish P m,one r,z m l) := by
  simpa [before,after,table,Stack.empty,Stack.assoc,one,bar,bit,z] using
    fire P (.short t ⟨m,hm⟩) l r

theorem restore (t : Tag N) (l r : S) :
    Reach P (.done,ap (memory t) l,r)
      (.scan t,z (t.stride P) l,z (width N - t.stride P) r) := by
  simpa [before,after,table,Stack.empty,z] using fire P (.restore t) l r

theorem query_zero (l r : S) :
    Reach P (.ask,one r,one l) (.done,one l,one r) :=
  fire P .empty r l

theorem query_one (l r : S) :
    Reach P (.ask,nilbit (one r),one l) (.done,one l,nilbit (one r)) := by
  rw [show nilbit (one r) = ap [false,true] r from (Stack.assoc [false] [true] r).symm]
  exact fire P .singleton r l

theorem query_two (l r : S) :
    Reach P (.ask,nilbit (nilbit r),one l)
      (.exec (pc N 0),one l,nilbit (one r)) := by
  rw [show nilbit (nilbit r) = ap [false,false] r from (Stack.assoc [false] [false] r).symm,
    show nilbit (one r) = ap [false,true] r from (Stack.assoc [false] [true] r).symm]
  exact fire P .search r l

theorem nil_z (m : ℕ) (s : S) : nilbit (z m s) = z (m+1) s := (z_succ m s).symm

theorem bar_nested (m n : ℕ) (s : S) : z m (bar n s) = bar (m+n) s := z_add _ _ _

end Stability.Counter

