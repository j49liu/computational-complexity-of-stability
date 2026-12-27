import Stability.AppendixA.CounterCrossing

/-! # Numerical labels for the packed update

The alphabet of a record is independent of the number of states.
Zero names the outgoing port and a successor names a transition.
The direction is a signed integer. A successful check forces it to
be one of the three allowed values.
-/
namespace Stability.Counter.Print.Ordered
open PortWalk PortWalk.Tape

variable {N : ℕ}

abbrev Table := List Transition
abbrev Cells := Fin 3 → Bool
abbrev Header := ℕ × Cells
abbrev Data := Header × ℤ × ℕ

def row (l : Table) (i : ℕ) : Transition := l.getD i default
def scanned (w : Header) := 2*w.1 + (w.2 1).toNat

def accept (l : Table) (w : Header) (k : ℕ) :=
  let t := row l k
  t.1 && (t.2.1 == w.1) && (t.2.2.1 == w.2 t.2.2.2)

def predList (l : Table) (w : Header) := (List.range l.length).filter (accept l w)

def headCode (w : Frame N) : Header := (w.1.val,w.2)
def name : Option (Rule N) → ℕ
  | none => 0
  | some r => number r + 1

def code (z : Record N) : Data := (headCode z.1,z.2.1,name z.2.2)

def letter (k : ℕ) := decide (k%2 = 1)

theorem letter_eq (r : Rule N) : letter (number r) = r.2 := by
  rcases r with ⟨q,b⟩
  cases b <;> simp [letter,number]

theorem source_eq (r : Rule N) : number r / 2 = r.1.val := by
  rcases r with ⟨q,b⟩
  cases b <;> simp [number]
  omega

theorem number_inj : Function.Injective (number (N := N)) := by
  intro a b h
  exact Prod.ext (Fin.ext (by rw [← source_eq,h,source_eq])) (by rw [← letter_eq,h,letter_eq])

theorem name_inj : Function.Injective (name (N := N)) := by
  rintro (_|r) (_|s) h <;> simp [name,number_inj.eq_iff] at h ⊢
  exact h

theorem code_inj : Function.Injective (code (N := N)) := by
  rintro ⟨⟨q,a⟩,d,l⟩ ⟨⟨u,b⟩,e,m⟩ h
  simpa [code,headCode,Fin.ext_iff,name_inj.eq_iff] using h

theorem keys_num (N : ℕ) : (keys N).map number = List.range (keys N).length := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  have h : i < (keys N).length := by simpa using hi
  have hd : (keys N).Nodup := (keys_sorted N).imp
    fun {r s} e h => by subst s;exact Nat.lt_irrefl _ e
  rw [List.getElem_map,← key_number,hd.idxOf_getElem,List.getElem_range]

variable (M : Machine (Fin N))

theorem row_eq (r : Rule N) : row (matrix M) (number r) = transition M r.1 r.2 := by
  rw [row,List.getD_eq_getElem?_getD,matrix_at]
  rfl

theorem accept_eq (w : Frame N) (r : Rule N) :
    accept (matrix M) (headCode w) (number r) = accepts M w r := by
  rw [accept,row_eq]
  apply Bool.eq_iff_iff.mpr
  simp [transition,accepts,headCode,Fin.ext_iff]

theorem pred_eq (w : Frame N) :
    predList (matrix M) (headCode w) = (incoming M w).map number := by
  have he : (matrix M).length = (keys N).length := by rw [matrix_eq_keys,List.length_map]
  rw [predList,he,← keys_num,List.filter_map]
  have hf : accept (matrix M) (headCode w) ∘ number = accepts M w := funext (accept_eq M w)
  rw [hf]
  rfl

theorem scan_eq (w : Frame N) : scanned (headCode w) = number (Machine.scanned w) := rfl

theorem idx_eq (s : List (Rule N)) (r : Rule N) :
    (s.map number).idxOf (number r) = s.idxOf r := by
  induction s with
  | nil => rfl
  | cons q s ih =>
    by_cases h : q = r
    · subst q
      simp
    simp [h,number_inj.ne h,ih]

def direction (l : Table) (w : Header) (a : ℕ) : ℤ :=
  if a = 0 then
    if (row l (scanned w)).1 then -delta (row l (scanned w)).2.2.2 else 0
  else delta (row l (a-1)).2.2.2

def position (l : Table) (w : Header) (a : ℕ) : ℕ :=
  if a = 0 then 0 else (predList l w).idxOf (a-1) + 1

theorem direction_eq (w : Frame N) (l : Option (Rule N)) :
    direction (matrix M) (headCode w) (name l) = M.arrival w l := by
  cases l <;> simp [direction,name,scan_eq,row_eq,transition,Machine.arrival]

theorem position_eq (w : Frame N) (i : ℕ) (hi : i ≤ (incoming M w).length) :
    position (matrix M) (headCode w) (name (label M w i)) = i := by
  cases i with
  | zero => rfl
  | succ i =>
    have h : i < (incoming M w).length := hi
    rw [label,List.getElem?_eq_getElem h,name,position,ite_eq_right (by omega),
      Nat.add_sub_cancel,pred_eq,idx_eq,(unique M w).idxOf_getElem]

theorem position_invalid (w : Frame N) {r : Rule N} (h : r ∉ incoming M w) :
    (incoming M w).length < position (matrix M) (headCode w) (name (some r)) := by
  rw [name,position,ite_eq_right (by omega),Nat.add_sub_cancel,pred_eq,idx_eq]
  have hx := mt List.idxOf_lt_length_iff.mp h
  omega

end Stability.Counter.Print.Ordered
