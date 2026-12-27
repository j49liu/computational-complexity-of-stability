import Stability.AppendixA.CounterSearch

/-! # A primitive recursive loading prefix

The prefix doubles the counter a prescribed number of times and
falls through to a relocated fixed program. Relocation also
translates all the missing targets, hence preserves termination.
-/

namespace Stability.Counter

def loader (n : ℕ) : Source := (List.range n).map (fun i => (i+1,0))

def shift (n : ℕ) (x : ℕ × ℕ) := (n+x.1,x.2)

def prepend (p : Source) (n : ℕ) := loader n ++ p.map (shift n)

@[simp] theorem loader_length (n : ℕ) : (loader n).length = n := by simp [loader]

theorem load_iter (p : Source) (n k : ℕ) (hk : k ≤ n) :
    (step (prepend p n))^[k] (0,1) = (k,2^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih (by omega)]
    have he : (prepend p n)[k]? = some (k+1,0) := by
      rw [prepend,List.getElem?_append_left (by simp;omega),loader,List.getElem?_map,
        List.getElem?_range hk]
      rfl
    simp only [step,he,act]
    simp [pow_succ,mul_two,Nat.mod_one]

theorem shift_step (p : Source) (n : ℕ) (x : ℕ × ℕ) :
    step (prepend p n) (shift n x) = shift n (step p x) := by
  have he : (prepend p n)[n+x.1]? = (p[x.1]?).map (shift n) := by
    rw [prepend,List.getElem?_append_right (by simp),loader_length,
      Nat.add_sub_cancel_left,List.getElem?_map]
  rcases x with ⟨i,c⟩
  simp only [step,shift,he]
  cases h : p[i]? with
  | none => rfl
  | some v =>
    rcases v with ⟨j,d⟩
    simp only [Option.map_some,act,shift]
    split <;> simp_all [add_assoc]

theorem shift_iter (p : Source) (n k : ℕ) (x : ℕ × ℕ) :
    (step (prepend p n))^[k] (shift n x) = shift n ((step p)^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,shift_step]

theorem prepend_stops (p : Source) (n : ℕ) :
    Stops (prepend p n) (0,1) ↔ Stops p (0,2^n) := by
  rw [Stops.iff_iter _ _ n,load_iter _ _ _ le_rfl]
  unfold Stops
  apply exists_congr
  intro k
  rw [show (n,2^n) = shift n (0,2^n) by simp [shift],shift_iter]
  simp [shift,prepend]

theorem loader_pr : Primrec loader :=
  Primrec.list_map (g := fun (_ : ℕ) i => (i+1,0)) .list_range
    ((Primrec.succ.comp .snd).pair (.const 0))

theorem prepend_pr (p : Source) : Primrec (prepend p) :=
  Primrec.list_append.comp loader_pr
    (Primrec.list_map (g := shift) (.const p)
      ((Primrec.nat_add.comp .fst (Primrec.fst.comp .snd)).pair (Primrec.snd.comp .snd)))

def write (p : Source) (n : ℕ) := prepend p (2^n)

theorem write_pr (p : Source) : Primrec (write p) := by
  have h : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
    Primrec₂.unpaired.mp (Primrec.nat_iff.mpr Nat.Primrec.pow)
  exact (prepend_pr p).comp (h.comp (.const 2) .id)

theorem checker_compiler (r : ℕ → ℕ → Bool) (hr : Primrec₂ r) :
    ∃ W : ℕ → Source, Primrec W ∧ ∀ n, Stops (W n) (0,1) ↔ ∃ k, r n k = true := by
  obtain ⟨p,hp⟩ := emit_search hr
  exact ⟨write p,write_pr p,fun n => (prepend_stops p _).trans (hp.iff n)⟩

end Stability.Counter
