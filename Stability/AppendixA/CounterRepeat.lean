import Stability.AppendixA.CounterRegister

/-! # Counted loops, register clearing, and copying with one scratch register -/

namespace Stability.Counter

abbrev Does := Action registers

variable {i j k : ℕ} {f : Bank → Bank}

def times (i : ℕ) (f : Bank → Bank) (s : Bank) : Bank :=
  (fun t => f (down i t))^[s i] s

theorem times_zero {s : Bank} (h : s i = 0) : times i f s = s := by
  rw [times,h,Function.iterate_zero_apply]

theorem times_succ (hf : ∀ s, f s i = s i) {s : Bank} (h : 0 < s i) :
    times i f s = times i f (f (down i s)) := by
  unfold times
  rw [hf,down_same,show s i = s i - 1 + 1 by omega,Function.iterate_succ_apply]
  simp

theorem times_rec (hf : ∀ s, f s i = s i)
    {H : Bank → Bank → Prop}
    (hz : ∀ s, s i = 0 → H s s)
    (hs : ∀ s, 0 < s i → ∀ t, H (f (down i s)) t → H s t) :
    ∀ s, H s (times i f s) := by
  intro s
  generalize e : s i = n
  induction n generalizing s with
  | zero => rw [times_zero e]; exact hz _ e
  | succ n ih =>
    have hp : 0 < s i := by omega
    rw [times_succ hf hp]
    exact hs _ hp _ (ih _ (by rw [hf,down_same,e,Nat.add_sub_cancel]))

theorem times_action (ha : Does f) (hf : ∀ s, f s i = s i) : Does (times i f) := by
  apply (reg_dec i).loop ha
  refine times_rec (H := Loop (dec i) f) hf ?_ ?_
  · intro s h
    exact .stop (by simp [dec,h,down_zero h])
  · intro s h t ht
    exact .more (u := down i s) (by simp [dec,h]) ht

theorem times_other {m : ℕ} (hm : m ≠ i) (hf : ∀ s, f s i = s i)
    (hf' : ∀ s, f s m = s m) (s : Bank) : times i f s m = s m := by
  apply times_rec (H := fun a b => b m = a m) hf _ _ s
  · exact fun _ _ => rfl
  intro a _ b hb
  exact hb.trans ((hf' _).trans (down_other hm _))

def spread (i : ℕ) (d : Bank) (s : Bank) : Bank :=
  fun j => if j = i then 0 else s j + d j * s i

theorem spread_action (i : ℕ) (d : Bank) (hd : d i = 0) (ha : Does f)
    (hf : ∀ s j, f s j = s j + d j) : Does (spread i d) := by
  have hi : ∀ s, f s i = s i := fun s => by rw [hf,hd,add_zero]
  have he : times i f = spread i d := by
    funext s
    apply times_rec (H := fun a b => b = spread i d a) hi _ _ s
    · intro a e
      funext j
      by_cases hj : j = i <;> simp [spread,hj,e]
    intro a h b hb
    rw [hb]
    funext j
    by_cases hj : j = i
    · simp [spread,hj]
    simp only [spread,hj,ite_false,hf,hd,add_zero,down_same,down_other hj]
    rw [add_assoc,add_comm (d j) _,← Nat.mul_succ,show (a i - 1).succ = a i by omega]
  rw [← he]
  exact times_action ha hi

def clear (i : ℕ) : Bank → Bank := spread i (fun _ => 0)

theorem clear_action (i : ℕ) : Does (clear i) :=
  spread_action i _ rfl reg_id fun s j => by simp

theorem clear_apply (i : ℕ) (s : Bank) (j : ℕ) :
    clear i s j = if j = i then 0 else s j := by simp [clear,spread]

def digit (i j : ℕ) := if j = i then 1 else 0

theorem bump_apply (i : ℕ) (s : Bank) (j : ℕ) :
    bump i s j = s j + digit i j := by
  by_cases h : j = i
  · subst j
    simp [bump_same,digit]
  simp [bump_other h,digit,h]

theorem pour (hij : i ≠ j) : Does (spread i (digit j)) :=
  spread_action i _ (by simp [digit,hij]) (reg_inc j) fun s m => bump_apply j s m

theorem duplicate (hij : i ≠ j) (hik : i ≠ k) :
    Does (spread i (fun m => digit j m + digit k m)) :=
  spread_action i _ (by simp [digit,hij,hik]) ((reg_inc j).seq (reg_inc k))
    fun s m => by simp only [bump_apply,add_assoc]

def copyReg (i j k : ℕ) (s : Bank) : Bank :=
  if i = j then s else
    spread k (digit i)
      (spread i (fun m => digit j m + digit k m) (clear j (clear k s)))

theorem copy_action (i j k : ℕ) (hik : i ≠ k) : Does (copyReg i j k) := by
  unfold copyReg
  by_cases h : i = j
  · simpa [h] using (show Does (fun s => s) from reg_id)
  simp only [h,ite_false]
  exact (((clear_action k).seq (clear_action j)).seq (duplicate h hik)).seq (pour hik.symm)

theorem copy_apply {m : ℕ} (hik : i ≠ k) (hjk : j ≠ k) (hmk : m ≠ k) (s : Bank) :
    copyReg i j k s m = if m = j then s i else s m := by
  by_cases he : i = j
  · subst j
    by_cases hm : m = i <;> simp [copyReg,hm]
  by_cases hm : m = i
  · subst m
    simp [copyReg,he,spread,clear_apply,digit,hik,hjk.symm,hik.symm]
  by_cases hj : m = j
  · subst m
    simp [copyReg,he,spread,clear_apply,digit,hik,hjk,hjk.symm,hik.symm,hm]
  simp [copyReg,he,spread,clear_apply,digit,hm,hj,hmk]

end Stability.Counter
