import Stability.AppendixA.UnaryTime

/-! # Primitive recursion on ordinary unary stacks

This is the register allocation of CounterVector and CounterPrimitive
with every action realized by a time-bounded stack algorithm. Scratch
stack contents are arbitrary on entry, as in the register proof. -/
namespace Stability.Unary
open Counter List.Vector

section
variable {i j k : ℕ} {f : Bank → Bank}

theorem timed_spread_action (i : ℕ) (d : Bank) (hd : d i = 0) (ha : Bounded f)
    (hf : ∀ s j, f s j = s j + d j) : Bounded (spread i d) := by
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
  exact bounded_times ha hi

theorem timed_clear_action (i : ℕ) : Bounded (clear i) :=
  timed_spread_action i _ rfl bounded_id fun s j => by simp

theorem timed_pour (hij : i ≠ j) : Bounded (spread i (digit j)) :=
  timed_spread_action i _ (by simp [digit,hij]) (bounded_inc j) fun s m => bump_apply j s m

theorem timed_duplicate (hij : i ≠ j) (hik : i ≠ k) :
    Bounded (spread i (fun m => digit j m + digit k m)) :=
  timed_spread_action i _ (by simp [digit,hij,hik]) ((bounded_inc j).seq (bounded_inc k))
    fun s m => by simp only [bump_apply,add_assoc]

theorem timed_copy_action (i j k : ℕ) (hik : i ≠ k) : Bounded (copyReg i j k) := by
  unfold copyReg
  by_cases h : i = j
  · simpa [h] using (show Bounded (fun s => s) from bounded_id)
  simp only [h,ite_false]
  exact (((timed_clear_action k).seq (timed_clear_action j)).seq (timed_duplicate h hik)).seq (timed_pour hik.symm)

end

variable {n m : ℕ}

def ComputesWithBudget (f : Vec n → ℕ) : Prop :=
  ∀ (B j : ℕ) (I : Fin n → ℕ), j < B → (∀ i, I i < B) →
    ∃ F : Bank → Bank, Bounded F ∧
      (∀ s, F s j = f (inputs I s)) ∧
      (∀ s k, k < B → k ≠ j → F s k = s k)

theorem timed_computes_zero : ComputesWithBudget (n := 0) (fun _ => 0) := by
  intro _ j _ _ _
  refine ⟨_,timed_clear_action j,fun s => ?_,fun s k _ hk => ?_⟩ <;> simp [clear_apply, *]

theorem timed_computes_get (i : Fin n) : ComputesWithBudget (fun v : Vec n => v.get i) := by
  intro B j I hj hi
  refine ⟨_,timed_copy_action (I i) j B (hi i).ne,fun s => ?_,fun s k hk h => ?_⟩
  · rw [copy_apply (hi i).ne hj.ne hj.ne]
    simp [inputs]
  · rw [copy_apply (hi i).ne hj.ne hk.ne]
    simp [h]

theorem timed_computes_succ : ComputesWithBudget (fun v : Vec 1 => v.head.succ) := by
  intro B j I hj hi
  obtain ⟨F,hF,hFj,hFk⟩ := timed_computes_get (0 : Fin 1) B j I hj hi
  refine ⟨_,hF.seq (bounded_inc j),fun s => ?_,fun s k hk h => ?_⟩
  · simp only [bump_same,hFj,get_zero]
  · rw [bump_other h,hFk _ _ hk h]

theorem timed_fill (g : Fin n → Vec m → ℕ) (hg : ∀ i, ComputesWithBudget (g i))
    (B : ℕ) (I : Fin m → ℕ) (hi : ∀ i, I i < B) (k : ℕ) (hk : k ≤ n) :
    ∃ F : Bank → Bank, Bounded F ∧
      (∀ s (i : Fin n), i.val < k → F s (B+i.val) = g i (inputs I s)) ∧
      (∀ s j, j < B → F s j = s j) := by
  induction k with
  | zero =>
    exact ⟨id,bounded_id,fun _ _ h => by omega,fun _ _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨F,hF,hFj,hFk⟩ := ih (by omega)
    obtain ⟨G,hG,hGj,hGk⟩ := hg ⟨k,hk⟩ (B+n) (B+k) I (by omega) (fun i => by
      have := hi i
      omega)
    refine ⟨_,hF.seq hG,fun s i hi' => ?_,fun s j hj => ?_⟩
    · by_cases e : i.val = k
      · have hei : i = ⟨k,hk⟩ := Fin.ext e
        rw [e,hGj,inputs_eq (s := F s) (t := s) (fun i => hFk s _ (hi i)),hei]
      rw [hGk _ _ (by omega) (by omega),hFj _ _ (by omega)]
    rw [hGk _ _ (by omega) (by omega),hFk _ _ hj]

theorem timed_computes_comp {f : Vec n → ℕ} (g : Fin n → Vec m → ℕ)
    (hf : ComputesWithBudget f) (hg : ∀ i, ComputesWithBudget (g i)) :
    ComputesWithBudget (fun v => f (ofFn fun i => g i v)) := by
  intro B j I hj hi
  obtain ⟨F,hF,hFj,hFk⟩ := timed_fill g hg B I hi n le_rfl
  obtain ⟨G,hG,hGj,hGk⟩ := hf (B+n) j (fun i => B+i.val) (by omega) (fun i => by omega)
  refine ⟨_,hF.seq hG,fun s => ?_,fun s k hk h => ?_⟩
  · rw [hGj]
    exact congrArg f (congrArg ofFn (funext fun i => hFj s i i.isLt))
  rw [hGk _ _ (by omega) h,hFk _ _ hk]

variable {f : Vec n → ℕ} {g : Vec (n+2) → ℕ} {I : Fin n → ℕ} {B : ℕ}

theorem timed_init_action (hf : ComputesWithBudget f) (hi : ∀ i, I i < B) {j : ℕ} (hj : j < B) :
    ∃ F : Bank → Bank, Bounded F ∧
      (∀ s, F s B = s j) ∧
      (∀ s, F s (B+1) = 0) ∧
      (∀ s, F s (B+2) = f (inputs I s)) ∧
      (∀ s k, k < B → F s k = s k) := by
  obtain ⟨G,hG,hGa,hGk⟩ := hf (B+3) (B+2) I (by omega) (fun i => by have := hi i; omega)
  have ha := ((timed_copy_action j B (B+3) (by omega)).seq (timed_clear_action (B+1))).seq hG
  have e : ∀ (s : Bank) (k : ℕ), k ≤ B →
      clear (B+1) (copyReg j B (B+3) s) k = if k = B then s j else s k := by
    intro s k hk
    rw [clear_apply,ite_eq_right (by omega),copy_apply (by omega) (by omega) (by omega)]
  refine ⟨_,ha,fun s => ?_,fun s => ?_,fun s => ?_,fun s k hk => ?_⟩
  · rw [hGk _ _ (by omega) (by omega),e _ _ le_rfl,ite_eq_left rfl]
  · rw [hGk _ _ (by omega) (by omega),clear_apply,ite_eq_left rfl]
  · rw [hGa]
    exact congrArg f (inputs_eq (fun i => by rw [e _ _ (hi i).le,ite_eq_right (hi i).ne]))
  rw [hGk _ _ (by omega) (by omega),e _ _ hk.le,ite_eq_right hk.ne]

theorem timed_body_action (hg : ComputesWithBudget g) (hi : ∀ i, I i < B) :
    ∃ F : Bank → Bank, Bounded F ∧
      (∀ s, F s (B+1) = s (B+1) + 1) ∧
      (∀ s, F s (B+2) = g (s (B+1) ::ᵥ s (B+2) ::ᵥ inputs I s)) ∧
      (∀ s k, k ≤ B → F s k = s k) := by
  have hl : ∀ i, pairInputs B I i < B+3 := by
    intro i
    refine Fin.cases (by simp [pairInputs]) (fun j => ?_) i
    refine Fin.cases (by simp only [pairInputs,Fin.cases_succ,Fin.cases_zero];omega) (fun k => ?_) j
    simp only [pairInputs,Fin.cases_succ]
    have := hi k
    omega
  obtain ⟨G,hG,hGa,hGk⟩ := hg (B+3) (B+2) (pairInputs B I) (by omega) hl
  refine ⟨_,hG.seq (bounded_inc (B+1)),fun s => ?_,fun s => ?_,fun s k hk => ?_⟩
  · rw [bump_same,hGk _ _ (by omega) (by omega)]
  · rw [bump_other (by omega),hGa,pairInputs_eq]
  rw [bump_other (by omega),hGk _ _ (by omega) (by omega)]

theorem timed_computes_prec (hf : ComputesWithBudget f) (hg : ComputesWithBudget g) :
    ComputesWithBudget (fun v : Vec (n+1) => recValue f g v.tail v.head) := by
  intro B j I hj hi
  let J : Fin n → ℕ := fun i => I i.succ
  have hJ : ∀ i, J i < B := fun i => hi i.succ
  obtain ⟨G,hG,hG0,hG1,hG2,hGk⟩ := timed_init_action hf hJ (hi 0)
  obtain ⟨F,hF,hF1,hF2,hFk⟩ := timed_body_action hg hJ
  have hb : ∀ s, F s B = s B := fun s => hFk s B le_rfl
  have ha := (hG.seq (bounded_times hF hb)).seq (timed_copy_action (B+2) j (B+3) (by omega))
  refine ⟨_,ha,fun s => ?_,fun s k hk he => ?_⟩
  · have hi' : inputs J (G s) = inputs J s := inputs_eq fun i => hGk s _ (hJ i)
    have hh := rec_loop (f := f) hJ F hF1 hF2 hFk (G s) 0 (s (I 0))
      (hG0 s) (hG1 s) (by rw [hi',hG2];rfl)
    rw [copy_apply (by omega) (by omega) (by omega),ite_eq_left rfl,hh,hi',zero_add]
    simp only [inputs,head_ofFn,tail_ofFn,J]
  rw [copy_apply (by omega) (by omega) (by omega),ite_eq_right he,
    times_other hk.ne hb (fun s => hFk s _ hk.le),hGk _ _ hk]

theorem timed_computes_prim {f : Vec n → ℕ} (hf : Primrec f) : ComputesWithBudget f := by
  have h := Nat.Primrec'.of_prim hf
  clear hf
  induction h with
  | zero => exact timed_computes_zero
  | succ => exact timed_computes_succ
  | get i => exact timed_computes_get i
  | comp g _ _ ih ig => exact timed_computes_comp g ih ig
  | prec _ _ ih ig => exact timed_computes_prec ih ig


end Stability.Unary
