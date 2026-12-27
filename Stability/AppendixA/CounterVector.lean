import Stability.AppendixA.CounterRepeat

/-! # Compiling composition of register computations

All registers below a given bound are protected except the requested
output. Scratch space above the bound can have arbitrary initial contents.
-/
namespace Stability.Counter
open List.Vector

variable {n m : ℕ}

abbrev Vec (n : ℕ) := List.Vector ℕ n

def inputs (I : Fin n → ℕ) (s : Bank) : Vec n := ofFn (fun i => s (I i))

theorem inputs_eq {I : Fin n → ℕ} {s t : Bank} (h : ∀ i, s (I i) = t (I i)) :
    inputs I s = inputs I t := congrArg ofFn (funext h)

def Computes (f : Vec n → ℕ) : Prop :=
  ∀ (B j : ℕ) (I : Fin n → ℕ), j < B → (∀ i, I i < B) →
    ∃ F : Bank → Bank, Does F ∧
      (∀ s, F s j = f (inputs I s)) ∧
      (∀ s k, k < B → k ≠ j → F s k = s k)

theorem computes_zero : Computes (n := 0) (fun _ => 0) := by
  intro _ j _ _ _
  refine ⟨_,clear_action j,fun s => ?_,fun s k _ hk => ?_⟩ <;> simp [clear_apply, *]

theorem computes_get (i : Fin n) : Computes (fun v : Vec n => v.get i) := by
  intro B j I hj hi
  refine ⟨_,copy_action (I i) j B (hi i).ne,fun s => ?_,fun s k hk h => ?_⟩
  · rw [copy_apply (hi i).ne hj.ne hj.ne]
    simp [inputs]
  · rw [copy_apply (hi i).ne hj.ne hk.ne]
    simp [h]

theorem computes_succ : Computes (fun v : Vec 1 => v.head.succ) := by
  intro B j I hj hi
  obtain ⟨F,hF,hFj,hFk⟩ := computes_get (0 : Fin 1) B j I hj hi
  refine ⟨_,hF.seq (reg_inc j),fun s => ?_,fun s k hk h => ?_⟩
  · simp only [bump_same,hFj,get_zero]
  · rw [bump_other h,hFk _ _ hk h]

theorem fill (g : Fin n → Vec m → ℕ) (hg : ∀ i, Computes (g i))
    (B : ℕ) (I : Fin m → ℕ) (hi : ∀ i, I i < B) (k : ℕ) (hk : k ≤ n) :
    ∃ F : Bank → Bank, Does F ∧
      (∀ s (i : Fin n), i.val < k → F s (B+i.val) = g i (inputs I s)) ∧
      (∀ s j, j < B → F s j = s j) := by
  induction k with
  | zero =>
    exact ⟨id,reg_id,fun _ _ h => by omega,fun _ _ _ => rfl⟩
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

theorem computes_comp {f : Vec n → ℕ} (g : Fin n → Vec m → ℕ)
    (hf : Computes f) (hg : ∀ i, Computes (g i)) :
    Computes (fun v => f (ofFn fun i => g i v)) := by
  intro B j I hj hi
  obtain ⟨F,hF,hFj,hFk⟩ := fill g hg B I hi n le_rfl
  obtain ⟨G,hG,hGj,hGk⟩ := hf (B+n) j (fun i => B+i.val) (by omega) (fun i => by omega)
  refine ⟨_,hF.seq hG,fun s => ?_,fun s k hk h => ?_⟩
  · rw [hGj]
    exact congrArg f (congrArg ofFn (funext fun i => hFj s i i.isLt))
  rw [hGk _ _ (by omega) h,hFk _ _ hk]

end Stability.Counter
