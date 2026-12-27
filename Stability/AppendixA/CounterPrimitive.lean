import Stability.AppendixA.CounterVector

/-! # Primitive recursion implemented by counted loops

The three fresh registers store the remaining count, the index, and
the partial value. Evaluating the step function can use additional
scratch registers in every iteration.
-/
namespace Stability.Counter
open List.Vector

variable {n : ℕ}

def recValue (f : Vec n → ℕ) (g : Vec (n+2) → ℕ) (v : Vec n) (k : ℕ) : ℕ :=
  k.rec (f v) fun i h => g (i ::ᵥ h ::ᵥ v)

def pairInputs (B : ℕ) (I : Fin n → ℕ) : Fin (n+2) → ℕ :=
  Fin.cases (B+1) (Fin.cases (B+2) I)

theorem pairInputs_eq (B : ℕ) (I : Fin n → ℕ) (s : Bank) :
    inputs (pairInputs B I) s = s (B+1) ::ᵥ s (B+2) ::ᵥ inputs I s := by
  apply List.Vector.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [inputs,pairInputs]
  refine Fin.cases ?_ (fun k => ?_) j <;> simp only [inputs,pairInputs,get_ofFn,Fin.cases_succ,Fin.cases_zero,get_cons_succ,get_cons_zero]

variable {f : Vec n → ℕ} {g : Vec (n+2) → ℕ} {I : Fin n → ℕ} {B : ℕ}

theorem init_action (hf : Computes f) (hi : ∀ i, I i < B) {j : ℕ} (hj : j < B) :
    ∃ F : Bank → Bank, Does F ∧
      (∀ s, F s B = s j) ∧
      (∀ s, F s (B+1) = 0) ∧
      (∀ s, F s (B+2) = f (inputs I s)) ∧
      (∀ s k, k < B → F s k = s k) := by
  obtain ⟨G,hG,hGa,hGk⟩ := hf (B+3) (B+2) I (by omega) (fun i => by have := hi i; omega)
  have ha := ((copy_action j B (B+3) (by omega)).seq (clear_action (B+1))).seq hG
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

theorem body_action (hg : Computes g) (hi : ∀ i, I i < B) :
    ∃ F : Bank → Bank, Does F ∧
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
  refine ⟨_,hG.seq (reg_inc (B+1)),fun s => ?_,fun s => ?_,fun s k hk => ?_⟩
  · rw [bump_same,hGk _ _ (by omega) (by omega)]
  · rw [bump_other (by omega),hGa,pairInputs_eq]
  rw [bump_other (by omega),hGk _ _ (by omega) (by omega)]

theorem rec_loop (hi : ∀ i, I i < B) (F : Bank → Bank)
    (h1 : ∀ s, F s (B+1) = s (B+1) + 1)
    (h2 : ∀ s, F s (B+2) = g (s (B+1) ::ᵥ s (B+2) ::ᵥ inputs I s))
    (hk : ∀ s k, k ≤ B → F s k = s k) (s : Bank) (k m : ℕ)
    (e0 : s B = m) (e1 : s (B+1) = k)
    (e2 : s (B+2) = recValue f g (inputs I s) k) :
    times B F s (B+2) = recValue f g (inputs I s) (k+m) := by
  induction m generalizing k s with
  | zero => rw [times_zero e0,e2,add_zero]
  | succ m ih =>
    have hd : inputs I (down B s) = inputs I s :=
      inputs_eq fun i => down_other (hi i).ne _
    have he : inputs I (F (down B s)) = inputs I s :=
      (inputs_eq fun i => hk _ _ (hi i).le).trans hd
    rw [times_succ (fun t => hk t _ le_rfl) (by omega)]
    have H := ih (F (down B s)) (k+1)
      (by rw [hk _ _ le_rfl,down_same,e0,Nat.add_sub_cancel])
      (by rw [h1,down_other (by omega),e1])
      (by rw [h2,down_other (by omega),down_other (by omega),he,hd,e1,e2];rfl)
    rw [H,he,show k+1+m = k+m.succ by omega]

theorem computes_prec (hf : Computes f) (hg : Computes g) :
    Computes (fun v : Vec (n+1) => recValue f g v.tail v.head) := by
  intro B j I hj hi
  let J : Fin n → ℕ := fun i => I i.succ
  have hJ : ∀ i, J i < B := fun i => hi i.succ
  obtain ⟨G,hG,hG0,hG1,hG2,hGk⟩ := init_action hf hJ (hi 0)
  obtain ⟨F,hF,hF1,hF2,hFk⟩ := body_action hg hJ
  have hb : ∀ s, F s B = s B := fun s => hFk s B le_rfl
  have ha := (hG.seq (times_action hF hb)).seq (copy_action (B+2) j (B+3) (by omega))
  refine ⟨_,ha,fun s => ?_,fun s k hk he => ?_⟩
  · have hi' : inputs J (G s) = inputs J s := inputs_eq fun i => hGk s _ (hJ i)
    have hh := rec_loop (f := f) hJ F hF1 hF2 hFk (G s) 0 (s (I 0))
      (hG0 s) (hG1 s) (by rw [hi',hG2];rfl)
    rw [copy_apply (by omega) (by omega) (by omega),ite_eq_left rfl,hh,hi',zero_add]
    simp only [inputs,head_ofFn,tail_ofFn,J]
  rw [copy_apply (by omega) (by omega) (by omega),ite_eq_right he,
    times_other hk.ne hb (fun s => hFk s _ hk.le),hGk _ _ hk]

theorem computes_prim {f : Vec n → ℕ} (hf : Primrec f) : Computes f := by
  have h := Nat.Primrec'.of_prim hf
  clear hf
  induction h with
  | zero => exact computes_zero
  | succ => exact computes_succ
  | get i => exact computes_get i
  | comp g _ _ ih ig => exact computes_comp g ih ig
  | prec _ _ ih ig => exact computes_prec ih ig

end Stability.Counter
