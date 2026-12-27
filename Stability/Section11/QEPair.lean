import Stability.Section11.QEBranch
import Stability.Section09.SLL.HGAS.Arithmetic.DetectorCharacterComputability

/-! Operations used by the signed query and the tests at infinity. -/
noncomputable section
namespace Stability.QE
open Scalar.Numeric PlanarHgas.Sturm

variable {α β γ : Type}

def both (a : Cases α) (b : Cases β) :=
  bind a fun i => bind b fun j => ret (i,j)

def post (f : α → β) (a : Cases α) := bind a (fun x => ret (f x))

variable {ρ : Env} {a : Cases α} {b : Cases β} {P : α → Prop} {Q : β → Prop}

theorem Gives.both (ha : Gives ρ a P) (hb : Gives ρ b Q) :
    Gives ρ (both a b) (fun z => P z.1 ∧ Q z.2) :=
  ha.bind (fun _ h => hb.bind (fun _ k => .ret ⟨h,k⟩))

theorem Gives.post {f : α → β} (h : Gives ρ a P) (k : ∀ i, P i → Q (f i)) :
    Gives ρ (post f a) Q := h.bind fun i hi => .ret (k i hi)

section
variable [Primcodable α] [Primcodable β] [Primcodable γ]

theorem both_pr : Primrec₂ (both (α := α) (β := β)) :=
  bind_pr (c := fun z : Cases α × Cases β => z.1)
    (f := fun z i => bind z.2 fun j => ret (i,j)) .fst
    (bind_pr (c := fun z : (Cases α × Cases β) × α => z.1.2)
      (f := fun z j => ret (z.2,j)) (Primrec.snd.comp .fst)
      (ret_pr.comp ((Primrec.snd.comp .fst).pair .snd)).to₂).to₂

theorem post_pr {f : γ → α → β} {a : γ → Cases α} (hf : Primrec₂ f) (ha : Primrec a) :
    Primrec (fun z => post (f z) (a z)) :=
  bind_pr (f := fun z i => ret (f z i)) ha (ret_pr.comp (hf.comp .fst .snd)).to₂

end

open HGAS.DetectorCharacterCode

theorem plus_pr : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := integerAdd_primrec
theorem int_mul_pr : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := integerMul_primrec
theorem minus_pr : Primrec ((-·) : ℤ → ℤ) := integerNeg_primrec
theorem sub_pr : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) := by
  simp only [sub_eq_add_neg]
  exact (plus_pr.comp .fst (minus_pr.comp .snd)).to₂
theorem alt_pr : Primrec (fun i : ℕ => (-1:ℤ)^i) := by
  apply (Primrec.nat_iterate (h := fun (_ : ℕ) (z : ℤ) => z * (-1)) .id
    (.const 1) (int_mul_pr.comp .snd (.const _)).to₂).of_eq
  intro n
  simp only [id_eq]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ,ih]

end Stability.QE
