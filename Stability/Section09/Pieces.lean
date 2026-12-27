import Stability.Section09.Rational
import Stability.Section09.Extended

/-! # The four blocks of the compact system -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

abbrev Many {I : Type} (A : I → Type) := Vec (Σ i, A i)

section Index
variable {I : Type} {A : I → Type}

def piece (x : Many A) (i : I) : Vec (A i) := fun j => x ⟨i,j⟩

def join (f : ∀ i, Vec (A i)) : Many A := fun j => f j.1 j.2

@[simp] theorem piece_join (f : ∀ i, Vec (A i)) (i : I) : piece (join f) i = f i := rfl

theorem piece_ext {x y : Many A} (h : ∀ i, piece x i = piece y i) : x = y :=
  funext fun j => congrFun (h j.1) j.2

theorem VForm.piece {f : Vec ι → Many A} (h : VForm f) (i : I) :
    VForm (fun x => piece (f x) i) := fun j => h ⟨i,j⟩

theorem piece_form {f : Vec ι → Many A} (h : ∀ i, VForm (fun x => piece (f x) i)) :
    VForm f := fun i => h i.1 i.2

theorem piece_cont (i : I) : Continuous (fun x : Many A => piece x i) :=
  continuous_pi fun j => continuous_apply (⟨i,j⟩ : Σ i, A i)

variable [Fintype I] [∀ i, Fintype (A i)]

theorem pieces_sum (x : Many A) : size x = ∑ i, size (piece x i) := by
  simp only [size_sum,Fintype.sum_sigma,piece]

theorem pieces_prod (x y : Many A) : prod x y = ∑ i, prod (piece x i) (piece y i) := by
  simp only [prod,Fintype.sum_sigma,piece]

omit [Fintype I] [∀ i, Fintype (A i)] in
theorem pieces_deriv {x : ℝ → Many A} {f : Many A} {t : ℝ} :
    HasDerivAt x f t ↔ ∀ i, HasDerivAt (fun s => piece (x s) i) (piece f i) t :=
  ⟨fun h i => hasDerivAt_pi.mpr fun j => hasDerivAt_pi.mp h ⟨i,j⟩,
   fun h => hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mp (h i.1) i.2⟩

end Index

inductive Slot | a | b | y | u deriving DecidableEq

instance : Fintype Slot := ⟨{.a,.b,.y,.u},by intro i; cases i <;> simp⟩

theorem slot_sum (f : Slot → ℝ) : ∑ i, f i = f .a + f .b + f .y + f .u := by
  change ∑ i ∈ ({.a,.b,.y,.u} : Finset Slot), f i = _
  simp
  ring

open Tests.Data
abbrev Part (N H : ℕ) : Slot → Type
  | .a | .b => Fin 2
  | .y => Option (Extra N)
  | .u => Option (Out H)

variable {N H : ℕ}

instance partFinite (N H : ℕ) (i : Slot) : Fintype (Part N H i) := by
  cases i <;> unfold Part <;> infer_instance

abbrev Four (N H : ℕ) := Σ i, Part N H i
abbrev State (N H : ℕ) := Vec (Four N H)
abbrev Pair := Vec (Fin 2)

def assemble (a b : Pair) (y : Cap (Extra N)) (u : Cap (Out H)) : State N H :=
  join (A := Part N H) fun i =>
    match i with
    | .a => a
    | .b => b
    | .y => y
    | .u => u

def OnProduct (x : State N H) := ∀ i, size (piece x i) = 1

theorem product_size {x : State N H} (h : OnProduct x) : size x = 4 := by
  rw [pieces_sum,slot_sum]
  unfold OnProduct at h
  simp only [h]
  norm_num

def first (x : State N H) := piece x .a 0 ^ 2
def second (x : State N H) := piece x .b 0 ^ 2
def label (x : State N H) := first x * second x

theorem first_form : Form (first (N := N) (H := H)) := (Form.var (⟨.a,0⟩ : Four N H)).pow 2
theorem second_form : Form (second (N := N) (H := H)) := (Form.var (⟨.b,0⟩ : Four N H)).pow 2
theorem label_form : Form (label (N := N) (H := H)) := first_form.mul second_form

end Stability.Reward
