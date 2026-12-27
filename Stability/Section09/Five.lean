import Stability.Section09.RewardLemma

/-! # Five blocks and the two copies of the product -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open Tests.Data Rates.Universal
namespace Angular
variable {N H : ℕ}

abbrev Node := Option Slot

abbrev Factor (N H : ℕ) : Node → Type
  | none => Unit
  | some i => Part N H i

instance factorFinite (N H : ℕ) (i : Node) : Fintype (Factor N H i) := by
  cases i <;> unfold Factor <;> infer_instance

abbrev Five (N H : ℕ) := Σ i, Factor N H i
abbrev Point (N H : ℕ) := Vec (Five N H)

def head (v : Point N H) := piece v none ()
def tail (v : Point N H) : State N H := fun j => v ⟨some j.1,j.2⟩
def chart (v : Point N H) := (head v)⁻¹ • tail v
def copy (x : State N H) : Point N H :=
  join (A := Factor N H) fun i =>
    match i with
    | none => fun _ => 1
    | some j => piece x j

@[simp] theorem head_copy (x : State N H) : head (copy x) = 1 := rfl
@[simp] theorem tail_copy (x : State N H) : tail (copy x) = x := rfl
@[simp] theorem chart_copy (x : State N H) : chart (copy x) = x := by simp [chart]

theorem head_form : Form (head (N := N) (H := H)) := Form.var (⟨none,()⟩ : Five N H)
theorem tail_form : VForm (tail (N := N) (H := H)) :=
  fun i => Form.var (⟨some i.1,i.2⟩ : Five N H)

theorem head_smul (r : ℝ) (v : Point N H) : head (r • v) = r * head v := rfl
theorem tail_smul (r : ℝ) (v : Point N H) : tail (r • v) = r • tail v := rfl

theorem chart_neg (v : Point N H) : chart (-v) = chart v := by
  change (-(head v))⁻¹ • (-(tail v)) = _
  rw [inv_neg,neg_smul,smul_neg,neg_neg]
  rfl

def mass (i : Node) (v : Point N H) := size (piece v i)
def Balanced (v : Point N H) := ∀ i, mass i v = 1

theorem head_mass (v : Point N H) : mass none v = head v ^ 2 := by
  rw [mass,size_sum]
  exact Fintype.sum_unique _

theorem mass_form (i : Node) : Form (mass (N := N) (H := H) i) :=
  (VForm.id.piece i).square

theorem mass_sum (x : Point N H) : ∑ i, mass i x = size x := (pieces_sum x).symm

theorem node_sum (f : Node → ℝ) :
    ∑ i, f i = f none + (f (some .a) + f (some .b) + f (some .y) + f (some .u)) := by
  rw [Fintype.sum_option,slot_sum]

theorem node_prod (f : Node → ℝ) :
    ∏ i, f i = f none * (f (some .a) * f (some .b) * f (some .y) * f (some .u)) := by
  rw [Fintype.prod_option]
  change _ * (∏ i ∈ ({.a,.b,.y,.u} : Finset Slot), f (some i)) = _
  congr 1
  simp
  ring

theorem balanced_copy {x : State N H} (h : OnProduct x) : Balanced (copy x) := by
  rintro (_ | i)
  · rw [head_mass,head_copy,one_pow]
  · exact h i

namespace Balanced
variable {v : Point N H} (h : Balanced v)
include h

theorem sphere : size v = 5 := by
  rw [← mass_sum,node_sum]
  unfold Balanced at h
  simp only [h]
  norm_num

theorem sq : head v ^ 2 = 1 := (head_mass v).symm.trans (h none)

theorem nz : head v ≠ 0 := by intro hz; simpa [hz] using h.sq

theorem product : OnProduct (chart v) := by
  intro i
  change size ((head v)⁻¹ • piece v (some i)) = 1
  rw [size_smul,inv_pow,h.sq,inv_one,one_mul]
  exact h (some i)

end Balanced

end Angular
end Stability.Reward
