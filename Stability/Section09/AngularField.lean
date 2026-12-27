import Stability.Section09.Push

/-! # The polynomial angular field on one sphere -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open Tests.Data Rates.Universal
namespace Angular
variable {N H : ℕ}

def inject (i : Node) (y : State N H) : Vec (Factor N H i) :=
  match i with
  | none => 0
  | some j => piece y j

theorem inject_form {y : Vec ι → State N H} (hy : VForm y) (i : Node) :
    VForm (fun x => inject i (y x)) := by
  cases i with
  | none => exact VForm.zero
  | some j => exact hy.piece j

theorem inject_neg (i : Node) (y : State N H) : inject i (-y) = -inject i y := by
  cases i
  · exact (neg_zero (G := Vec Unit)).symm
  · rfl

def project (x z : Vec ι) [Fintype ι] := size x • z - prod x z • x

theorem project_form [Fintype ι] {x z : Vec κ → Vec ι} (hx : VForm x) (hz : VForm z) :
    VForm (fun v => project (x v) (z v)) :=
  (VForm.scale hx.square hz).sub (VForm.scale (hx.dot hz) hx)

theorem project_neg [Fintype ι] (x z : Vec ι) : project (-x) (-z) = -project x z := by
  simp [project,size,prod]
  abel

@[simp] theorem project_zero [Fintype ι] (x : Vec ι) : project x 0 = 0 := by
  simp [project,prod]

theorem project_orthogonal [Fintype ι] (x z : Vec ι) : prod x (project x z) = 0 := by
  rw [project,prod_sub,prod_smul,prod_smul,size,mul_comm,sub_self]

theorem prod_add [Fintype ι] (x y z : Vec ι) : prod x (y+z) = prod x y + prod x z := by
  simp [prod,mul_add,Finset.sum_add_distrib]

namespace Rotor
variable (A : Rotor N H)

def B (e b : ℝ) (v : Point N H) : Point N H :=
  join (A := Factor N H) fun i =>
    project (piece v i) (inject i (A.push e b v)) + growth i v • piece v i

theorem block (e b : ℝ) (v : Point N H) (i : Node) :
    piece (A.B e b v) i =
      project (piece v i) (inject i (A.push e b v)) + growth i v • piece v i := rfl

theorem field_form {e b : Vec ι → ℝ} {v : Vec ι → Point N H}
    (he : Form e) (hb : Form b) (hv : VForm v) :
    VForm (fun x => A.B (e x) (b x) (v x)) := by
  refine piece_form fun i => ?_
  exact (project_form (hv.piece i) (inject_form (A.push_form he hb hv) i)).add
    (VForm.scale ((growth_form i).comp hv) (hv.piece i))

theorem smooth (e b : ℝ) : ContDiff ℝ 1 (A.B e b) := by
  have h : VForm (withInputs A.B) :=
    A.field_form (Form.var none) (Form.var (some none)) VForm.id.drop.drop
  exact slice_smooth h e b

theorem odd_field (e b : ℝ) (v : Point N H) : A.B e b (-v) = -A.B e b v := by
  apply piece_ext
  intro i
  change _ = -piece (A.B e b v) i
  rw [A.block,A.block,A.push_neg,inject_neg,growth_neg,
    show piece (-v) i = -piece v i from rfl,project_neg,smul_neg,neg_add]

theorem prod_block (e b : ℝ) (v : Point N H) (i : Node) :
    prod (piece v i) (piece (A.B e b v) i) = growth i v * mass i v := by
  rw [A.block,prod_add,project_orthogonal,zero_add,prod_smul]
  rfl

theorem prod_field (e b : ℝ) (v : Point N H) :
    prod v (A.B e b v) = (size v - 5) * excess v := by
  rw [pieces_prod,← growth_weighted]
  exact Finset.sum_congr rfl fun i _ => A.prod_block _ _ _ _

theorem frozen (e b : ℝ) (v : Point N H) (i : Slot) (hi : i = .a ∨ i = .b) :
    piece (A.B e b v) (some i) = growth (some i) v • piece v (some i) := by
  rw [A.block,inject,A.push_fixed e b i hi,project_zero,zero_add]

theorem top (e b : ℝ) (v : Point N H) :
    piece (A.B e b v) none = growth none v • piece v none := by
  rw [A.block,inject,project_zero,zero_add]

end Rotor

end Angular
end Stability.Reward
