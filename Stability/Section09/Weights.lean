import Stability.Section09.Five

/-! # The two polynomial weights and the label on the balanced part -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open Tests.Data Rates.Universal
namespace Angular
variable {N H : ℕ}

def pick (i : Node) (v : Point N H) :=
  match i with
  | some .a => first (tail v)
  | some .b => second (tail v)
  | _ => mass i v

def weight (v : Point N H) := ∏ i, mass i v
def tagged (v : Point N H) := ∏ i, pick i v

theorem pick_form (i : Node) : Form (pick (N := N) (H := H) i) := by
  rcases i with _ | (_ | _ | _ | _)
  · exact mass_form none
  · exact first_form.comp tail_form
  · exact second_form.comp tail_form
  · exact mass_form (some .y)
  · exact mass_form (some .u)

theorem weight_form : Form (weight (N := N) (H := H)) :=
  Form.product _ mass_form

theorem tagged_form : Form (tagged (N := N) (H := H)) :=
  Form.product _ pick_form

variable (v : Point N H)

theorem mass_nonneg (i : Node) : 0 ≤ mass i v := size_nonneg _

theorem pick_le (i : Node) : 0 ≤ pick i v ∧ pick i v ≤ mass i v := by
  rcases i with _ | (_ | _ | _ | _)
  · exact ⟨mass_nonneg _ _,le_rfl⟩
  · exact ⟨sq_nonneg _,sq_le_size (piece v (some .a)) 0⟩
  · exact ⟨sq_nonneg _,sq_le_size (piece v (some .b)) 0⟩
  · exact ⟨mass_nonneg _ _,le_rfl⟩
  · exact ⟨mass_nonneg _ _,le_rfl⟩

theorem weight_nonneg : 0 ≤ weight v :=
  Finset.prod_nonneg fun i _ => mass_nonneg v i

theorem tagged_nonneg : 0 ≤ tagged v :=
  Finset.prod_nonneg fun i _ => (pick_le v i).1

theorem tagged_le : tagged v ≤ weight v :=
  Finset.prod_le_prod₀ (fun i _ => (pick_le v i).1) (fun i _ => (pick_le v i).2)

theorem weight_le {v : Point N H} (hv : size v = 5) : weight v ≤ 1 := by
  have hs : ∑ i, (mass i v - 1) = 0 := by
    rw [Finset.sum_sub_distrib,mass_sum,hv,node_sum]
    norm_num
  have he := congrArg Real.exp hs
  rw [Real.exp_sum,Real.exp_zero] at he
  apply le_trans _ he.le
  exact Finset.prod_le_prod₀ (fun i _ => mass_nonneg v i) fun i _ => by
    simpa using Real.add_one_le_exp (mass i v - 1)

theorem mass_neg (i : Node) : mass i (-v) = mass i v := by
  simp [mass,size_sum,piece]

theorem weight_neg : weight (-v) = weight v := by simp [weight,mass_neg]

theorem tagged_neg : tagged (-v) = tagged v := by
  apply Finset.prod_congr rfl
  rintro (_ | (_ | _ | _ | _)) _
  · exact mass_neg _ _
  · exact neg_sq _
  · exact neg_sq _
  · exact mass_neg _ _
  · exact mass_neg _ _

namespace Balanced
variable {v : Point N H} (h : Balanced v)
include h

theorem one : weight v = 1 := Finset.prod_eq_one (fun i _ => h i)

theorem reads : tagged v = label (chart v) := by
  have he (i : Four N H) : (chart v i)^2 = (tail v i)^2 := by
    rw [chart,Pi.smul_apply,smul_eq_mul,mul_pow,inv_pow,h.sq,inv_one,one_mul]
  change tagged v = (chart v ⟨.a,0⟩)^2 * (chart v ⟨.b,0⟩)^2
  rw [tagged,node_prod,he,he]
  change mass none v * (first (tail v) * second (tail v) * mass (some .y) v *
    mass (some .u) v) = label (tail v)
  rw [h none,h (some .y),h (some .u),mul_one,mul_one,one_mul]
  rfl

end Balanced

end Angular
end Stability.Reward

