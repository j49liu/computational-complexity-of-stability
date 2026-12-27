import Stability.Section09.Weights

/-! # Relative growth of the block norms -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open Tests.Data Rates.Universal
namespace Angular
variable {N H : ℕ}

def excess (v : Point N H) := (1/5:ℝ) * ∑ i, mass i v * (mass i v - 1)
def growth (i : Node) (v : Point N H) := 1 - mass i v + excess v

theorem excess_form : Form (excess (N := N) (H := H)) := by
  have h : Form (ι := Five N H) (fun _ => 1/5) := by simpa using Form.rat (ι := Five N H) (1/5)
  exact h.mul (Form.sum (u := fun i v => mass i v * (mass i v - 1)) _
    (fun i => (mass_form i).mul ((mass_form i).sub Form.one)))

theorem growth_form (i : Node) : Form (growth (N := N) (H := H) i) :=
  (Form.one.sub (mass_form i)).add excess_form

theorem growth_neg (v : Point N H) (i : Node) : growth i (-v) = growth i v := by
  simp only [growth,excess,mass_neg]

theorem growth_total {v : Point N H} (hv : size v = 5) :
    ∑ i, growth i v = 5 * excess v := by
  unfold growth
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,mass_sum,hv,node_sum,node_sum]
  ring

theorem growth_weighted (v : Point N H) :
    ∑ i, growth i v * mass i v = (size v - 5) * excess v := by
  have he (i : Node) : growth i v * mass i v =
      mass i v * excess v - mass i v * (mass i v - 1) := by unfold growth; ring
  simp only [he,Finset.sum_sub_distrib,← Finset.sum_mul,mass_sum]
  unfold excess
  ring

theorem excess_eq {v : Point N H} (hv : size v = 5) :
    5 * excess v = ∑ i, (mass i v - 1)^2 := by
  have he (i : Node) : mass i v * (mass i v - 1) =
      (mass i v - 1)^2 + (mass i v - 1) := by ring
  unfold excess
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,mass_sum,hv,node_sum (fun _ => 1)]
  ring

theorem excess_nonneg {v : Point N H} (hv : size v = 5) : 0 ≤ excess v := by
  have h : 0 ≤ ∑ i, (mass i v - 1)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  linarith [excess_eq hv]

theorem balanced_of_zero {v : Point N H} (hv : size v = 5) (he : excess v = 0) :
    Balanced v := by
  have h := (excess_eq hv).symm
  rw [he,mul_zero] at h
  intro i
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h i (Finset.mem_univ i)))

theorem Balanced.stationary {v : Point N H} (h : Balanced v) (i : Node) : growth i v = 0 := by
  unfold Balanced at h
  simp [growth,excess,h]

end Angular
end Stability.Reward
