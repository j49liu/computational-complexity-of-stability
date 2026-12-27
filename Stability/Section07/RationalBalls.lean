import Mathlib

/-! Rational quadratic neighborhoods in a finite product of lines.
The case of interest has three chart and three sensor coordinates. -/
noncomputable section
namespace Stability.Separation
open Set Filter Topology Metric
variable {ι : Type} [Fintype ι]

abbrev Poly (ι : Type) := MvPolynomial ι ℚ

def eval (x : ι → ℝ) : Poly ι →+* ℝ := MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x

theorem rational_ball (x : ι → ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ z : ι → ℚ, dist (fun i => (z i : ℝ)) x < ε := by
  choose z hz using fun i => exists_rat_btwn (show x i < x i + ε by linarith)
  refine ⟨z,?_⟩
  rw [dist_eq_norm,pi_norm_lt_iff he]
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_lt]
  constructor <;> linarith [(hz i).1,(hz i).2]

def quad (c : ι → ℚ) (r : ℚ) : Poly ι :=
  ∑ i, (MvPolynomial.C r⁻¹ * (MvPolynomial.X i - MvPolynomial.C (c i)))^2

theorem quad_eval (c : ι → ℚ) (r : ℚ) (x : ι → ℝ) :
    eval x (quad c r) = ∑ i, ((x i - (c i:ℝ)) / (r:ℝ))^2 := by
  simp [quad,eval,div_eq_inv_mul]

theorem quad_cont (c : ι → ℚ) (r : ℚ) : Continuous fun x => eval x (quad c r) := by
  simp_rw [quad_eval]
  fun_prop

theorem around {F : Set (ι → ℝ)} (hf : IsClosed F) {x : ι → ℝ} (hx : x ∉ F) :
    ∃ D : Poly ι, Continuous (fun y => eval y D) ∧ (∀ y, 0 ≤ eval y D) ∧
      eval x D < 1 ∧ ∀ y ∈ F, 2 ≤ eval y D := by
  obtain ⟨ε,hε,H⟩ := Metric.isOpen_iff.mp hf.isOpen_compl x hx
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show 0 < ε/4 by positivity)
  let f (z : ι → ℝ) := ∑ i, ((x i - z i) / (r:ℝ))^2
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨δ,hδ,hδ'⟩ := Metric.isOpen_iff.mp (isOpen_lt hc continuous_const)
    x (show f x < 1 by simp [f])
  obtain ⟨c,hc'⟩ := rational_ball x (lt_min hδ hr)
  have hq : f (fun i => c i) < 1 := hδ' ((lt_min_iff.mp hc').1)
  refine ⟨quad c r,quad_cont _ _,fun y => ?_,by rw [quad_eval]; exact hq,?_⟩
  · rw [quad_eval]
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  intro y hy
  by_contra! h
  rw [quad_eval] at h
  have hdist : dist y (fun i => (c i:ℝ)) < 2*r := by
    rw [dist_eq_norm,pi_norm_lt_iff (by positivity)]
    intro i
    rw [Pi.sub_apply,Real.norm_eq_abs,← div_lt_iff₀ hr,← abs_of_pos hr,← abs_div]
    have hs : ((y i - (c i:ℝ)) / (r:ℝ))^2 < 2 :=
      (Finset.single_le_sum (f := fun j => ((y j - (c j:ℝ)) / (r:ℝ))^2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans_lt h
    exact abs_lt.mpr (by constructor <;> nlinarith)
  exact H (mem_ball.mpr (lt_of_le_of_lt (dist_triangle y (fun i => c i) x)
    (by linarith [(lt_min_iff.mp hc').2]))) hy

end Stability.Separation
