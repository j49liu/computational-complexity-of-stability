import Stability.Section07.Construction

/-! Simultaneous rational choices for the geometric and radial
margins, for every prescribed real growth constant above one. -/
noncomputable section
namespace Stability.Radial
open Real Filter Topology

structure Choices (K : ℝ) (b : ℕ) (T : ℕ → ℕ → ℕ) where
  C : Constants K
  δ : ℚ
  η : ℚ
  r : ℚ
  delta : C.δ = δ
  eta : 0 < (η : ℝ)
  thin : (η : ℝ) < C.δ / 1000
  positive : 0 < (r : ℝ)
  width : C.w = 2 * π * (r : ℝ)
  digits : (b:ℝ) / (Parameter.base ^ C.m - 1) < (η:ℝ) / 10
  times : C.T = T

theorem choices {K : ℝ} (hK : 1 < K) (b : ℕ) (T : ℕ → ℕ → ℕ)
    (hT : ∀ e, StrictMono (T e)) : Nonempty (Choices K b T) := by
  let f (x : ℝ) := exp (6 * (2 * π * (x/1000))) * sqrt ((1+x)/(1-x))
  have hc : ContinuousAt f 0 := by unfold f; fun_prop (disch := norm_num)
  have hf : f 0 < K := by simpa [f] using hK
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp (hc.eventually (gt_mem_nhds hf))
  obtain ⟨δ,hd,hd'⟩ := exists_rat_btwn (lt_min hε (by norm_num : (0:ℝ) < 1/100))
  have hh : f δ < K := h (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hd]
    exact (lt_min_iff.mp hd').1)
  let r := δ/1000
  let η := δ/2000
  have hr : 0 < (r:ℝ) := by unfold r; push_cast; positivity
  have he : 0 < (η:ℝ) := by unfold η; push_cast; positivity
  obtain ⟨m,hm,hm',hb⟩ := large_power hd he b
  have hsmall : 2*π*(r:ℝ) < (δ:ℝ)/100 := by
    unfold r
    push_cast
    nlinarith [pi_lt_four]
  have hg : exp (6*(2*π*(r:ℝ))) * sqrt ((1+(δ:ℝ))/(1-δ)) < K := by
    simpa [r,f] using hh
  refine ⟨⟨⟨m,δ,2*π*(r:ℝ),T,hT,hd,(lt_min_iff.mp hd').2,
    by positivity,hsmall,hm,hm',hg⟩,δ,η,r,rfl,he,?_,hr,rfl,hb,rfl⟩⟩
  change (η:ℝ) < (δ:ℝ) / 1000
  unfold η
  push_cast
  linarith

end Stability.Radial
