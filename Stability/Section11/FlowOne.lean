import Stability.Section11.FlowTime

/-! Composition of a fixed short step at a stationary solution
gives analytic dependence at time one. -/
noncomputable section
namespace Stability.Average.Flow
open Plane Set Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {F : E → E} {x : E} {γ : ℝ → E}

theorem time_one (ha : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hl : LocallyLipschitz F)
    {Φ : E → ℝ → E} (hΦ : ∀ y, ODE.Solves F y (Φ y)) :
    AnalyticAt ℝ (fun y => Φ y 1) 0 := by
  obtain ⟨a⟩ := germ ha
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt a.pos
  let d : ℝ := 1 / (n+1:ℝ)
  have hd : 0 < d := by unfold d; positivity
  let f (y : E) := a.path (y,d)
  have hf : AnalyticAt ℝ f 0 := by
    have hi : AnalyticAt ℝ (fun y : E => (y,d)) 0 := analyticAt_id.prod analyticAt_const
    exact (a.analytic 0 a.initial d (a.in_time hd.le hn)).comp_of_eq hi rfl
  have hs : ODE.Solves F 0 (fun _ => 0) := by
    refine ⟨rfl,fun t _ => ?_⟩
    simp only [hz]
    exact hasDerivWithinAt_const ..
  have hp (t : ℝ) (ht : 0 ≤ t) : Φ 0 t = 0 := (hΦ 0).unique hs hl ht
  have h (k : ℕ) : AnalyticAt ℝ (fun y => Φ y (k*d)) 0 := by
    induction k with
    | zero =>
      have he : (fun y => Φ y ((↑(0:ℕ):ℝ)*d)) = id := by
        funext y
        rw [Nat.cast_zero,zero_mul]
        exact (hΦ _).1
      rw [he]
      exact analyticAt_id
    | succ k ih =>
      have hk : 0 ≤ k*d := by positivity
      have he : Φ 0 (k*d) = 0 := hp _ hk
      apply (hf.comp_of_eq ih he).congr
      have hu := ih.continuousAt.preimage_mem_nhds (show a.U ∈ 𝓝 (Φ 0 (k*d)) by rw [he]; exact a.near)
      filter_upwards [hu] with y hy
      change a.path (Φ y (k*d),d) = Φ y (↑(k+1)*d)
      rw [a.matches_solution hl hy (forward_shift (hΦ y) hk) hd.le hn,Nat.cast_succ,add_mul,one_mul]
  have he : (↑(n+1) : ℝ) * d = 1 := by
    rw [Nat.cast_succ]
    exact mul_one_div_cancel (by positivity)
  simpa only [he] using h (n+1)

end Stability.Average.Flow
