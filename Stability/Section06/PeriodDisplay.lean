import Stability.Section05.PeriodTransport

/-! # Relative error at the two display sections in Lemma 6.2

A single calibration and a single neighborhood of V = 1 work at every
positive scale. In particular the error bound does not deteriorate as the
common prefix grows. -/
noncomputable section
namespace Stability.Period

private theorem display_error {x y ε δ : ℝ} (hd : 0 < δ) (hd' : δ < 1/100)
    (hx : |x-1| ≤ δ/500) (hy : |y-1| ≤ δ/500) (he : |ε| ≤ δ/500) :
    |x*y*(1+ε) - 1| < δ/40 := by
  have hy' : |y| ≤ 2 := abs_le.mpr (by constructor <;>
    linarith [(abs_le.mp hy).1,(abs_le.mp hy).2])
  have hz : |1+ε| ≤ 2 := abs_le.mpr (by constructor <;>
    linarith [(abs_le.mp he).1,(abs_le.mp he).2])
  have hxy : |x*y-1| ≤ δ/500*2 + δ/500 := by
    rw [show x*y-1 = (x-1)*y + (y-1) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (mul_le_mul hx hy' (abs_nonneg _) (by positivity)) hy
  rw [show x*y*(1+ε)-1 = (x*y-1)*(1+ε) + ε by ring]
  apply (abs_add_le _ _).trans_lt
  rw [abs_mul]
  exact (add_le_add (mul_le_mul hxy hz (abs_nonneg _) (by positivity)) he).trans_lt
    (by linarith)

theorem observed_scale {δ η ε c₀ κ V Q l r X₂ : ℝ}
    (hd : 0 < δ) (hd' : δ < 1/100) (hη : η < δ/1000) (hQ : 0 < Q)
    (hc : |c₀*κ-1| ≤ δ/500) (hv : |V^(1/4:ℝ)-1| ≤ δ/500)
    (hε : |ε| ≤ 2*η) (hr : r-l = Q*(1+ε)) (hx : X₂ = κ*V^(1/4:ℝ)*(r-l)) :
    |c₀*X₂/Q-1| < δ/40 := by
  have heq : c₀*X₂/Q = (c₀*κ)*V^(1/4:ℝ)*(1+ε) := by
    rw [hx,hr,div_eq_iff hQ.ne']
    ring
  rw [heq]
  exact display_error hd hd' hc hv (by linarith)

/-- One rational calibration and one tolerance for the endpoint of every
inspection connector, independent of the real stack codes and the scale. -/
theorem Actions.display_control (a : Actions) {δ η : ℝ}
    (hd : 0 < δ) (hd' : δ < 1/100) (hη : η < δ/1000) :
    ∃ (c₀ : ℚ) (d : ℝ), 0 < d ∧ |(c₀:ℝ)*a.kappa-1| < δ/500 ∧
      ∀ {l r ε Q : ℝ} {V X : ℝ → ℝ}, 0 < Q → |ε| ≤ 2*η → r-l = Q*(1+ε) →
      (∀ t ∈ Law.segment, 0 < V t ∧ DifferentiableAt ℝ V t) → V 0 = 1 →
      (∀ t ∈ Law.segment, HasDerivAt X (X t * deriv V t / (4*V t)) t) →
      X 0 = (a.code l r).2 → |V 1 - 1| < d →
      |(c₀:ℝ) * X 1 / Q - 1| < δ/40 := by
  obtain ⟨c₀,hc⟩ := a.exists_calibration δ hd
  have hv : ContinuousAt (fun x : ℝ => x^(1/4:ℝ)) 1 :=
    continuousAt_id.rpow_const (Or.inl one_ne_zero)
  obtain ⟨d,hd₀,ht⟩ := Metric.continuousAt_iff.mp hv (δ/500) (by positivity)
  refine ⟨c₀,d,hd₀,hc,?_⟩
  intro l r ε Q V X hQ hε hr hV h₀ hX hx h
  have h' : |(V 1)^(1/4:ℝ)-1| < δ/500 := by
    simpa [Real.dist_eq] using ht (show dist (V 1) 1 < d by rwa [Real.dist_eq])
  exact observed_scale hd hd' hη hQ hc.le h'.le hε hr (a.plane_read hV h₀ hX hx)

theorem display_scale {R η u v : ℝ} (hu : |u| ≤ η) (hv : |v| ≤ η) (w : List ℕ) :
    |v-u| ≤ 2*η ∧
      Angle.encode R (w ++ [2]) v - Angle.encode R (w ++ [1]) u =
        Angle.scale 1 R w.length * (1+(v-u)) := by
  refine ⟨(abs_sub _ _).trans (by linarith),?_⟩
  rw [← neg_sub (Angle.encode R (w ++ [1]) u),Angle.sentinel,Angle.scale]
  ring

/-- Specialization to both displays, including arbitrary real tails that
pass the digit tests. -/
theorem Actions.display_prefix (a : Actions) {δ η : ℝ}
    (hd : 0 < δ) (hd' : δ < 1/100) (hη : η < δ/1000) :
    ∃ (c₀ : ℚ) (d : ℝ), 0 < d ∧
      ∀ {R u v : ℝ} (w : List ℕ) {V X : ℝ → ℝ}, 0 < R → |u| ≤ η → |v| ≤ η →
      (∀ t ∈ Law.segment, 0 < V t ∧ DifferentiableAt ℝ V t) → V 0 = 1 →
      (∀ t ∈ Law.segment, HasDerivAt X (X t * deriv V t / (4*V t)) t) →
      X 0 = (a.code (Angle.encode R (w ++ [1]) u) (Angle.encode R (w ++ [2]) v)).2 →
      |V 1 - 1| < d →
      |(c₀:ℝ) * X 1 / Angle.scale 1 R w.length - 1| < δ/40 := by
  obtain ⟨c₀,d,h₀,_,h⟩ := a.display_control hd hd' hη
  refine ⟨c₀,d,h₀,?_⟩
  intro R u v w V X hR hu hv
  obtain ⟨hε,hr⟩ := display_scale (R := R) hu hv w
  exact h (Angle.scale_pos one_pos hR _) hε hr

end Stability.Period
