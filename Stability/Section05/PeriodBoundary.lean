import Stability.Section06.PeriodChartConnectors

/-! # Restoring the four edges of a smooth approximation on the square -/
noncomputable section
namespace Stability.Period.Routing.Chart
open Set
open Pull (Sq)

private theorem correction_bound {u v x y : Z} {r s t : ℝ}
    (h : dist u v ≤ r) (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ s) (ht : t ∈ Picard.I) :
    dist (u + line x y t) v ≤ r + s := by
  rw [dist_eq_norm,add_sub_right_comm]
  apply (norm_add_le _ _).trans
  refine add_le_add (by rwa [dist_eq_norm] at h) ?_
  unfold line
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hy ht.1)).trans_eq (by ring)

/-- Correct the two vertical edges by linear interpolation of their errors.
The remaining horizontal corrections vanish at the corners, so the second
interpolation preserves the vertical edges. -/
theorem square_boundary {F g : Sq → Z} {a b : ℝ → Z} {δ : ℝ}
    (hg : ContDiff ℝ 2 g) (he : ∀ z ∈ Picard.I ×ˢ Picard.I, dist (g z) (F z) ≤ δ)
    (h₀ : ∀ t ∈ Picard.I, ContDiffAt ℝ 2 (fun t => F (0,t)) t)
    (h₁ : ∀ t ∈ Picard.I, ContDiffAt ℝ 2 (fun t => F (1,t)) t)
    (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    (ea : a 0 = F (0,0) ∧ a 1 = F (1,0)) (eb : b 0 = F (0,1) ∧ b 1 = F (1,1))
    (da : ∀ s ∈ Picard.I, dist (a s) (F (s,0)) ≤ δ)
    (db : ∀ s ∈ Picard.I, dist (b s) (F (s,1)) ≤ δ) :
    ∃ h : Sq → Z, (∀ z ∈ Picard.I ×ˢ Picard.I,
      ContDiffAt ℝ 2 h z ∧ dist (h z) (F z) ≤ 11*δ) ∧
      (∀ t ∈ Picard.I, h (0,t) = F (0,t) ∧ h (1,t) = F (1,t)) ∧
      (∀ s ∈ Picard.I, h (s,0) = a s ∧ h (s,1) = b s) := by
  have h0 : (0:ℝ) ∈ Picard.I := left_mem_Icc.mpr zero_le_one
  have h1 : (1:ℝ) ∈ Picard.I := right_mem_Icc.mpr zero_le_one
  let L (t : ℝ) := F (0,t) - g (0,t)
  let R (t : ℝ) := F (1,t) - g (1,t)
  let G (z : Sq) := g z + line (L z.2) (R z.2) z.1
  have smooth (z : Sq) (hz : z ∈ Picard.I ×ˢ Picard.I) : ContDiffAt ℝ 2 G z := by
    have hl : ContDiffAt ℝ 2 L z.2 := (h₀ _ hz.2).sub (by fun_prop)
    have hr : ContDiffAt ℝ 2 R z.2 := (h₁ _ hz.2).sub (by fun_prop)
    unfold G line
    fun_prop
  have close (z : Sq) (hz : z ∈ Picard.I ×ˢ Picard.I) : dist (G z) (F z) ≤ δ + δ := by
    apply correction_bound (he z hz) _ _ hz.1
    · unfold L
      rw [← dist_eq_norm,dist_comm]
      exact he (0,z.2) ⟨h0,hz.2⟩
    · unfold R
      rw [← dist_eq_norm,dist_comm]
      exact he (1,z.2) ⟨h1,hz.2⟩
  have left (t : ℝ) : G (0,t) = F (0,t) := by simp [G,L]
  have right (t : ℝ) : G (1,t) = F (1,t) := by simp [G,R]
  let h (z : Sq) := G z + line (a z.1 - G (z.1,0)) (b z.1 - G (z.1,1)) z.2
  refine ⟨h,fun z hz => ⟨?_,?_⟩,fun t _ => ?_,fun s _ => ?_⟩
  · have hz' := smooth z hz
    have hb₀ := smooth (z.1,0) ⟨hz.1,h0⟩
    have hb₁ := smooth (z.1,1) ⟨hz.1,h1⟩
    unfold h line
    fun_prop
  · have hδ := (dist_nonneg (x := g z) (y := F z)).trans (he z hz)
    refine (correction_bound (close z hz) (s := δ + (δ + δ)) ?_ ?_ hz.2).trans
      (by linarith)
    · rw [← dist_eq_norm]
      exact (dist_triangle_right _ _ _).trans (add_le_add (da _ hz.1)
        (close (z.1,0) ⟨hz.1,h0⟩))
    · rw [← dist_eq_norm]
      exact (dist_triangle_right _ _ _).trans (add_le_add (db _ hz.1)
        (close (z.1,1) ⟨hz.1,h1⟩))
  · simp [h,left,right,ea.1,ea.2,eb.1,eb.2,line]
  · simp [h]

end Stability.Period.Routing.Chart
