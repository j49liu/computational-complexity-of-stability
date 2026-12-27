import Stability.Section05.PeriodWords

/-! # Shrinking-circle argument for the trace of a pole loop

A radius-dependent system converges to its residue system by an
explicit Grönwall comparison. Radial conjugacy, needed to identify
each trace with the trace on a small circle, is a separate input. -/
noncomputable section
namespace Stability.Period.Pole
open Matrix Filter Set Topology NormedSpace
open scoped Matrix.Norms.Operator NNReal

abbrev M := Matrix (Fin 2) (Fin 2) ℂ

def turn : ℂ := 2 * Real.pi * Complex.I

def circle (r t : ℝ) : ℂ :=
  r * Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

theorem radius {r : ℝ} (h : 0 < r) (t : ℝ) : ‖circle r t‖ = r := by
  rw [circle, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos h, mul_one]

/-- R is the regular function zN(z) in a local coordinate centered on
the pole. This gives the coefficient after pulling back to the circle. -/
def angular (R : ℂ → M) (r t : ℝ) := turn • R (circle r t)

def Transport (R : ℂ → M) (W : ℝ → ℝ → M) : Prop :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), W r 0 = 1 ∧ ∀ t ∈ Icc (0:ℝ) 1,
    HasDerivAt (W r) (angular R r t * W r t) t

private theorem uniform {R : ℂ → M} (h : ContinuousAt R 0) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t, ‖angular R r t - turn • R 0‖ ≤ ε := by
  have hg : ContinuousAt (fun z => turn • R z) 0 := h.const_smul turn
  obtain ⟨d,hd,hg'⟩ := Metric.continuousAt_iff.mp hg ε he
  filter_upwards [Ioo_mem_nhdsGT hd] with r hr t
  rw [← dist_eq_norm]
  exact (hg' (show dist (circle r t) 0 < d by rw [dist_zero_right,radius hr.1]; exact hr.2)).le

private theorem estimate {R : ℂ → M} {r ε C : ℝ} {f : ℝ → M} {A : M}
    (hf : f 0 = 1) (hdf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (angular R r t * f t) t)
    (h : ∀ t, ‖angular R r t - A‖ ≤ ε) (he : ε ≤ 1)
    (hc : ∀ t ∈ Icc (0:ℝ) 1, ‖exp (t • A)‖ ≤ C) :
    dist (f 1) (exp A) ≤ gronwallBound 0 (‖A‖+1) (ε*C) 1 := by
  let K : ℝ≥0 := ⟨‖A‖+1, by positivity⟩
  let v := fun (t : ℝ) (x : M) => angular R r t * x
  have hl (t : ℝ) : LipschitzWith K (v t) := by
    have hb : ‖angular R r t‖ ≤ ‖A‖+1 := by
      linarith [h t,norm_sub_norm_le (angular R r t) A]
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [v,dist_eq_norm,← mul_sub]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  let g := fun t : ℝ => exp (t • A)
  have hg (t : ℝ) : HasDerivAt g (A * g t) t := hasDerivAt_exp_smul_const' A t
  have err (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : dist (A * g t) (v t (g t)) ≤ ε*C := by
    rw [dist_comm,dist_eq_norm]
    unfold v
    rw [← sub_mul]
    exact (norm_mul_le _ _).trans
      (mul_le_mul (h t) (hc t (Ico_subset_Icc_self ht)) (norm_nonneg _)
        ((norm_nonneg _).trans (h t)))
  have hh := dist_le_of_approx_trajectories_ODE (a := 0) (b := 1)
    (f := f) (f' := fun t => angular R r t * f t) (g := g) (g' := fun t => A * g t)
    (εf := 0) (εg := ε*C) (δ := 0) hl
    (fun t ht => (hdf t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hdf t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t _ => (dist_self _).le)
    (fun t _ => (hg t).continuousAt.continuousWithinAt)
    (fun t _ => (hg t).hasDerivWithinAt) err
    (by simp [hf,g]) 1 (right_mem_Icc.mpr zero_le_one)
  simp only [sub_zero,zero_add,g,one_smul] at hh
  exact hh

theorem shrinking_circle {R : ℂ → M} {W : ℝ → ℝ → M} (hr : ContinuousAt R 0)
    (ht : Transport R W) :
    Tendsto (fun r => W r 1) (𝓝[>] (0:ℝ)) (𝓝 (exp (turn • R 0))) := by
  let A := turn • R 0
  obtain ⟨C,hc⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun t => exp (t • A))
    (fun t _ => (hasDerivAt_exp_smul_const' A t).continuousAt.continuousWithinAt)
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have hg : Tendsto (fun ε => gronwallBound 0 (‖A‖+1) (ε*C) 1)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simp_rw [gronwallBound_of_K_ne_0 (by positivity : ‖A‖+1 ≠ 0)]
    have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (((ht.mul_const C).div_const (‖A‖+1)).mul_const (Real.exp (‖A‖+1) - 1))
  obtain ⟨ε,hε,h'⟩ := ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioo 0 1 from Ioo_mem_nhdsGT zero_lt_one).and
    (hg.eventually_lt_const hδ)).exists
  filter_upwards [uniform hr hε.1,ht] with r h hW
  exact (estimate hW.1 hW.2 h hε.2.le hc).trans_lt h'


/-- Conjugacy makes trace and determinant independent of radius.
Take the limit only after passing to these two invariants. -/
theorem pole_invariants {R : ℂ → M} {W : ℝ → ℝ → M} (hr : ContinuousAt R 0)
    (ht : Transport R W) {U : M}
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ P Q : M, P * Q = 1 ∧ W r 1 = Q * U * P) :
    U.trace = (exp (turn • R 0)).trace ∧ U.det = (exp (turn • R 0)).det := by
  have he := shrinking_circle hr ht
  constructor
  · have htr : Continuous (fun A : M => A.trace) := continuous_id.matrix_trace
    apply tendsto_nhds_unique _ (htr.continuousAt.tendsto.comp he)
    apply tendsto_const_nhds.congr'
    filter_upwards [h] with r hr'
    obtain ⟨P,Q,hpq,hw⟩ := hr'
    change U.trace = (W r 1).trace
    rw [hw,trace_mul_cycle,hpq,one_mul]
  · have hdet : Continuous (fun A : M => A.det) := continuous_id.matrix_det
    apply tendsto_nhds_unique _ (hdet.continuousAt.tendsto.comp he)
    apply tendsto_const_nhds.congr'
    filter_upwards [h] with r hr'
    obtain ⟨P,Q,hpq,hw⟩ := hr'
    change U.det = (W r 1).det
    rw [hw,det_mul,det_mul, mul_comm (Q.det * U.det),← mul_assoc,← det_mul,hpq,det_one,one_mul]

private theorem exp_nilpotent (N : M) (h : N^2 = 0) : exp N = 1 + N := by
  rw [NormedSpace.exp_eq_tsum_rat]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  intro n hn
  have hge : 2 ≤ n := by rw [Finset.mem_range] at hn; omega
  rw [pow_eq_zero_of_le hge h,smul_zero]

private theorem exp_apply (v : Fin 2 → ℂ) (i : Fin 2) :
    exp v i = Complex.exp (v i) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.map_exp (Pi.evalRingHom (fun _ : Fin 2 => ℂ) i) (continuous_apply i) v

/-- Residue of t ↦ N(t) at infinity in the coordinate 1/t. -/
def infinityResidue : M := Matrix.diagonal ![(1:ℂ)/4,-1/4]

theorem infinity_trace : (exp (turn • infinityResidue)).trace = 0 := by
  rw [infinityResidue,← Matrix.diagonal_smul,Matrix.exp_diagonal,Matrix.trace_fin_two,
    Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq,exp_apply,exp_apply]
  simp only [Pi.smul_apply,smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [show turn * (1/4) = Real.pi / 2 * Complex.I by unfold turn; ring,
    show turn * (-1/4) = -(Real.pi / 2 * Complex.I) by unfold turn; ring,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
  simp


def numerator (z : ℂ) : M := !![-z/4,-1/2; -1/8,z/4]

/-- Coefficient of dt in the gauge equation. -/
def coefficient (t : ℂ) : M := (1+t^2)⁻¹ • numerator t

def atFinite (z w : ℂ) : M := (2*z + w)⁻¹ • numerator (z+w)

def atInfinity (w : ℂ) : M :=
  (1+w^2)⁻¹ • (!![1/4,w/2; w/8,-1/4] : M)

theorem finite_extension {z : ℂ} (hz : z^2 = -1) {w : ℂ} (hw : w ≠ 0) :
    w • coefficient (z+w) = atFinite z w := by
  unfold coefficient atFinite
  rw [show (1:ℂ)+(z+w)^2 = w*(2*z+w) by linear_combination hz,
    smul_smul,mul_inv,← mul_assoc,mul_inv_cancel₀ hw,one_mul]

theorem infinity_extension {w : ℂ} (hw : w ≠ 0) :
    w • (-(w^2)⁻¹ • coefficient w⁻¹) = atInfinity w := by
  have hr : (1:ℂ)+(w⁻¹)^2 = (1+w^2)/w^2 := by field_simp; ring
  unfold coefficient atInfinity numerator
  rw [hr,inv_div,div_eq_mul_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp

theorem finite_regular {z : ℂ} (hz : z^2 = -1) : ContinuousAt (atFinite z) 0 := by
  have hn : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  have hc : Continuous (fun w : ℂ => numerator (z+w)) := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [numerator] <;> fun_prop
  unfold atFinite
  exact ((continuousAt_const.add continuousAt_id).inv₀ (by simp [hn])).smul hc.continuousAt

theorem infinity_regular : ContinuousAt atInfinity 0 := by
  have hc : Continuous (fun w : ℂ => (!![1/4,w/2; w/8,-1/4] : M)) := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  unfold atInfinity
  exact ((continuousAt_const.add (continuousAt_id.pow 2)).inv₀ (by simp)).smul hc.continuousAt

theorem infinity_value : atInfinity 0 = infinityResidue := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [atInfinity,infinityResidue]

theorem square_zero {z : ℂ} (hz : z^2 = -1) :
    (turn • atFinite z 0)^2 = 0 := by
  have hn : (numerator z)^2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pow_two,numerator] <;>
      first | ring1 | linear_combination hz / 16
  rw [atFinite,add_zero,add_zero,smul_pow,smul_pow,hn,smul_zero,smul_zero]

theorem finite_invariants {z : ℂ} (hz : z^2 = -1) :
    (exp (turn • atFinite z 0)).trace = 2 ∧ (exp (turn • atFinite z 0)).det = 1 := by
  rw [exp_nilpotent _ (square_zero hz)]
  have hN : (numerator z).trace = 0 := by rw [numerator, Matrix.trace_fin_two_of]; ring
  have hD : (numerator z).det = 0 := by
    simp [numerator,Matrix.det_fin_two]
    linear_combination -hz / 16
  set N := turn • atFinite z 0
  have ht : N.trace = 0 := by simp [N,atFinite,hN]
  have hd : N.det = 0 := by simp [N,atFinite,hD]
  constructor
  · simp [ht]
  rw [Matrix.det_fin_two] at hd ⊢
  rw [Matrix.trace_fin_two] at ht
  simp
  linear_combination hd + ht


/-- A loop joined to small circles around a pole by radial transport.
P and Q are allowed to depend on radius. -/
def BasedLoop (R : ℂ → M) (U : M) : Prop :=
  ∃ W, Transport R W ∧
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ P Q : M, P*Q = 1 ∧ W r 1 = Q*U*P

theorem BasedLoop.finite {z : ℂ} (hz : z^2 = -1) {U : M}
    (h : BasedLoop (atFinite z) U) : U.trace = 2 ∧ U.det = 1 := by
  obtain ⟨_,ht,hw⟩ := h
  obtain ⟨h₁,h₂⟩ := pole_invariants (finite_regular hz) ht hw
  rw [h₁,h₂]
  exact finite_invariants hz

theorem BasedLoop.infinity {U : M} (h : BasedLoop atInfinity U) : U.trace = 0 := by
  obtain ⟨_,ht,hw⟩ := h
  rw [(pole_invariants infinity_regular ht hw).1,infinity_value]
  exact infinity_trace

private theorem reverse_trace {A B : M} (h : A*B = 1) (hd : A.det = 1) :
    A.trace = B.trace := by
  have h₁ : (A.trace • (1 : M) - A) * A = 1 := by
    rw [det_fin_two] at hd
    ext i j
    fin_cases i <;> fin_cases j <;> simp [trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two] <;>
      first | ring1 | linear_combination hd
  have h₂ : B = A.trace • (1 : M) - A := by
    calc
      _ = ((A.trace • (1 : M)-A)*A)*B := by rw [h₁,one_mul]
      _ = _ := by rw [mul_assoc,h,mul_one]
  rw [h₂,trace_sub,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul]
  push_cast
  ring

/-- Input still needed from the complex contour deformation is the
identification of the three based loops and the sign from the gauge.
The traces themselves follow from the differential equations. -/
theorem three_poles {U W J : M} (hu : BasedLoop (atFinite Complex.I) U)
    (hw : BasedLoop (atFinite (-Complex.I)) W) (hj : BasedLoop atInfinity J)
    (hjoin : U * W * J = 1) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hgauge : (A.trace : ℂ) = -((U * W) * (W * U)).trace)
    (hd : A.det = 1) (href : A 0 0 = A 1 1) :
    A 0 0 = 3 ∧ A 1 1 = 3 ∧ A 0 1 * A 1 0 = 8 := by
  obtain ⟨hu₁,hu₂⟩ := hu.finite Complex.I_sq
  obtain ⟨hw₁,hw₂⟩ := hw.finite (by rw [neg_sq,Complex.I_sq])
  have ht : (U*W).trace = 0 := by
    rw [reverse_trace hjoin (by rw [det_mul,hu₂,hw₂,one_mul])]
    exact hj.infinity
  exact real_loop_matrix U W A hu₁ hw₁ hu₂ hw₂ ht hgauge hd href

end Stability.Period.Pole
