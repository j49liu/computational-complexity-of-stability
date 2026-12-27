import Stability.Section03.LSActual

/-! Explicit transport of errors through the seven elementary flows.
Only the sensitivity in the initial data enters the bound. -/
noncomputable section
namespace Stability.Pulses.Word
open Filter Topology Stability.Pulses.Lie Real Set MeasureTheory intervalIntegral

def Kind.push (k : Kind) (b : ℝ) (x y : State) : State :=
  match k with
  | .rad => y
  | .lin => (y.1 * exp b,y.2)
  | .quad => (y.1/(1-b*x.1)^2,y.2)
  | .sin => (y.1 + b*Real.cos x.2*y.2,y.2)
  | .cos => (y.1 - b*Real.sin x.2*y.2,y.2)
  | .rot => y
  | .shear => (y.1,y.2 + b*y.1)

def Safe (k : Kind) (b : ℝ) (x : State) :=
  (k = .quad → 1/2 ≤ 1-b*x.1) ∧ (k = .lin → b ≤ 1)

theorem Kind.transport {k : Kind} {x : ℝ → State} {u : ℝ → ℝ} {t r : ℝ} {v : State}
    (hx : HasDerivAt x v t) (hu : HasDerivAt u (-r) t)
    (hs : Safe k (u t) (x t)) :
    HasDerivAt (fun s => k.atTime (u s) (x s))
      (k.push (u t) (x t) (v - r • k.field (x t))) t := by
  have h₁ : HasDerivAt (fun s => (x s).1) v.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hx
  have h₂ : HasDerivAt (fun s => (x s).2) v.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hx
  cases k
  · convert! (h₁.add hu).prodMk h₂ using 1
    all_goals first | rfl | (ext <;> simp [push,field]; ring)
  · convert! (h₁.mul hu.exp).prodMk h₂ using 1
    all_goals first | rfl | (ext <;> simp [push,field]; ring)
  · have hd : 1 - u t * (x t).1 ≠ 0 := by linarith [hs.1 rfl]
    convert! (h₁.div ((hu.mul h₁).const_sub 1) hd).prodMk h₂ using 1
    all_goals first | rfl | (ext <;> simp [push,field]; ring)
  · convert! (h₁.add (hu.mul h₂.sin)).prodMk h₂ using 1
    all_goals first | rfl | (ext <;> simp [push,field]; ring)
  · convert! (h₁.add (hu.mul h₂.cos)).prodMk h₂ using 1
    all_goals first | rfl | (ext <;> simp [push,field]; ring)
  · convert! h₁.prodMk (h₂.add hu) using 1
    all_goals first | rfl | (ext <;> simp [push,field]; ring)
  · convert! h₁.prodMk (h₂.add (hu.mul h₁)) using 1
    all_goals first | rfl | (ext <;> simp [push,field]; ring)

theorem Kind.push_bound {k : Kind} {b B : ℝ} {x : State}
    (hs : Safe k b x) (hb : |b| ≤ B) (y : State) :
    ‖k.push b x y‖ ≤ (4+exp 1+B)*‖y‖ := by
  have hx : |y.1| ≤ ‖y‖ := le_max_left _ _
  have hy : |y.2| ≤ ‖y‖ := le_max_right _ _
  have hB := (abs_nonneg b).trans hb
  have he := Real.exp_pos 1
  have h₁ : ‖y‖ ≤ (4+exp 1+B)*‖y‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (by linarith)
  have htri {u : ℝ} (hu : |u| ≤ 1) : |b*u*y.2| ≤ B*‖y‖ := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) hu).trans hb) hy
      (abs_nonneg _) hB
  have h₂ : ‖y‖ + B*‖y‖ ≤ (4+exp 1+B)*‖y‖ := by
    nlinarith [norm_nonneg y,mul_nonneg he.le (norm_nonneg y)]
  have pair (a b : ℝ) : ‖((a,b) : State)‖ ≤ (4+exp 1+B)*‖y‖ ↔
      |a| ≤ (4+exp 1+B)*‖y‖ ∧ |b| ≤ (4+exp 1+B)*‖y‖ := by
    simp [Prod.norm_def]
  cases k
  · exact h₁
  · apply (pair _ _).mpr
    refine ⟨?_,hy.trans h₁⟩
    rw [abs_mul,abs_of_pos (exp_pos _),mul_comm]
    exact mul_le_mul ((exp_le_exp.mpr (hs.2 rfl)).trans (by linarith)) hx
      (abs_nonneg _) (by positivity)
  · apply (pair _ _).mpr
    refine ⟨?_,hy.trans h₁⟩
    have hden : (1/4 : ℝ) ≤ (1-b*x.1)^2 := by nlinarith [hs.1 rfl]
    rw [abs_div,abs_of_nonneg (sq_nonneg (1-b*x.1))]
    apply (div_le_div₀ (norm_nonneg y) hx (by norm_num : (0:ℝ) < 1/4) hden).trans
    rw [div_eq_mul_inv,mul_comm]
    exact mul_le_mul_of_nonneg_right (by norm_num; linarith) (norm_nonneg _)
  · exact (pair _ _).mpr ⟨(abs_add_le _ _).trans
      ((add_le_add hx (htri (abs_cos_le_one _))).trans h₂),hy.trans h₁⟩
  · exact (pair _ _).mpr ⟨(abs_sub _ _).trans
      ((add_le_add hx (htri (abs_sin_le_one _))).trans h₂),hy.trans h₁⟩
  · exact h₁
  · apply (pair _ _).mpr
    refine ⟨hx.trans h₁,(abs_add_le _ _).trans ((add_le_add hy ?_).trans h₂)⟩
    rw [abs_mul]
    exact mul_le_mul hb hx (abs_nonneg _) hB


theorem transport_bound {k : Kind} {x v : ℝ → State} {u r : ℝ → ℝ} {a b B δ : ℝ}
    (hab : a ≤ b) (hB : 0 ≤ B)
    (hx : ∀ s ∈ Icc a b, HasDerivAt x (v s) s)
    (hu : ∀ s ∈ Icc a b, HasDerivAt u (-r s) s)
    (hs : ∀ s ∈ Icc a b, Safe k (u s) (x s) ∧ |u s| ≤ B)
    (he : ∀ s ∈ Icc a b, ‖v s - r s • k.field (x s)‖ ≤ δ) :
    ‖k.atTime (u b) (x b) - k.atTime (u a) (x a)‖ ≤ (4+exp 1+B)*δ*(b-a) := by
  let g s := k.atTime (u s) (x s)
  let v' s := k.push (u s) (x s) (v s - r s • k.field (x s))
  have hg : ∀ s ∈ Icc a b, HasDerivWithinAt g (v' s) (Icc a b) s :=
    fun s h => (Kind.transport (hx s h) (hu s h) (hs s h).1).hasDerivWithinAt
  have hv : ∀ s ∈ Ico a b, ‖v' s‖ ≤ (4+exp 1+B)*δ := by
    intro s hs'
    have h := Ico_subset_Icc_self hs'
    exact (Kind.push_bound (hs s h).1 (hs s h).2 _).trans
      (mul_le_mul_of_nonneg_left (he s h) (by positivity))
  exact norm_image_sub_le_of_norm_deriv_le_segment' hg hv b (right_mem_Icc.mpr hab)

end Stability.Pulses.Word
