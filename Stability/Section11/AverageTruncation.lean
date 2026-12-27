import Mathlib

/-! Proposition 11.3. The truncation through degree n contains terms zero
through n. Differentiation loses one power in the error, which is
recovered when evaluating on a vector field vanishing at zero. -/
noncomputable section
namespace Stability.Average
open Filter Topology Asymptotics

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   {U : E → ℝ} {p : FormalMultilinearSeries ℝ E ℝ}

def cutoff (p : FormalMultilinearSeries ℝ E ℝ) (n : ℕ) :
    FormalMultilinearSeries ℝ E ℝ := fun i => if i < n then p i else 0

theorem cutoff_series (p : FormalMultilinearSeries ℝ E ℝ) (n : ℕ) :
    HasFiniteFPowerSeriesOnBall (p.partialSum n) (cutoff p n) 0 n ⊤ := by
  refine HasFiniteFPowerSeriesOnBall.mk' ?_ (by simp) ?_
  · intro i hi
    simp [cutoff,not_lt.mpr hi]
  · intro x _
    rw [zero_add]
    apply Finset.sum_congr rfl
    intro i hi
    simp [cutoff,Finset.mem_range.mp hi]

theorem gradient_error (h : HasFPowerSeriesAt U p 0) (n : ℕ) :
    (fun x => fderiv ℝ U x - fderiv ℝ (p.partialSum (n+1)) x) =O[𝓝 0]
      fun x => ‖x‖^n := by
  have hp := (cutoff_series p (n+1)).toHasFPowerSeriesOnBall.hasFPowerSeriesAt
  obtain ⟨r,hr⟩ := h.sub hp
  have hb := hr.fderiv.hasFPowerSeriesAt.isBigO_sub_partialSum_pow n
  have hz (x : E) : (p - cutoff p (n+1)).derivSeries.partialSum n x = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have h₁ := Nat.succ_lt_succ (Finset.mem_range.mp hi)
    have h₂ : (p - cutoff p (n+1)) (i+1) = 0 := by
      change p (i+1) - cutoff p (n+1) (i+1) = 0
      simp [cutoff,h₁]
    rw [FormalMultilinearSeries.derivSeries_eq_zero _ h₂]
    rfl
  simp only [zero_add,hz,sub_zero] at hb
  apply hb.congr' _ (EventuallyEq.refl _ _)
  filter_upwards [h.analyticAt.eventually_analyticAt,hp.analyticAt.eventually_analyticAt]
    with x hx hy
  exact fderiv_fun_sub hx.differentiableAt hy.differentiableAt



/-- Apply a varying linear form, tracking the order of both arguments. -/
private theorem apply_error {A : E → E →L[ℝ] ℝ} {g : E → E} {a b : E → ℝ}
    (hA : A =O[𝓝 0] a) (hg : g =O[𝓝 0] b) :
    (fun x => A x (g x)) =O[𝓝 0] fun x => a x * b x := by
  refine IsBigO.trans ?_ (hA.norm_left.mul hg.norm_left)
  apply isBigO_of_le
  intro x
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖A x‖ * ‖g x‖)]
  exact (A x).le_opNorm (g x)

variable {f : E → E} {q : FormalMultilinearSeries ℝ E E}

def slope (P : E → ℝ) (f : E → E) (x : E) := fderiv ℝ P x (f x)

/-- Truncating the vector field alone costs one order beyond the
tested degree. This estimate also applies in the converse direction. -/
theorem field_error (h : AnalyticAt ℝ U 0) (hf : HasFPowerSeriesAt f q 0) (n : ℕ) :
    (fun x => slope U f x - slope U (q.partialSum (n+1)) x) =O[𝓝 0]
      fun x => ‖x‖^(n+1) := by
  have hb := h.fderiv.continuousAt.tendsto.isBigO_one ℝ
  have he := apply_error hb (hf.isBigO_sub_partialSum_pow (n+1))
  simpa only [slope,zero_add,map_sub,one_mul] using he

theorem slope_error (h : HasFPowerSeriesAt U p 0) (hf : HasFPowerSeriesAt f q 0)
    (hf₀ : f 0 = 0) (n : ℕ) :
    (fun x => slope U f x - slope (p.partialSum (n+1)) (q.partialSum (n+1)) x)
      =O[𝓝 0] fun x => ‖x‖^(n+1) := by
  have h₁ : f =O[𝓝 0] fun x => ‖x‖ := by
    simpa [hf₀] using hf.hasFDerivAt.isBigO_sub.norm_right
  have h₂ := apply_error (gradient_error h n) h₁
  have hp := (cutoff_series p (n+1)).toHasFPowerSeriesOnBall.analyticAt
  have h₃ := field_error hp hf n
  simp only [← pow_succ] at h₂
  simpa only [slope,sub_apply,sub_add_sub_cancel] using h₂.add h₃

omit [NormedSpace ℝ E] in
theorem half_bound {A B : E → ℝ} {a : ℝ} {n : ℕ} (ha : 0 < a)
    (h : ∀ᶠ x in 𝓝 (0:E), a * ‖x‖^n ≤ A x)
    (he : (fun x => A x - B x) =O[𝓝 0] fun x => ‖x‖^(n+1)) :
    ∀ᶠ x in 𝓝 (0:E), (a/2) * ‖x‖^n ≤ B x := by
  obtain ⟨c,hc,he'⟩ := he.exists_pos
  filter_upwards [h,he'.bound,Metric.ball_mem_nhds (0:E) (by positivity : 0 < a/2/c)]
    with x hx hb hr
  rw [Metric.mem_ball,dist_zero_right,lt_div_iff₀ hc] at hr
  simp only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg x) (n+1))] at hb
  rw [pow_succ] at hb
  linarith [(le_abs_self _).trans hb,mul_le_mul_of_nonneg_right hr.le
    (pow_nonneg (norm_nonneg x) n)]


def Bounds (P : E → ℝ) (g : E → E) (a : ℝ) (n : ℕ) :=
  ∀ᶠ x in 𝓝 (0:E), a * ‖x‖^n ≤ P x ∧ a * ‖x‖^n ≤ -slope P g x

/-- Forward implication of the finite certificate test, given the two
local power lower bounds. -/
theorem truncate (h : HasFPowerSeriesAt U p 0) (hu : U 0 = 0)
    (hf : HasFPowerSeriesAt f q 0) (hf₀ : f 0 = 0)
    {a : ℝ} {n : ℕ} (ha : 0 < a) (hb : Bounds U f a n) :
    HasFiniteFPowerSeriesOnBall (p.partialSum (n+1)) (cutoff p (n+1)) 0 (n+1) ⊤ ∧
    p.partialSum (n+1) 0 = 0 ∧
    Bounds (p.partialSum (n+1)) (q.partialSum (n+1)) (a/2) n := by
  have he := h.isBigO_sub_partialSum_pow (n+1)
  simp only [zero_add] at he
  refine ⟨cutoff_series p _,?_,?_⟩
  · obtain ⟨c,_,hc⟩ := he.exists_pos
    have hz := hc.bound.self_of_nhds
    simpa [hu] using hz
  unfold Bounds at hb ⊢
  obtain ⟨h₁,h₂⟩ := eventually_and.mp hb
  refine eventually_and.mpr ⟨half_bound ha h₁ he,half_bound ha h₂ ?_⟩
  apply (slope_error h hf hf₀ n).neg_left.congr' _ (.refl _ _)
  exact Eventually.of_forall fun x => by ring

/-- Soundness of the finite test for the full field, for every
analytic candidate P, including all polynomial candidates. -/
theorem restore (h : AnalyticAt ℝ U 0) (hf : HasFPowerSeriesAt f q 0)
    {a : ℝ} {n : ℕ} (ha : 0 < a) (hb : Bounds U (q.partialSum (n+1)) a n) :
    Bounds U f (a/2) n := by
  unfold Bounds at hb ⊢
  obtain ⟨h₁,h₂⟩ := eventually_and.mp hb
  refine eventually_and.mpr ⟨?_,half_bound ha h₂ ?_⟩
  · filter_upwards [h₁] with x hx
    exact (mul_le_mul_of_nonneg_right (half_le_self ha.le)
      (pow_nonneg (norm_nonneg x) n)).trans hx
  · apply (field_error h hf n).congr' _ (.refl _ _)
    exact Eventually.of_forall fun x => by ring

/-- Convert two possibly different natural exponents to a common even
exponent, shrinking the neighborhood to the unit ball. -/
theorem common_power {a b : ℝ} {n m : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h₁ : ∀ᶠ x in 𝓝 (0:E), a * ‖x‖^n ≤ U x)
    (h₂ : ∀ᶠ x in 𝓝 (0:E), b * ‖x‖^m ≤ -slope U f x) :
    ∃ c : ℝ, 0 < c ∧ ∃ k : ℕ, 0 < k ∧ Bounds U f c (2*k) := by
  refine ⟨min a b,lt_min ha hb,n+m+1,by omega,?_⟩
  filter_upwards [h₁,h₂,Metric.ball_mem_nhds (0:E) zero_lt_one] with x hx hy hnorm
  rw [Metric.mem_ball,dist_zero_right] at hnorm
  have hpow (k : ℕ) (hk : k ≤ 2*(n+m+1)) : ‖x‖^(2*(n+m+1)) ≤ ‖x‖^k :=
    pow_le_pow_of_le_one (norm_nonneg x) hnorm.le hk
  exact ⟨(mul_le_mul (min_le_left _ _) (hpow n (by omega)) (by positivity) ha.le).trans hx,
    (mul_le_mul (min_le_right _ _) (hpow m (by omega)) (by positivity) hb.le).trans hy⟩


/-- Under the endpoint norm promise a positive power certificate implies
attraction on a ball. The proof uses the mean value theorem at each
finite time. -/
theorem attraction {a : ℝ} {n : ℕ} (ha : 0 < a) (hU : AnalyticAt ℝ U 0)
    (hb : Bounds U f a n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ γ : ℝ → E, ‖γ 0‖ < δ →
      AntitoneOn (fun t => ‖γ t‖) (Set.Ici 0) →
      (∀ t, 0 ≤ t → HasDerivWithinAt γ (f (γ t)) (Set.Ici 0) t) →
      Tendsto γ atTop (𝓝 0) := by
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp (hb.and hU.eventually_analyticAt)
  refine ⟨δ,hδ,fun γ hg hm hγ => ?_⟩
  have hh (t : ℝ) (ht : 0 ≤ t) :=
    h (show γ t ∈ Metric.ball 0 δ by
      rw [Metric.mem_ball,dist_zero_right]
      exact (hm Set.self_mem_Ici ht ht).trans_lt hg)
  have hd (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt (U ∘ γ) (slope U f (γ t)) (Set.Ici 0) t :=
    (hh t ht).2.differentiableAt.hasFDerivAt.comp_hasDerivWithinAt _ (hγ t ht)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < a * ε^n := by positivity
  filter_upwards [eventually_gt_atTop (U (γ 0) / (a * ε^n)),
    eventually_gt_atTop (0:ℝ)] with t hbig ht
  rw [dist_zero_right]
  by_contra! hne
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (U ∘ γ) (fun r => slope U f (γ r)) ht
    (fun r hr => ((hd r hr.1).mono Set.Icc_subset_Ici_self).continuousWithinAt)
    (fun r hr => (hd r hr.1.le).hasDerivAt (Ici_mem_nhds hr.1))
  simp only [Function.comp_apply,sub_zero] at he
  rw [eq_div_iff ht.ne'] at he
  have hlo := hne.trans (hm hc.1.le ht.le hc.2.le)
  have hc' := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hlo n) ha.le).trans
    (hh c hc.1.le).1.2
  have ht' := (show 0 ≤ a * ‖γ t‖^n by positivity).trans (hh t ht.le).1.1
  linarith [mul_le_mul_of_nonneg_left hc' ht.le,(div_lt_iff₀ hp).mp hbig]

end Stability.Average
