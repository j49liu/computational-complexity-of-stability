import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Plane.ScoreDecay

/-! Integral estimates in the proof of Lemma 8.3. We obtain integrability
on the whole line as well as the bounds on the integrals. -/
noncomputable section
namespace Stability.Uniform
open Real Filter Set MeasureTheory intervalIntegral

theorem whole {A : ℝ → ℝ} {K : ℝ} (ha : Continuous A) (hn : ∀ t, 0 ≤ A t)
    (h : ∀ a b : ℝ, a ≤ b → (∫ t in a..b, A t) ≤ K) :
    Integrable A ∧ (∫ t, A t) ≤ K := by
  have hc := aecover_Ioc (μ := volume) (α := ℝ) tendsto_neg_atTop_atBot tendsto_id
  have hb : ∀ᶠ i : ℝ in atTop, ∫ t in Ioc (-i) i, A t ≤ K := by
    filter_upwards [eventually_ge_atTop 0] with i hi
    have hh : -i ≤ i := by linarith
    simpa only [integral_of_le hh] using h _ _ hh
  have hi := hc.integrable_of_integral_bounded_of_nonneg_ae K (fun i =>
    ha.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (ae_of_all _ hn) hb
  exact ⟨hi,le_of_tendsto (hc.integral_tendsto_of_countably_generated hi) hb⟩

/-- The comparison function for a linear drift perturbed by at most L. -/
def kernel (L v : ℝ) := (1 + max (|v|-L) 0 ^ 2)⁻¹

theorem kernel_cont (L : ℝ) : Continuous (kernel L) := by
  unfold kernel
  apply Continuous.inv₀ (by fun_prop)
  intro t
  positivity

theorem kernel_bound {L a b : ℝ} (hL : 0 ≤ L) (hab : a ≤ b) :
    (∫ v in a..b, kernel L v) ≤ 2*L + π := by
  let l := min a (-L)
  let r := max b L
  have hl : l ≤ -L := min_le_right _ _
  have hr : L ≤ r := le_max_right _ _
  have hc (u v : ℝ) : IntervalIntegrable (kernel L) volume u v :=
    (kernel_cont L).intervalIntegrable _ _
  have hl' : (∫ x in l..(-L), kernel L x) = -arctan (l+L) := by
    calc
      _ = ∫ x in l..(-L), (1 + (x+L)^2)⁻¹ := by
        apply integral_congr
        rw [uIcc_of_le hl]
        intro x hx
        have h : x ≤ -L := hx.2
        have h' : -x-L = -(x+L) := by ring
        rw [kernel,abs_of_nonpos (by linarith : x ≤ 0),max_eq_left (by linarith : 0 ≤ -x-L),
          h',neg_sq]
      _ = _ := by
        rw [integral_comp_add_right (fun x : ℝ => (1+x^2)⁻¹),integral_inv_one_add_sq]
        simp
  have hr' : (∫ x in L..r, kernel L x) = arctan (r-L) := by
    calc
      _ = ∫ x in L..r, (1 + (x-L)^2)⁻¹ := by
        apply integral_congr
        rw [uIcc_of_le hr]
        intro x hx
        rw [kernel,abs_of_nonneg (hL.trans hx.1),max_eq_left (sub_nonneg.mpr hx.1)]
      _ = _ := by
        rw [integral_comp_sub_right (fun x : ℝ => (1+x^2)⁻¹),integral_inv_one_add_sq]
        simp
  have hm : (∫ x in (-L)..L, kernel L x) = 2*L := by
    calc
      _ = ∫ _ in (-L)..L, (1:ℝ) := by
        apply integral_congr
        rw [uIcc_of_le (by linarith : -L ≤ L)]
        intro x hx
        simp [kernel,max_eq_right (sub_nonpos.mpr (abs_le.mpr hx))]
      _ = _ := by simp; ring
  have hp : ∀ t, 0 ≤ kernel L t := by intro t; unfold kernel; positivity
  refine (integral_mono_interval (min_le_left _ _) hab (le_max_left _ _)
    (ae_of_all _ hp) (hc l r)).trans ?_
  rw [← integral_add_adjacent_intervals (hc l (-L)) (hc (-L) r),
    ← integral_add_adjacent_intervals (hc (-L) L) (hc L r),hl',hm,hr']
  linarith [arctan_lt_pi_div_two (r-L),neg_pi_div_two_lt_arctan (l+L)]

variable {U A : ℝ → ℝ} {c L V : ℝ}

theorem drift (ha : Continuous A) (hn : ∀ t, 0 ≤ A t) (hc : 0 < c) (hl : 0 ≤ L)
    (hA : ∀ t, A t ≤ c * (1 + U t ^ 2)⁻¹)
    (he : ∀ t, |U t - (V-c*t)| ≤ L) :
    Integrable A ∧ (∫ t, A t) ≤ 2*L + π := by
  apply whole ha hn
  intro a b hab
  have hp (t : ℝ) : A t ≤ c * kernel L (V-c*t) := by
    have he' := abs_sub_abs_le_abs_sub (V-c*t) (U t)
    rw [abs_sub_comm (V-c*t) (U t)] at he'
    have h : max (|V-c*t|-L) 0 ≤ |U t| :=
      max_le (by linarith [he t]) (abs_nonneg _)
    have hh := pow_le_pow_left₀ (le_max_right _ _) h 2
    rw [sq_abs] at hh
    refine (hA t).trans (mul_le_mul_of_nonneg_left ?_ hc.le)
    exact inv_anti₀ (by positivity) (add_le_add_right hh _)
  have hh : Continuous (fun t => c * kernel L (V-c*t)) :=
    continuous_const.mul ((kernel_cont _).comp (by fun_prop))
  refine (intervalIntegral.integral_mono_on hab (ha.intervalIntegrable _ _)
    (hh.intervalIntegrable _ _) (fun x _ => hp x)).trans ?_
  rw [intervalIntegral.integral_const_mul,← smul_eq_mul,smul_integral_comp_sub_mul]
  exact kernel_bound hl (sub_le_sub_left (mul_le_mul_of_nonneg_left hab hc.le) V)


theorem decreasing {f : ℝ → ℝ} (ha : Continuous A) (hn : ∀ t, 0 ≤ A t)
    (hf : Continuous f) (hd : ∀ t, HasDerivAt U (f t) t)
    (hA : ∀ t, A t ≤ -(1 / (1 + U t^2) * f t)/2) :
    Integrable A ∧ (∫ t, A t) ≤ π/2 := by
  apply whole ha hn
  intro a b hab
  have hu : Continuous U := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  let g (t : ℝ) := -(1 / (1 + U t^2) * f t)/2
  have hg : Continuous g := by
    have h : ∀ t, (1:ℝ) + U t ^ 2 ≠ 0 := by intro t; positivity
    unfold g
    fun_prop
  have hg' (t : ℝ) : HasDerivAt (fun x => -arctan (U x)/2) (g t) t :=
    (hd t).arctan.neg.div_const 2
  refine (intervalIntegral.integral_mono_on hab (ha.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _) (fun x _ => hA x)).trans ?_
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => hg' t) (hg.intervalIntegrable _ _)]
  linarith [arctan_lt_pi_div_two (U a),neg_pi_div_two_lt_arctan (U b)]

/-- One ratio coordinate suffices, regardless of the other components
of the base orbit. P denotes the homogenized polynomial value. -/
structure Ratio (α B P : ℝ) (D : ℕ) (H U A : ℝ → ℝ) : Prop where
  alpha : 0 < α
  small : α ≤ 1
  pos : 0 < B
  unit : B ≤ 1
  degree : 1 ≤ D
  input : Continuous H
  output : Continuous A
  nonneg : ∀ t, 0 ≤ A t
  bound : ∀ t, A t ≤ α^(2*D)*B^2 * (1 + U t^2)⁻¹
  ratio : ∀ t, HasDerivAt U (B * (α^(2*D)*(H t-B)-16*P^2)) t

namespace Ratio
variable {α B P K : ℝ} {D : ℕ} {H : ℝ → ℝ} (r : Ratio α B P D H U A)
include r

theorem near (hp : α^D/2 ≤ |P|) (hh : ∀ t, H t ≤ 2) :
    Integrable A ∧ (∫ t, A t) ≤ π/2 := by
  have ha := r.alpha
  have hb := r.pos
  have hc := r.input
  refine decreasing r.output r.nonneg (by fun_prop) r.ratio ?_
  intro t
  apply (r.bound t).trans
  have he : α^(2*D) = (α^D)^2 := by rw [mul_comm,pow_mul]
  have hs := pow_le_pow_left₀ (by positivity) hp 2
  rw [sq_abs] at hs
  have hr : α^(2*D)*(H t-B)-16*P^2 ≤ -(2*α^(2*D)) := by
    have hu := mul_le_mul_of_nonneg_left (show H t - B ≤ 2 by linarith [hh t])
      (show 0 ≤ α^(2*D) by positivity)
    rw [he] at *
    linarith
  have hn : 2*α^(2*D)*B^2 ≤ -(B*(α^(2*D)*(H t-B)-16*P^2)) := by
    linarith [mul_le_mul_of_nonneg_left hr hb.le,
      mul_le_mul_of_nonneg_left r.unit (show 0 ≤ α^(2*D)*B by positivity)]
  rw [one_div]
  linarith [mul_le_mul_of_nonneg_left hn (show 0 ≤ (1 + U t^2)⁻¹ by positivity)]

theorem primitive (t : ℝ) :
    U t - (U 0 - B * (α^(2*D)*B+16*P^2)*t) =
      B*α^(2*D) * ∫ x in (0:ℝ)..t, H x := by
  have hd (x : ℝ) : HasDerivAt
      (fun x => U x - (U 0 - B * (α^(2*D)*B+16*P^2)*x)) (B*α^(2*D) * H x) x := by
    convert (r.ratio x).fun_sub (((hasDerivAt_id' x).const_mul
      (B * (α^(2*D)*B+16*P^2))).const_sub (U 0)) using 1
    ring
  have h := integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((continuous_const.mul r.input).intervalIntegrable 0 t)
  simpa only [intervalIntegral.integral_const_mul,mul_zero,sub_zero,sub_self] using h.symm

theorem far (hk : 1 ≤ K)
    (hh : ∀ t, |∫ x in (0:ℝ)..t, H x| ≤ 2 / (α * (α^D/(4*K)))) :
    Integrable A ∧ (∫ t, A t) ≤ 16*K+π := by
  have ha := r.alpha
  have hb := r.pos
  have hk' : 0 < K := by linarith
  let c := B * (α^(2*D)*B+16*P^2)
  have hc : α^(2*D)*B^2 ≤ c := by
    unfold c
    linarith [mul_nonneg hb.le (sq_nonneg P)]
  rw [show 16*K = 2*(8*K) by ring]
  refine drift (U := U) (V := U 0) r.output r.nonneg
    (lt_of_lt_of_le (by positivity) hc) (by positivity)
    (fun t => (r.bound t).trans (mul_le_mul_of_nonneg_right hc (by positivity))) ?_
  intro t
  unfold c
  rw [r.primitive,abs_mul,abs_of_pos (by positivity : 0 < B*α^(2*D))]
  refine (mul_le_mul_of_nonneg_left (hh t) (by positivity : 0 ≤ B*α^(2*D))).trans ?_
  have he : α^(2*D) ≤ α^(D+1) := pow_le_pow_of_le_one ha.le r.small (by have := r.degree; omega)
  have hd : B*α^(2*D) ≤ α^D * α := by
    rw [← pow_succ]
    exact (mul_le_of_le_one_left (by positivity) r.unit).trans he
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  field_simp
  linarith

end Ratio
end Stability.Uniform
