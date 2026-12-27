import Stability.Section08.BalanceLS

/-! # A finite-arc estimate for the integrated loss

The inequality is imposed only along a finite arc. Its logarithmic
growth allowance has one common bound, even if the arc ends close
to a hypothetical finite escape time. -/
noncomputable section
namespace Stability.Uniform.Balance
open Plane Set Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → E} {V : E → ℝ} {x : ℝ → E} {z : ℝ → ℝ} {a b : ℝ}

open Real

def Energy.Allowance (H : Energy f V) (L : ℝ) : Prop :=
  ∀ (v : ℝ → E) (T : ℝ), 0 ≤ T →
    (∀ t ∈ Icc 0 T, HasDerivAt v (f (v t)) t) →
    ∃ r : ℝ → ℝ, Continuous r ∧ (∫ s in (0:ℝ)..T, r s) ≤ L ∧
      ∀ t ∈ Icc 0 T, 0 ≤ r t ∧
        fderiv ℝ H.Q (v t) (f (v t)) + V (v t) ≤ r t * H.Q (v t)

variable {T L : ℝ} {H : Energy f V}

/-- An integrating factor applied to the sum of spatial energy and
accumulated loss controls both terms by the same multiple of the
initial energy. -/
theorem Energy.estimate (h : H.Allowance L) (hc : Continuous V) (hp : ∀ y, 0 ≤ V y)
    (ht : 0 ≤ T) (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (f (x t)) t) :
    H.Q (x T) + (∫ s in (0:ℝ)..T, V (x s)) ≤ exp L * H.Q (x 0) := by
  obtain ⟨r,hr,hL,hb⟩ := h x T ht hx
  let u (s : ℝ) := max 0 (min T s)
  have hu (s : ℝ) : u s ∈ Icc 0 T := ⟨le_max_left _ _,max_le ht (min_le_left _ _)⟩
  have hid (s : ℝ) (hs : s ∈ Icc 0 T) : u s = s :=
    (congrArg (max 0) (min_eq_right hs.2)).trans (max_eq_right hs.1)
  let g (s : ℝ) := V (x (u s))
  have hg : Continuous g :=
    hc.comp ((HasDerivAt.continuousOn hx).comp_continuous
      (show Continuous u by unfold u; fun_prop) hu)
  let W (s : ℝ) := exp (-clock r s) * (H.Q (x s) + clock g s)
  have hd (t : ℝ) (ht' : t ∈ Icc 0 T) :
      HasDerivAt W (exp (-clock r t) *
        ((fderiv ℝ H.Q (x t) (f (x t)) + V (x t)) -
          r t * (H.Q (x t) + clock g t))) t := by
    have hq := (H.smooth (x t)).hasFDerivAt.comp_hasDerivAt t (hx t ht')
    convert (clock_deriv hr t).neg.exp.mul (hq.add (clock_deriv hg t)) using 1
    · rfl
    · rw [show g t = V (x t) by unfold g; rw [hid t ht']]
      simp only [Pi.add_apply, Pi.neg_apply, Function.comp_apply]
      ring
  have hw : AntitoneOn W (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t h => (hd t h).continuousAt.continuousWithinAt)
      (fun t h => (hd t (interior_subset h)).differentiableAt.differentiableWithinAt)
      (fun t h => ?_)
    have h' : t ∈ Icc 0 T := interior_subset h
    rw [(hd t h').deriv]
    have hn : 0 ≤ clock g t := intervalIntegral.integral_nonneg h'.1 fun _ _ => hp _
    apply mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
    exact sub_nonpos.mpr ((hb t h').2.trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hn) (hb t h').1))
  have he := hw (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have hsame : clock g T = ∫ s in (0:ℝ)..T, V (x s) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    exact fun s hs => by simp [g,hid s hs]
  simp only [W,clock_zero,exp_zero,inv_one,one_mul,add_zero,hsame,exp_neg] at he
  exact ((inv_mul_le_iff₀ (exp_pos _)).mp he).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr hL) ((sq_nonneg _).trans (H.lower _)))

end Stability.Uniform.Balance
