import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Plane.ScoreDecay

/-! A uniform primitive estimate for the Fourier series in Lemma 8.3.
We integrate the series by differentiating the sum of its normalized
primitives. The derivative series converges uniformly on the real line. -/
noncomputable section
namespace Stability.Uniform
open Complex intervalIntegral

def tone (a : ℂ) (ω t : ℝ) := (a * exp (ω * I * (t:ℂ))).re

private def antideriv (a : ℂ) (ω t : ℝ) :=
  (a * (exp (ω * I * (t:ℂ)) - 1) / (ω * I)).re

private theorem anti_deriv (a : ℂ) {ω : ℝ} (hw : ω ≠ 0) (t : ℝ) :
    HasDerivAt (antideriv a ω) (tone a ω t) t := by
  apply HasDerivAt.real_of_complex (e := fun z => a * (exp (ω * I * z) - 1) / (ω * I))
    (e' := a * exp (ω * I * (t:ℂ)))
  have hn : (ω:ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hw) I_ne_zero
  convert (((((hasDerivAt_id' (t:ℂ)).const_mul ((ω:ℂ)*I)).cexp.sub_const 1).const_mul a).div_const
    ((ω:ℂ)*I)) using 1
  rw [eq_div_iff hn]
  ring

private theorem modulus (ω t : ℝ) : ‖exp (ω * I * (t:ℂ))‖ = 1 := by
  rw [norm_exp]
  simp

theorem primitive_bound {a : ℕ → ℂ} {ω : ℕ → ℝ} {d : ℝ} (hd : 0 < d)
    (ha : ∀ n, ‖a n‖ ≤ (1/2:ℝ)^n) (hw : ∀ n, 2*d ≤ |ω n|)
    {H : ℝ → ℝ} (hh : Continuous H)
    (he : ∀ t, H t = ∑' n, tone (a n) (ω n) t) (t : ℝ) :
    |∫ x in (0:ℝ)..t, H x| ≤ 2/d := by
  let g (n : ℕ) := antideriv (a n) (ω n)
  have hf := summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
  have hs (n : ℕ) : 0 < |ω n| := (by positivity : 0 < 2*d).trans_le (hw n)
  have hg (n : ℕ) (u : ℝ) : ‖tone (a n) (ω n) u‖ ≤ (1/2:ℝ)^n := by
    rw [Real.norm_eq_abs,tone]
    apply (abs_re_le_norm _).trans
    rw [norm_mul,modulus,mul_one]
    exact ha n
  have hz (n : ℕ) : g n 0 = 0 := by simp [g,antideriv]
  have hs' : Summable fun n => g n 0 := by simp [hz]
  have hderiv (u : ℝ) : HasDerivAt (fun x => ∑' n, g n x) (H u) u := by
    rw [he]
    exact hasDerivAt_tsum hf (fun n u => anti_deriv _ (abs_pos.mp (hs n)) u) hg hs' u
  have hnorm (n : ℕ) : ‖g n t‖ ≤ (1/2:ℝ)^n / d := by
    rw [Real.norm_eq_abs]
    refine (abs_re_le_norm _).trans ?_
    rw [norm_div,norm_mul,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs]
    have hn := norm_sub_le (exp (ω n * I * (t:ℂ))) 1
    rw [modulus,norm_one] at hn
    rw [div_le_div_iff₀ (hs n) hd]
    have haux := mul_le_mul (ha n) hn (norm_nonneg _) (by positivity)
    linarith [mul_le_mul_of_nonneg_right haux hd.le,
      mul_le_mul_of_nonneg_left (hw n) (show 0 ≤ (1/2:ℝ)^n by positivity)]
  have hj := hf.div_const d
  have hi := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hnorm hj
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) (hh.intervalIntegrable _ _)]
  simp only [hz,tsum_zero,sub_zero,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hi).trans ((hi.tsum_le_tsum hnorm hj).trans ?_)
  rw [tsum_div_const,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

end Stability.Uniform

namespace Stability.Uniform
open Complex

/-- Here y is the squared conjugate of the initial Y coordinate and
z is the square of the initial Z coordinate divided by two. -/
def observe (y z : ℂ) (α p t : ℝ) :=
  (y * exp ((-2*α*p:ℝ) * I * (t:ℂ)) / (1-z * exp ((2*α:ℝ) * I * (t:ℂ)))).re

variable {y z : ℂ} {α p δ : ℝ}

theorem expansion (hz : ‖z‖ ≤ 1/2) (α p t : ℝ) :
    HasSum (fun n : ℕ => tone (y*z^n) (2*α*(n-p)) t) (observe y z α p t) := by
  have hg : ‖z * exp ((2*α:ℝ) * I * (t:ℂ))‖ < 1 := by
    rw [norm_mul,modulus,mul_one]
    linarith
  have hs := ((hasSum_geometric_of_norm_lt_one hg).mul_left
    (y * exp ((-2*α*p:ℝ) * I * (t:ℂ)))).mapL reCLM
  unfold observe
  rw [div_eq_mul_inv]
  convert hs using 1
  funext n
  simp only [reCLM_apply,tone,mul_pow,← exp_nat_mul]
  congr 1
  rw [show (↑(2*α*(n-p):ℝ):ℂ)*I*t = ↑(-2*α*p:ℝ)*I*t +
    n*(↑(2*α:ℝ)*I*t) by push_cast; ring,exp_add]
  ring
  rfl

private theorem coeff (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1/2) (n : ℕ) :
    ‖y*z^n‖ ≤ (1/2:ℝ)^n := by
  rw [norm_mul,norm_pow]
  exact (mul_le_of_le_one_left (by positivity) hy).trans (pow_le_pow_left₀ (norm_nonneg _) hz _)

theorem gap_primitive (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1/2)
    (ha : 0 < α) (hd : 0 < δ) (hg : ∀ n : ℕ, δ ≤ |n-p|)
    (hh : Continuous (observe y z α p)) (t : ℝ) :
    |∫ x in (0:ℝ)..t, observe y z α p x| ≤ 2/(α*δ) := by
  refine primitive_bound (ω := fun n : ℕ => 2*α*(n-p)) (by positivity)
    (coeff hy hz) ?_ hh (fun u => (expansion hz _ _ _).tsum_eq.symm) t
  intro n
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*α),← mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg n) (by positivity)

theorem resonant_primitive (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1/2) (ha : 0 < α)
    (m : ℕ) (hh : Continuous (observe y z α m)) (t : ℝ) :
    |∫ x in (0:ℝ)..t, (observe y z α m x - (y*z^m).re)| ≤ 2/α := by
  let a (n : ℕ) : ℂ := if n = m then 0 else y*z^n
  let ω (n : ℕ) : ℝ := if n = m then 2*α else 2*α*(n-m)
  refine primitive_bound (a := a) (ω := ω) ha ?_ ?_ (hh.sub continuous_const) ?_ t
  · intro n
    by_cases he : n = m
    · simp [a,he]
    simpa [a,he] using coeff hy hz n
  · intro n
    by_cases he : n = m
    · simpa [ω,he] using le_abs_self (2*α)
    have hd : 1 ≤ |(n:ℝ)-m| := by
      rcases lt_or_gt_of_ne he with h | h
      · have hn : (n:ℝ)+1 ≤ m := by exact_mod_cast h
        linarith [neg_le_abs ((n:ℝ)-m)]
      have hm : (m:ℝ)+1 ≤ n := by exact_mod_cast h
      linarith [le_abs_self ((n:ℝ)-m)]
    unfold ω
    rw [ite_eq_right he,abs_mul,abs_of_pos (by positivity : 0 < 2*α)]
    exact le_mul_of_one_le_right (by positivity) hd
  intro u
  have hs := expansion (y := y) hz α m u
  have hi := hasSum_ite_eq m (y*z^m).re
  apply HasSum.tsum_eq _ |>.symm
  convert (hs.sub hi) using 1
  funext n
  by_cases he : n = m
  · simp [a,ω,he,tone]
  simp [a,ω,he]

end Stability.Uniform

namespace Stability.Uniform
open Complex

theorem observe_le {y z : ℂ} (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1/2) (α p t : ℝ) :
    observe y z α p t ≤ 2 := by
  unfold observe
  refine (le_abs_self _).trans ((abs_re_le_norm _).trans ?_)
  rw [norm_div,norm_mul,modulus,mul_one]
  have hn := norm_sub_norm_le (1:ℂ) (z*exp ((2*α:ℝ)*I*(t:ℂ)))
  rw [norm_one,norm_mul,modulus,mul_one] at hn
  rw [div_le_iff₀ (by linarith)]
  linarith

end Stability.Uniform
