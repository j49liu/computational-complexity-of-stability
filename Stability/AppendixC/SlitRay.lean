import Stability.AppendixC.SlitFieldName
import Stability.Section11.ExpChange

/-! # A nonpolynomial coordinate independent of the interpolation data

On the negative real z-axis the first coordinate of the cleared field
is t⁵⁵ + t⁵⁹, with z = −t. Multiplication by the exponential makes it
decay at infinity. The contracting coordinates preserve this restriction.
-/
noncomputable section
namespace Stability.Slit
open Plane Pad Filter Topology

private def negativeReal (n : ℕ) (t : ℝ) : Power.Space n := (![-t,0],0)

private theorem ray_eq (n : ℕ) (t : ℝ) :
    Pad.split (ExpList.axis (0 : Power.Space n) t) = negativeReal n t := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i <;> simp [negativeReal,Pad.split,ExpList.axis,component]
  simp [negativeReal,Pad.split,ExpList.axis,component]

private theorem extend_ray {n : ℕ} (H : Power.Space n → Power.Space n) (m : ℕ) (t : ℝ) :
    (extend H m (negativeReal (n+m) t)).1 0 = (H (negativeReal n t)).1 0 := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih

private theorem real_ray (C : ℝ) (F : ℂ → ℂ) (t : ℝ) :
    (Space.realField C F (negativeReal 3 t)).1 0 = t^55 + t^59 := by
  let x : Space.E := (↑(-t : ℝ),0,0)
  have hchart : Space.chart.symm (negativeReal 3 t) = x := by
    simp [Space.unpack_chart,negativeReal,x]
  rw [Space.realField,hchart,Space.chart_first,Space.field_eq_cleared]
  have hL : (Space.const x).L 0 = t^2 := by
    simp [Path.L,Space.const,x,Complex.norm_real,Real.norm_eq_abs]
  have hA : (Space.const x).A 0 = 0 := by simp [Path.A,Space.const,x]
  have hs : (Space.const x).s 0 = t^2 := by simp [Path.s,hL,hA]
  have hd : (Space.const x).D 0 = t^4 := by rw [Path.D,hA,hs,hL]; ring
  have hp : Space.clearP C x = -(t^32) - t^36 := by
    simp only [Space.clearP,hL,hs,hd]
    change -(t^2*t^2)^8 - (t^2)^2*(t^4)^8 + C * (t^2*t^2)^4 * 0^2 * t^2 * (t^4)^3 = _
    ring
  change (Space.clearV C x / 2 * (↑(-t : ℝ) : ℂ)).re = _
  rw [Complex.re_mul_ofReal]
  simp only [Space.clearV,Space.clearG,hp,hs,hL,hd,← Complex.ofReal_pow,← Complex.ofReal_mul,
    Complex.re_ofReal_mul,Complex.add_re,Complex.ofReal_re,Complex.re_mul_ofReal,
    Complex.I_re,zero_mul,add_zero,Complex.div_ofNat_re]
  ring

theorem nonpoly (C : ℚ) (F : ℂ → ℂ) (m : ℕ) :
    ¬ PolynomialField (extend (ExpList.transform (Space.realField C F)) m) := by
  intro hp
  obtain ⟨P,hP⟩ := hp (Sum.inl 0)
  obtain ⟨q,hq⟩ := ExpList.line 0 P
  let p : Polynomial ℝ := Polynomial.X^55 + Polynomial.X^59
  have hr (t : ℝ) : q.eval t = p.eval t / Real.exp t := by
    rw [hq,← hP,ray_eq]
    change (extend (ExpList.transform (Space.realField C F)) m
      (negativeReal (3+m) t)).1 0 = _
    rw [extend_ray]
    change Real.exp (-t) * (Space.realField C F (negativeReal 3 t)).1 0 = _
    rw [real_ray,Real.exp_neg,mul_comm,← div_eq_mul_inv]
    simp [p]
  have ht : Tendsto (fun t : ℝ => q.eval t) atTop (𝓝 0) := by
    simp_rw [hr]
    exact p.tendsto_div_exp_atTop
  have hd : q.degree ≤ 0 := by
    by_contra! hd
    obtain ⟨t,h₁,h₂⟩ := (((q.abs_tendsto_atTop hd).eventually (eventually_gt_atTop 1)).and
      (ht.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by norm_num)))).exists
    exact h₁.not_ge h₂.le
  have he : q.eval 1 = q.eval 0 := by rw [Polynomial.eq_C_of_degree_le_zero hd]; simp
  rw [hr,hr] at he
  norm_num [p] at he

end Stability.Slit
