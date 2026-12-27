import Stability.Section05.PeriodDilation
import Stability.Section05.PeriodCooperative
import Stability.Section05.PeriodOvals

/-! # The fundamental columns and the three period generators

The trace and determinant, the strict signs and the eigenline code
are obtained for the real circle without any contour hypotheses. -/
noncomputable section
namespace Stability.Period
open Set Pole
open scoped Matrix.Norms.Operator

namespace Surface

theorem base_pull : pull conn unit = complexLaw baseLaw := by
  funext t
  rw [pull,eval (conn _)]
  simp only [unit,conn_x,conn_y]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [complexLaw,baseLaw,Flat.Mu,Flat.Mv,← Complex.coe_smul,div_mul_eq_div_div] <;> ring

def columns (a b c d : ℝ) : M := !![(a:ℂ),(b:ℂ);(c:ℂ),(d:ℂ)]

theorem matrix_deriv {a b c d : ℝ → ℝ} {x y z w t : ℝ}
    (ha : HasDerivAt a x t) (hb : HasDerivAt b y t)
    (hc : HasDerivAt c z t) (hd : HasDerivAt d w t) :
    HasDerivAt (fun s => columns (a s) (b s) (c s) (d s)) (columns x y z w) t := by
  have he (i j k l : ℝ) : columns i j k l =
      i • (!![1,0;0,0] : M) + j • (!![0,1;0,0] : M) +
      (k • (!![0,0;1,0] : M) + l • (!![0,0;0,1] : M)) := by
    ext r s
    fin_cases r <;> fin_cases s <;> simp [columns,← Complex.coe_smul]
  simp only [he]
  exact ((ha.smul_const _).add (hb.smul_const _)).add ((hc.smul_const _).add (hd.smul_const _))

end Surface

namespace RealLoop
open Surface
variable {x y w z : ℝ → ℝ}

theorem matrix_solution (h : RealLoop x y w z) :
    Parallel (Surface.pull conn unit) (fun t => columns (x t) (w t) (y t) (z t)) := by
  rw [base_pull]
  constructor
  · simp only [h.x0,h.w0,h.y0,h.z0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [columns]
  intro t ht
  obtain ⟨hx,hy⟩ := h.left t ht
  obtain ⟨hw,hz⟩ := h.right t ht
  convert! matrix_deriv hx hw hy hz using 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [columns,complexLaw,Law.lin₁,Law.lin₂,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem trace_six (h : RealLoop x y w z) : x 1 + z 1 = 6 := by
  have hh := circle_trace
  rw [mon_eq unit_cont h.matrix_solution,columns,Matrix.trace_fin_two_of] at hh
  exact_mod_cast hh

theorem dilation (h : RealLoop x y w z) :
    x 1 = 3 ∧ z 1 = 3 ∧ w 1*y 1 = 8 ∧ 0 < w 1 ∧ 0 < y 1 := by
  have hx : x 1 = 3 := by linarith [h.trace_six,h.reflection]
  have hz := h.reflection.symm.trans hx
  have hd := h.determinant
  rw [hx,hz] at hd
  have ht : w 1*y 1 = 8 := by linarith
  have hp := (h.left.nonnegative base_bound (fun t _ => base_positive t)
    (by rw [h.x0]; norm_num) (by rw [h.y0]) 1 (right_mem_Icc.mpr zero_le_one)).2
  have hy : 0 < y 1 := lt_of_le_of_ne hp (by intro he; rw [← he,mul_zero] at ht; norm_num at ht)
  exact ⟨hx,hz,ht,pos_of_mul_pos_left (by linarith : 0 < w 1*y 1) hy.le,hy⟩

theorem generators (h : RealLoop x y w z) (P : ℝ) :
    ∃ a : Actions, a.P = P ∧ a.p = Oval.period ∧
      (∀ X : ℝ × ℝ, a.step X .base =
        (P+x 1*(X.1-P)+w 1*X.2, y 1*(X.1-P)+z 1*X.2)) ∧
      (∀ (s l m n o r q : ℝ) (k : Loop), (k = .first ∧ s = 1 ∨ k = .second ∧ s = √2) →
        Oval.Half s l m → Oval.Half (-s) n m → Oval.Half s n o → Oval.Half (-s) r o →
        a.step (l,q) k = (r,q)) := by
  obtain ⟨hx,hz,hbc,_,hy⟩ := h.dilation
  refine ⟨⟨P,Oval.period,w 1,y 1,Oval.period_pos,hy,hbc⟩,rfl,rfl,?_,?_⟩
  · intro X
    rw [hx,hz]
    rfl
  · intro s l m n o r q k hk ha hb hc hd
    rw [Oval.doubled ha hb hc hd]
    rcases hk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Actions.step]

end RealLoop
end Stability.Period
