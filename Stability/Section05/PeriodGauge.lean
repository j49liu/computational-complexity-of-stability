import Stability.Section05.PeriodInfinity

/-! # The complex gauge and the change of sheet

Write g for the chosen inverse square root of u. The two algebraic
identities below give the gauge equation along the vertical sides
and along the complex semicircles replacing the horizontal sides. -/
noncomputable section
namespace Stability.Period.Pole
open Set Real
open scoped Matrix.Norms.Operator

def horizontal (v u : ℂ) : M := (v^2 + u^4)⁻¹ •
  (u^3 • (!![-1/2,0;0,1/2] : M) + v • (!![0,1;0,0] : M) +
    (u^2*v) • (!![0,0;1/4,0] : M))

def vertical (u v : ℂ) : M := (v^2 + u^4)⁻¹ • (!![-v/4,-u/2; -u^3/8,v/4] : M)

theorem horizontal_analytic {u v : ℂ} (h : v^2 + u^4 ≠ 0) :
    AnalyticAt ℂ (horizontal v) u :=
  ((analyticAt_const.add (analyticAt_id.pow 4)).inv h).smul
    ((((analyticAt_id.pow 3).smul analyticAt_const).add analyticAt_const).add
      (((analyticAt_id.pow 2).mul analyticAt_const).smul analyticAt_const))

def D (g : ℂ) : M := g • (!![1,0;0,0] : M) + g⁻¹ • (!![0,0;0,1] : M)
def E (g c : ℂ) : M := (c*g) • (!![1,0;0,0] : M) + (-c*g⁻¹) • (!![0,0;0,1] : M)

theorem D_deriv {g : ℝ → ℂ} {c : ℂ} {t : ℝ} (hg : HasDerivAt g (c*g t) t)
    (hn : g t ≠ 0) : HasDerivAt (fun r => D (g r)) (E (g t) c) t := by
  have h : HasDerivAt (fun r => (g r)⁻¹) (-c*(g t)⁻¹) t := by
    convert! hg.inv hn using 1
    field_simp
  exact (hg.smul_const _).add (h.smul_const _)

theorem D_unit : D 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D]

theorem D_neg : D (-1) = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D]

set_option maxHeartbeats 900000 in
theorem gauge_horizontal {v u g c : ℂ} (hg : g ≠ 0) (hu : u = (g⁻¹)^2)
    (h : v^2 + u^4 ≠ 0) :
    (-2*c*u) • horizontal v u * D g =
      E g c + D g * ((4*c*(v/u^2)) • coefficient (v/u^2)) := by
  have hn : u ≠ 0 := hu.symm ▸ pow_ne_zero _ (inv_ne_zero hg)
  have h₁ : (1:ℂ) + (v/u^2)^2 = (v^2 + u^4) / u^4 := by field_simp; ring
  unfold coefficient
  rw [h₁]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D,E,horizontal,numerator,Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp <;> rw [hu] <;> field_simp <;> ring

theorem gauge_vertical {v u g d : ℂ} (hg : g ≠ 0) (hu : u = (g⁻¹)^2) (hs : u^2 = 1) :
    d • vertical u v * D g = D g * (d • coefficient v) := by
  have hf : u^4 = 1 := by rw [show 4 = 2*2 from rfl,pow_mul,hs,one_pow]
  have hh : u^3 = u := by rw [pow_succ,hs,one_mul]
  unfold vertical
  rw [hf,hh,add_comm (v^2) 1]
  subst u
  have hg4 : g^4 = 1 := by rw [inv_pow,inv_pow,inv_eq_one] at hs; exact (pow_mul g 2 2).trans hs
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D,coefficient,numerator,Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp
  ring_nf
  simp [hg4]

theorem mon_gauge {A B G G' : ℝ → M} (ha : ContinuousOn A Picard.I)
    (hb : ContinuousOn B Picard.I)
    (hd : ∀ t ∈ Picard.I, HasDerivAt G (G' t) t)
    (hg : ∀ t ∈ Picard.I, A t * G t = G' t + G t * B t) :
    mon A * G 0 = G 1 * mon B := by
  have h := fundamental_solves hb
  have hw (t) (ht : t ∈ Picard.I) :
      HasDerivAt (fun s => G s * fundamental B s) (A t * (G t * fundamental B t)) t := by
    rw [← mul_assoc,hg t ht,add_mul,mul_assoc]
    exact (hd t ht).mul (h.2 t ht)
  have he := mon_mul (U := fun s => G s * fundamental B s) ha hw
  rw [h.1,mul_one] at he
  exact he

end Stability.Period.Pole
