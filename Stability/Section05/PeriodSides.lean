import Stability.Section05.PeriodCrossing

/-! # Gauge transport along each side of a rectangle -/
noncomputable section
namespace Stability.Period.Pole
open Set Real
open scoped Matrix.Norms.Operator

def large (e : ℂ) (t : ℝ) := e * circle 2 t
def full (e : ℂ) (t : ℝ) := (turn * large e t) • coefficient (large e t)

theorem large_cont (e : ℂ) : Continuous (large e) :=
  continuous_const.mul (continuous_iff_continuousAt.mpr
    (fun t => (circle_deriv 2 t).continuousAt))

theorem full_cont {e : ℂ} (he : e ^ 2 = 1) : ContinuousOn (full e) Picard.I := by
  intro t _
  have hn : 1 + large e t ^ 2 ≠ 0 := by
    intro h
    have hp := norm_root (eq_neg_of_add_eq_zero_right h)
    rw [large,norm_mul,unit_norm he,radius (by norm_num)] at hp
    norm_num at hp
  exact ((continuousAt_const.mul (large_cont e).continuousAt).smul
    ((coefficient_analytic hn).continuousAt.comp (f := large e)
      (large_cont e).continuousAt)).continuousWithinAt

theorem full_mon {e : ℂ} (he : e ^ 2 = 1) : mon (full e) = semi (-e) * semi e := by
  have h (d : ℂ) (s t : ℝ) (h : large e s = outer d t) :
      (2:ℝ)⁻¹ • full e s = pull (outer d) (outerV d) t := by
    rw [full,h,pull,outerV,← Complex.coe_smul,smul_smul]
    congr 1
    unfold turn
    push_cast
    ring
  have h₁ : firstHalf (full e) = pull (outer e) (outerV e) := by
    funext t
    apply h
    rw [large,first_circle,outer,outer]
    ring
  have h₂ : lastHalf (full e) = pull (outer (-e)) (outerV (-e)) := by
    funext t
    apply h
    rw [large,last_circle,outer,outer]
    ring
  rw [← halves (full_cont he),h₁,h₂]
  rfl

theorem bend_coordinate {a : ℂ} (ha : a^2 = 1) (e : ℂ) (t : ℝ) :
    2*e / (bend a t)^2 = large e t := by
  rw [bend,mul_pow,ha,one_mul,inv_pow,div_inv_eq_mul,phase_sq,large,circle,circle]
  push_cast
  ring

theorem across_gauge {a e g : ℂ} (hg : g ≠ 0) (hu : a = (g⁻¹)^2)
    (ha : a^2 = 1) (he : e^2 = 1) :
    across a e * D g = D (g * Complex.I) * (semi (-e) * semi e) := by
  have hc : ContinuousOn (bent a e) Picard.I := by
    intro t _
    have hj := horizontal_analytic (disk_safe he (bend_norm ha t).le)
    exact ((bend_arc a).cont.continuousAt.smul
      (hj.continuousAt.comp (f := bend a) (bend_arc a).path.continuousAt)).continuousWithinAt
  have hn (t) : sheet g t ≠ 0 := mul_ne_zero hg (Complex.exp_ne_zero _)
  have hd (t) (_ : t ∈ Picard.I) := D_deriv (sheet_deriv g t) (hn t)
  have h (t) (_ : t ∈ Picard.I) :
      bent a e t * D (sheet g t) = E (sheet g t) (turn/4) + D (sheet g t) * full e t := by
    have hh := gauge_horizontal (c := turn/4) (hn t)
      (show bend a t = ((sheet g t)⁻¹)^2 by rw [hu,sheet_square])
      (disk_safe he (bend_norm ha t).le)
    rw [bend_coordinate ha,show 4 * (turn/4) = turn by ring] at hh
    exact hh
  have hm := mon_gauge (G := fun t => D (sheet g t)) (G' := fun t => E (sheet g t) (turn/4))
    hc (full_cont he) hd h
  rw [show sheet g 0 = g by simp [sheet],sheet_one,full_mon he,← deformation ha he] at hm
  exact hm

def side (a : ℂ) (p v : ℝ → ℂ) (t : ℝ) := v t • vertical a (p t)

theorem side_gauge {a g : ℂ} (hg : g ≠ 0) (hu : a = (g⁻¹)^2)
    (ha : a^2 = 1) {p v : ℝ → ℂ} (hp : Arc p v)
    (hn : ∀ t ∈ Picard.I, 1 + p t ^ 2 ≠ 0) :
    mon (side a p v) * D g = D g * mon (pull p v) := by
  have hv : Continuous (fun t => (!![-p t/4,-a/2; -a^3/8,p t/4] : M)) := by
    have hc := hp.path
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  have hc : ContinuousOn (side a p v) Picard.I := by
    intro t ht
    have hf : a^4 = 1 := by rw [show 4 = 2*2 from rfl,pow_mul,ha,one_pow]
    have h0 : p t ^ 2 + a ^ 4 ≠ 0 := by rw [hf,add_comm]; exact hn t ht
    exact (hp.cont.continuousAt.smul ((((hp.path.continuousAt.pow 2).add continuousAt_const).inv₀ h0
      ).smul hv.continuousAt)).continuousWithinAt
  apply mon_gauge (G := fun _ => D g) (G' := fun _ => 0) hc (hp.pull hn)
  · exact fun t _ => hasDerivAt_const t _
  intro t _
  rw [zero_add]
  exact gauge_vertical hg hu ha

end Stability.Period.Pole
