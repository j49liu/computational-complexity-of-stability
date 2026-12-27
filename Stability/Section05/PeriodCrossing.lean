import Stability.Section05.PeriodGauge

/-! # Crossing the axis at fixed height

A horizontal line and its clockwise semicircular replacement lie in
the closed unit disk. The matrix one-form is analytic throughout this
disk at heights ±2. The resulting complex transport is therefore that
of the real segment. -/
noncomputable section
namespace Stability.Period.Pole
open Set Real
open scoped Matrix.Norms.Operator

def straight (a : ℂ) (t : ℝ) : ℂ := a * (1 - 2*t)
def bend (a : ℂ) (t : ℝ) := a * (phase t)⁻¹
def bendV (a : ℂ) (t : ℝ) := -2*(turn/4)*bend a t
def sheet (g : ℂ) (t : ℝ) := g * Complex.exp ((turn/4)*t)

theorem phase_ne (t : ℝ) : phase t ≠ 0 := Complex.exp_ne_zero _

theorem straight_arc (a : ℂ) : Arc (straight a) (fun _ => -2*a) := by
  refine ⟨fun t => ?_,continuous_const⟩
  convert! ((((hasDerivAt_id' t).ofReal_comp).const_mul 2).const_sub 1).const_mul a using 1
  push_cast
  ring

theorem bend_arc (a : ℂ) : Arc (bend a) (bendV a) := by
  have hd (t : ℝ) : HasDerivAt (bend a) (bendV a t) t := by
    have hp : HasDerivAt phase (phase t * ((π:ℂ)*Complex.I)) t := by
      convert! (((hasDerivAt_id' t).const_mul π).ofReal_comp.mul_const Complex.I).cexp using 1
      simp [phase]
    convert! (hp.inv (phase_ne t)).const_mul a using 1
    unfold bendV bend turn
    have hn := phase_ne t
    field_simp
    ring
  exact ⟨hd,continuous_const.mul (continuous_iff_continuousAt.mpr
    (fun t => (hd t).continuousAt))⟩

theorem sheet_deriv (g : ℂ) (t : ℝ) :
    HasDerivAt (sheet g) (turn/4*sheet g t) t := by
  convert! (((hasDerivAt_id' t).ofReal_comp.const_mul (turn/4)).cexp).const_mul g using 1
  unfold sheet
  push_cast
  ring

theorem sheet_one (g : ℂ) : sheet g 1 = g * Complex.I := by
  rw [sheet,Complex.ofReal_one,mul_one,show turn/4 = (π:ℂ)/2*Complex.I by unfold turn; ring,
    Complex.exp_pi_div_two_mul_I]

theorem sheet_square (g : ℂ) (t : ℝ) : bend ((g⁻¹)^2) t = ((sheet g t)⁻¹)^2 := by
  rw [sheet,mul_inv,mul_pow,inv_pow (Complex.exp _),pow_two (Complex.exp _),← Complex.exp_add]
  rw [show turn/4*t+turn/4*t = ((π*t:ℝ):ℂ)*Complex.I by
    unfold turn; push_cast; ring]
  rfl

theorem unit_norm {a : ℂ} (ha : a^2 = 1) : ‖a‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [← norm_pow,ha]; simp)

theorem bend_norm {a : ℂ} (ha : a^2 = 1) (t : ℝ) : ‖bend a t‖ = 1 := by
  rw [bend,norm_mul,unit_norm ha,norm_inv,phase_norm,inv_one,mul_one]

theorem disk_safe {e u : ℂ} (he : e^2 = 1) (hu : ‖u‖ ≤ 1) :
    (2*e)^2 + u^4 ≠ 0 := by
  intro h
  have hh := congrArg norm (eq_neg_of_add_eq_zero_left h)
  rw [norm_pow,norm_mul,unit_norm he,norm_neg,norm_pow] at hh
  have hk : ‖u‖^4 ≤ 1 := pow_le_one₀ (norm_nonneg u) hu
  norm_num at hh
  linarith

theorem blend_safe {e a : ℂ} (he : e^2 = 1) (ha : a^2 = 1)
    (s : ℝ) (hs : s ∈ Picard.I) (t : ℝ) (ht : t ∈ Picard.I) :
    AnalyticAt ℂ (horizontal (2*e)) (blend (straight a t) (bend a t) s) := by
  apply horizontal_analytic
  apply disk_safe he
  have h₁ : ‖straight a t‖ ≤ 1 := by
    rw [straight,norm_mul,unit_norm ha,one_mul,
      show (1:ℂ) - 2*t = ((1-2*t:ℝ):ℂ) by push_cast; rfl,
      Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith [ht.1,ht.2]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,bend_norm ha,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hs.1,abs_of_nonneg (sub_nonneg.mpr hs.2)]
  nlinarith [hs.2]

def across (a e : ℂ) := mon (fun t => (-2*a) • horizontal (2*e) (straight a t))
def bent (a e : ℂ) (t : ℝ) := bendV a t • horizontal (2*e) (bend a t)

theorem deformation {a e : ℂ} (ha : a^2 = 1) (he : e^2 = 1) :
    across a e = mon (bent a e) := by
  have h := (straight_arc a).linked_general (horizontal (2*e)) (bend_arc a) (blend_safe he ha)
  have h₀ : straight a 0 = bend a 0 := by simp [straight,bend,phase]
  have h₁ : straight a 1 = bend a 1 := by simp [straight,bend,phase,Complex.exp_pi_mul_I]; ring
  have h' (x : ℂ) : edgeWith (horizontal (2*e)) x x = fun _ => 0 := by
    funext r; simp [edgeWith]
  rw [h₀,h₁,h',h'] at h
  have hm := h.fixed
  unfold interpolateWith at hm
  simp only [blend,Complex.ofReal_zero,Complex.ofReal_one,sub_zero,one_mul,zero_mul,add_zero,sub_self,zero_add] at hm
  exact hm

end Stability.Period.Pole
