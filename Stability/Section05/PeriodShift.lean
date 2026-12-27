import Stability.Section05.PeriodBranch
import Stability.Section05.PeriodPrimitive
import Stability.Section05.PeriodGenerators

/-! # Moving the reference point off the zero sections

Integrate the radial coefficients on the negative branch. The
resulting periodic vector is a particular solution along the circle,
so the return map is conjugate to the homogeneous one by translation. -/
noncomputable section
namespace Stability.Period.Branch
open Set Real Extension

def U (t : ℝ) := sin (2*π*t)
def V (t : ℝ) := cos (2*π*t)
def dU (t : ℝ) := 2*π*V t
def dV (t : ℝ) := -2*π*U t
def K (c r : ℝ) := r^4/c
def height (c t r : ℝ) := Y (K c r) (U t) (V t)
def h (t : ℝ) := H (U t) (V t) (dU t) (dV t)
def b (t : ℝ) := beta (U t) (V t) (dU t) (dV t)

def B₁ (c t r : ℝ) := T₁ r (K c r) (U t) (height c t r) (h t) (b t)
def B₂ (c t r : ℝ) := T₂ r (K c r) (U t) (height c t r) (h t) (b t)

def F₁ (c t r : ℝ) := S₁ (height c t r)
def F₂ (c t r : ℝ) := S₂ (K c r) (U t) (height c t r)
def G₁ (c t r : ℝ) := dS₁ (K c r) (U t) (V t) (height c t r) (dU t) (dV t)
def G₂ (c t r : ℝ) := dS₂ (K c r) (U t) (V t) (height c t r) (dU t) (dV t)

def P₁ (c R t : ℝ) := ∫ r in (0:ℝ)..R, F₁ c t r
def P₂ (c R t : ℝ) := ∫ r in (0:ℝ)..R, F₂ c t r

structure Small (c R : ℝ) : Prop where
  pos : 0 < c
  radius : 0 ≤ R
  size : R^4/c ≤ 1/8

variable {c R : ℝ}

theorem Small.safe (hs : Small c R) (t : ℝ) {r : ℝ} (hr : r ∈ Icc 0 R) :
    0 < disc (K c r) (U t) (V t) := by
  have hc := hs.pos
  have hk : 0 ≤ K c r := by unfold K; positivity
  have hb : K c r ≤ 1/8 :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hr.1 hr.2 4) hc.le).trans hs.size
  have hv : K c r * V t ≤ K c r := mul_le_of_le_one_right hk (cos_le_one _)
  have hu : U t ^ 4 ≤ 1 := by
    rw [← (show Even 4 by decide).pow_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_sin_le_one _)
  have hh := mul_le_of_le_one_right (sq_nonneg (K c r)) hu
  unfold disc
  nlinarith

theorem Small.nonzero (hs : Small c R) (t : ℝ) {r : ℝ} (hr : r ∈ Icc 0 R) :
    height c t r ≠ 0 := Y_ne (hs.safe t hr)

theorem U_deriv (t : ℝ) : HasDerivAt U (dU t) t := by
  convert! ((hasDerivAt_id' t).const_mul (2*π)).sin using 1
  unfold dU V
  ring

theorem V_deriv (t : ℝ) : HasDerivAt V (dV t) t := by
  convert! ((hasDerivAt_id' t).const_mul (2*π)).cos using 1
  unfold dV U
  ring

theorem height_cont (c : ℝ) : Continuous (fun z : ℝ × ℝ => height c z.1 z.2) := by
  unfold height Y K disc U V
  fun_prop

theorem Small.smooth (hs : Small c R) :
    SmoothStrip R (F₁ c) ∧ SmoothStrip R (F₂ c) ∧
    SmoothStrip R (G₁ c) ∧ SmoothStrip R (G₂ c) := by
  have hv : Continuous (fun x : ℝ × ℝ => U x.1) := by unfold U; fun_prop
  have hh : Continuous (fun x : ℝ × ℝ => dU x.1) := by unfold dU V; fun_prop
  have hg : Continuous (fun x : ℝ × ℝ => dV x.1) := by unfold dV U; fun_prop
  have hk : Continuous (fun x : ℝ × ℝ => K c x.2) := by unfold K; fun_prop
  have hy := height_cont c
  refine ⟨?_,?_,?_,?_⟩ <;> intro t r hr <;>
    simp only [F₁,F₂,G₁,G₂,S₁,S₂,dS₂,dS₁] <;>
    fun_prop (disch := first | exact hs.nonzero t hr | exact pow_ne_zero _ (hs.nonzero t hr))

theorem Small.dtime (hs : Small c R) (t r : ℝ) (hr : r ∈ Icc 0 R) :
    HasDerivAt (fun s => F₁ c s r) (G₁ c t r) t ∧
    HasDerivAt (fun s => F₂ c s r) (G₂ c t r) t :=
  time (U_deriv t) (V_deriv t) (hs.safe t hr)

theorem coefficients (t : ℝ) :
    (baseLaw t).a = -h t / 4 ∧ (baseLaw t).b = b t ∧
      (baseLaw t).c = U t^2*b t/4 := by
  unfold baseLaw h H b beta dV dU U V
  simp only [div_mul_eq_div_div]
  constructor
  · ring
  constructor <;> ring

theorem Small.dradial (hs : Small c R) (t r : ℝ) (hr : r ∈ Icc 0 R) :
    HasDerivAt (B₁ c t) (G₁ c t r -
      ((baseLaw t).a*F₁ c t r + (baseLaw t).b*F₂ c t r)) r ∧
    HasDerivAt (B₂ c t) (G₂ c t r -
      ((baseLaw t).c*F₁ c t r + (-(baseLaw t).a)*F₂ c t r)) r := by
  obtain ⟨ha,hb,hc⟩ := coefficients t
  rw [ha,hb,hc]
  have hk : HasDerivAt (K c) (4*r^3/c) r := by
    unfold K
    simpa using ((hasDerivAt_id' r).pow 4).div_const c
  obtain ⟨h₁,h₂⟩ := velocities (u := U t) (v := V t) (du := dU t) (dv := dV t)
    (denominator t) rfl rfl
  exact radial hk (by unfold K; ring) (hs.safe t hr) h₁ h₂

theorem Small.primitive (hs : Small c R) (t : ℝ) :
    HasDerivAt (P₁ c R) ((baseLaw t).lin₁ (P₁ c R t) (P₂ c R t) + B₁ c t R) t ∧
    HasDerivAt (P₂ c R) ((baseLaw t).lin₂ (P₁ c R t) (P₂ c R t) + B₂ c t R) t := by
  obtain ⟨h₁,h₂,g₁,g₂⟩ := hs.smooth
  have hx := h₁.int hs.radius t
  have hy := h₂.int hs.radius t
  constructor
  · exact radial_primitive hs.radius h₁ g₁ (fun u r h => (hs.dtime u r h).1) t hx hy
      (T := B₁ c t) (by simp [B₁,T₁]) (fun r h => (hs.dradial t r h).1)
  rw [Law.lin₂,sub_eq_add_neg,← neg_mul]
  exact radial_primitive hs.radius h₂ g₂ (fun u r h => (hs.dtime u r h).2) t hx hy
    (T := B₂ c t) (by simp [B₂,T₂,T₁]) (fun r h => (hs.dradial t r h).2)

theorem endpoints (c R : ℝ) : P₁ c R 1 = P₁ c R 0 ∧ P₂ c R 0 = 0 ∧ P₂ c R 1 = 0 := by
  simp [P₁,P₂,F₁,F₂,S₂,height,U,V]

end Stability.Period.Branch
