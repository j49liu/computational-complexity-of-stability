import Stability.Section06.PeriodChart

/-! # One rational formula on both branches

The factor A = 1 - 2kV has no zeros on the curve. Multiplying by A
eliminates the apparent poles of r dF/F. The second component then
uses only the first component, β, and polynomial factors. -/
noncomputable section
namespace Stability.Period.Extension
open Filter Topology

def A (k v : ℝ) := 1 - 2*k*v
def H (u v du dv : ℝ) := (v*dv + 2*u^3*du)/(v^2+u^4)
def beta (u v du dv : ℝ) := (v*du - u*dv/2)/(v^2+u^4)

def first (r k y u v dr dy du dv : ℝ) := (r*dy - 4*y*dr - r*y*H u v du dv) / A k v

def second (r k y u v dr dy du dv : ℝ) :=
  k*u^3*first r k y u v dr dy du dv + r*u^2*y*beta u v du dv

variable {r k y u v z : ℝ}

theorem A_sq (h : curve u v y k) :
    A k v ^ 2 = y^2 + 4*k^2*(v^2+u^4) := by
  rw [h,A]
  ring

theorem A_ne (h : curve u v y k) (hp : 0 < v^2+u^4) : A k v ≠ 0 := by
  by_cases hk : k = 0
  · simp [A,hk]
  have hs : 0 < A k v ^ 2 := by rw [A_sq h]; positivity
  exact fun he => by simp [he] at hs

theorem sections (y u v dy du dv : ℝ) :
    first 0 0 y u v 0 dy du dv = 0 ∧ second 0 0 y u v 0 dy du dv = 0 := by
  simp [first,second]

def Tangent (r k y u v dr dy du dv : ℝ) :=
  r*y*dy = -8*k*(v+2*k*u^4)*dr - 2*r*k*dv - 8*r*k^2*u^3*du

variable {dr dy du dv dz : ℝ}

theorem tangent_of_path {R Y U V : ℝ → ℝ} {t c : ℝ}
    (hr : HasDerivAt R dr t) (hy : HasDerivAt Y dy t)
    (hu : HasDerivAt U du t) (hv : HasDerivAt V dv t)
    (h : ∀ᶠ s in 𝓝 t, curve (U s) (V s) (Y s) (R s ^ 4 / c)) :
    Tangent (R t) (R t ^ 4 / c) (Y t) (U t) (V t) dr dy du dv := by
  have hk := (hr.pow 4).div_const c
  have hd := (((hk.const_mul 4).mul hv).const_sub 1).sub
    (((hk.pow 2).const_mul 4).mul (hu.pow 4))
  have he := (hy.pow 2).unique (hd.congr_of_eventuallyEq h)
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one] at he
  unfold Tangent
  linear_combination R t / 2 * he

theorem first_product (hc : curve u v y k) (hp : 0 < v^2+u^4)
    (ht : Tangent r k y u v dr dy du dv) :
    (A k v+y)*first r k y u v dr dy du dv =
      r*dy - 4*(1+y)*dr - 2*k*r*dv - r*(A k v+y)*H u v du dv := by
  have hn := A_ne hc hp
  unfold first
  rw [← mul_div_assoc,div_eq_iff hn]
  have hh : (v^2+u^4)*H u v du dv = v*dv+2*u^3*du := by
    unfold H
    field_simp
  unfold Tangent at ht
  change y^2 = _ at hc
  unfold A
  linear_combination ht - (4*dr+r*H u v du dv)*hc + 4*r*k^2*hh

theorem first_original (hc : curve u v y k) (hp : 0 < v^2+u^4)
    (hk : 0 < k) (hz : z = (1+y)/(2*k))
    (ht : Tangent r k y u v dr dy du dv)
    (hd : 2*k*r*dz = r*dy - 4*(1+y)*dr) :
    first r k y u v dr dy du dv = r*((dz-dv)/(z-v) - H u v du dv) := by
  have hn := (forcing_positive hc hk hp hz).2
  have h : A k v+y = 2*k*(z-v) := by
    unfold A
    linarith [(eq_div_iff (by positivity : 2*k ≠ 0)).mp hz]
  apply mul_left_cancel₀ (show 0 < A k v+y by rw [h]; positivity).ne'
  rw [first_product hc hp ht,← hd,h]
  field_simp

theorem second_original (hc : curve u v y k) (hp : 0 < v^2+u^4)
    (hk : 0 < k) (hz : z = (1+y)/(2*k))
    (ht : Tangent r k y u v dr dy du dv)
    (hd : 2*k*r*dz = r*dy - 4*(1+y)*dr) :
    second r k y u v dr dy du dv =
      r*u^2*((u*dz-2*z*du)/(z^2+u^4) + beta u v du dv) := by
  obtain ⟨hE,hF⟩ := forcing_positive hc hk hp hz
  have hf := forcing_identity hc hk.ne' hz
  have he : (z^2+u^4)*(y-1) = -2*(z*v+u^4) := by
    rw [show y = 2*k*z-1 by linarith [(eq_div_iff (by positivity : 2*k ≠ 0)).mp hz]]
    linear_combination -2*z*hf
  have h₁ : (u*dv-2*z*du)/(z^2+u^4) + u*k*H u v du dv =
      (y-1) * beta u v du dv := by
    unfold H beta
    field_simp
    linear_combination -u*(v*dv+2*u^3*du)*2*hf - (2*v*du-u*dv)*he
  have h₂ : k*((dz-dv)/(z-v)) = (dz-dv)/(z^2+u^4) := by rw [hf]; field_simp
  unfold second
  rw [first_original hc hp hk hz ht hd]
  linear_combination r*u^3*h₂ - r*u^2*h₁

end Stability.Period.Extension
