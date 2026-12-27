import Mathlib

/-! # Curvature identities in the (u,V,Z) chart of Section 5

The partial derivatives below are Lean's real derivatives. We take the
columns of B/r and use the logarithmic derivative of r to recover the
contribution from the prefactor. The coordinate Z, hence also E and
F, is local to one oval. -/
noncomputable section
namespace Stability.Period.Flat
open Matrix

/-- Coefficient of du in M. -/
def Mu (u v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let p := v^2 + u^4
  !![ -(u^3/2)/p, v/p; (u^2*v/4)/p, (u^3/2)/p ]

/-- Coefficient of dV in M. The coefficient of dZ vanishes. -/
def Mv (u v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let p := v^2 + u^4
  !![ -(v/4)/p, -(u/2)/p; -(u^3/8)/p, (v/4)/p ]

theorem trace_zero (u v : ℝ) :
    (Mu u v).trace = 0 ∧ (Mv u v).trace = 0 := by
  simp [Mu,Mv,trace_fin_two,neg_div]

set_option maxHeartbeats 800000 in
/-- dM=M∧M. Only the du∧dV component can be nonzero. -/
theorem linear {u v : ℝ} (hp : v^2 + u^4 ≠ 0) (i j : Fin 2) :
    deriv (fun t => Mv t v i j) u - deriv (fun t => Mu u t i j) v =
      (Mu u v * Mv u v - Mv u v * Mu u v) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [Mu,Mv] <;>
    simp (disch := first | assumption | fun_prop)
      [deriv_fun_div,deriv_div_const] <;>
    field_simp <;> ring


/-- The three columns of B/r. -/
def Bu (u v z : ℝ) : Fin 2 → ℝ :=
  ![-(2*u^3)/(v^2+u^4), v*u^2/(v^2+u^4) - 2*z*u^2/(z^2+u^4)]

def Bv (u v z : ℝ) : Fin 2 → ℝ :=
  ![-1/(z-v)-v/(v^2+u^4), -(u^3/2)/(v^2+u^4)]

def Bz (u v z : ℝ) : Fin 2 → ℝ :=
  ![1/(z-v), u^3/(z^2+u^4)]

/-- Components of dr/r from r⁴=c(Z−V)/(Z²+u⁴). -/
def Lu (u z : ℝ) := -u^3/(z^2+u^4)
def Lv (v z : ℝ) := -(1/(z-v))/4
def Lz (u v z : ℝ) := (1/(z-v) - 2*z/(z^2+u^4))/4

set_option maxHeartbeats 800000 in
theorem affine_uv {u v z : ℝ} (hp : v^2+u^4 ≠ 0)
    (he : z^2+u^4 ≠ 0) (hd : z-v ≠ 0) (i : Fin 2) :
    deriv (fun t => Bv t v z i) u - deriv (fun t => Bu u t z i) v +
      Lu u z * Bv u v z i - Lv v z * Bu u v z i =
      (Mu u v *ᵥ Bv u v z - Mv u v *ᵥ Bu u v z) i := by
  fin_cases i <;> simp [Bu,Bv,Lu,Lv,Mu,Mv] <;>
    simp (disch := first | assumption | fun_prop)
      [deriv_fun_div,deriv_div_const] <;> field_simp <;> ring

set_option maxHeartbeats 800000 in
theorem affine_uz {u v z : ℝ} (hp : v^2+u^4 ≠ 0)
    (he : z^2+u^4 ≠ 0) (hd : z-v ≠ 0) (i : Fin 2) :
    deriv (fun t => Bz t v z i) u - deriv (fun t => Bu u v t i) z +
      Lu u z * Bz u v z i - Lz u v z * Bu u v z i =
      (Mu u v *ᵥ Bz u v z) i := by
  fin_cases i <;> simp [Bu,Bz,Lu,Lz,Mu] <;>
    (try simp (disch := first | assumption | fun_prop)
      [deriv_fun_div]) <;> field_simp <;> ring

set_option maxHeartbeats 800000 in
theorem affine_vz {u v z : ℝ} (hp : v^2+u^4 ≠ 0)
    (he : z^2+u^4 ≠ 0) (hd : z-v ≠ 0) (i : Fin 2) :
    deriv (fun t => Bz u t z i) v - deriv (fun t => Bv u v t i) z +
      Lv v z * Bz u v z i - Lz u v z * Bv u v z i =
      (Mv u v *ᵥ Bz u v z) i := by
  fin_cases i <;> simp [Bv,Bz,Lv,Lz,Mv] <;>
    (try simp (disch := first | assumption | fun_prop)
      [deriv_fun_div]) <;> field_simp <;> ring


open Filter Topology

/-- Recover the derivative of the radial factor without selecting a branch
of a fourth root. The same proof works for both values of c. -/
theorem radius_derivative {r F E : ℝ → ℝ} {dr dF dE t c : ℝ}
    (hr : HasDerivAt r dr t) (hf : HasDerivAt F dF t) (he : HasDerivAt E dE t)
    (hr0 : r t ≠ 0) (hf0 : F t ≠ 0) (he0 : E t ≠ 0)
    (hc : ∀ᶠ s in 𝓝 t, (r s)^4 * E s = c * F s) :
    dr = r t * (dF / F t - dE / E t) / 4 := by
  have hval := hc.self_of_nhds
  have hder := ((hr.pow 4).mul he).congr_of_eventuallyEq
    (show (fun s => c * F s) =ᶠ[𝓝 t] (fun s => (r s)^4 * E s) from Filter.EventuallyEq.symm hc)
  have h := hder.unique (hf.const_mul c)
  simp only [Nat.cast_ofNat, Nat.reduceSub,Pi.pow_apply] at h
  field_simp
  apply mul_left_cancel₀ (pow_ne_zero 3 hr0)
  linear_combination F t * h - dF * hval


/-- Along an arbitrary differentiable path, the three functions L
really are the coefficients of the logarithmic derivative. -/
theorem log_derivative {r u v z : ℝ → ℝ} {dr du dv dz t c : ℝ}
    (hr : HasDerivAt r dr t) (hu : HasDerivAt u du t)
    (hv : HasDerivAt v dv t) (hz : HasDerivAt z dz t)
    (hr0 : r t ≠ 0) (hf0 : z t-v t ≠ 0) (he0 : z t^2+u t^4 ≠ 0)
    (hc : ∀ᶠ s in 𝓝 t, (r s)^4 * (z s^2+u s^4) = c * (z s-v s)) :
    dr = r t * (Lu (u t) (z t) * du + Lv (v t) (z t) * dv +
               Lz (u t) (v t) (z t) * dz) := by
  have h := radius_derivative hr (hz.sub hv) ((hz.pow 2).add (hu.pow 4))
    hr0 hf0 he0 hc
  simp only [Pi.sub_apply,Pi.add_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub] at h
  rw [h]
  unfold Lu Lv Lz
  ring

/-- A coordinate component of dB=M∧B, after reinstating the factor r.
The derivative equation for r can be obtained from log_derivative. -/
theorem multiply_back {rx ry b a : ℝ → ℝ} {x y l m t : ℝ}
    (hr : rx x = ry y) (hrx : HasDerivAt rx (rx x*l) x)
    (hry : HasDerivAt ry (ry y*m) y)
    (hb : DifferentiableAt ℝ b x) (ha : DifferentiableAt ℝ a y)
    (h : deriv b x - deriv a y + l*b x - m*a y = t) :
    deriv (fun s => rx s * b s) x - deriv (fun s => ry s * a s) y = rx x*t := by
  rw [deriv_fun_mul hrx.differentiableAt hb, deriv_fun_mul hry.differentiableAt ha,
    hrx.deriv,hry.deriv,← hr,← h]
  ring

/-- Gauge identities for the single-variable form N. The square root
enters M only through u and du/(2u), so no branch needs to be fixed. -/
theorem gauge {u v du dv : ℝ} (hu : u ≠ 0) (hp : v^2+u^4 ≠ 0) :
    let t := v/u^2
    let dt := (dv*u - 2*v*du)/u^3
    let α := (v*dv+2*u^3*du)/(4*(v^2+u^4))
    let β := (v*du-u*dv/2)/(v^2+u^4)
    α = du/(2*u) + t*dt/(4*(1+t^2)) ∧
    β = -dt/(2*u*(1+t^2)) ∧
    u^2*β/4 = -(u*dt)/(8*(1+t^2)) := by
  dsimp only
  rw [show 1+(v/u^2)^2 = (v^2+u^4)/u^4 by field_simp; ring]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

end Stability.Period.Flat
