import Stability.AppendixD.Geometry.Basic

/-!
# Independent choice of radius, invariant and doubled angles

The angles in `point` are ordinary angles. Taking their halves realizes
any prescribed pair of doubled angles.
-/
noncomputable section
namespace Stability.Isolation.Geometry
open Real

def circle (r t : ℝ) : Fin 2 → ℝ := ![r*cos t,r*sin t]

def point (z w t p : ℝ) : State := (circle z t,circle w p)

@[simp] theorem Z_point (z w t p : ℝ) : Z (point z w t p) = z^2 := by
  simp [point,Z,circle,mul_pow,← mul_add,cos_sq_add_sin_sq]

@[simp] theorem W_point (z w t p : ℝ) : W (point z w t p) = w^2 := by
  simp [point,W,circle,mul_pow,← mul_add,cos_sq_add_sin_sq]

theorem X_point (z w t p : ℝ) : X (point z w t p) = z^2 + w^2 := by simp [X]

theorem s_point {z w : ℝ} (t p c : ℝ) (hz : z ≠ 0) :
    s c (point z w t p) = c*((z^2-w^2)/(z^2+w^2))^2 := by
  have hx : point z w t p ≠ 0 := by
    have hp := Z_point z w t p
    intro h
    rw [h,Z_zero] at hp
    exact hz (sq_eq_zero_iff.mp hp.symm)
  rw [s_ratio c hx,X_point,Z_point,W_point]

theorem doubled {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ((circle r (t/2) 0)^2-(circle r (t/2) 1)^2)/r^2 = cos t ∧
    (2*circle r (t/2) 0*circle r (t/2) 1)/r^2 = sin t := by
  have hc := cos_two_mul' (t/2)
  have hs := sin_two_mul (t/2)
  rw [mul_div_cancel₀ _ two_ne_zero] at hc hs
  simp [circle,hc,hs]
  constructor <;> field_simp

/-- For every positive squared radius and interior value of the parameter
one can prescribe the two arguments freely. -/
theorem choose_moduli {c u R : ℝ} (hc : 0 < c) (hu : 0 < u) (hu' : u < c) (hR : 0 < R) :
    ∃ z w : ℝ, 0 < z ∧ 0 < w ∧ ∀ t p,
      X (point z w t p) = R ∧ s c (point z w t p) = u := by
  let v := √(u/c)
  have hv : 0 < v := by unfold v; positivity
  have hv' : v < 1 := by
    have hv2 : v^2 = u/c := sq_sqrt (by positivity)
    nlinarith [(div_lt_one hc).mpr hu']
  let z := √(R*(1+v)/2)
  let w := √(R*(1-v)/2)
  have hz : 0 < z := by unfold z; positivity
  have hw : 0 < w := by unfold w; have := sub_pos.mpr hv'; positivity
  have hz' : z^2 = R*(1+v)/2 := sq_sqrt (by positivity)
  have hw' : w^2 = R*(1-v)/2 := sq_sqrt (by have := sub_pos.mpr hv'; positivity)
  have hsum : z^2 + w^2 = R := by rw [hz',hw']; ring
  have hsub : z^2 - w^2 = R*v := by rw [hz',hw']; ring
  refine ⟨z,w,hz,hw,fun t p => ⟨(X_point z w t p).trans hsum,?_⟩⟩
  rw [s_point _ _ _ hz.ne',hsub,hsum,mul_div_cancel_left₀ _ hR.ne',
    show v^2 = u/c from sq_sqrt (by positivity),mul_div_cancel₀ _ hc.ne']

theorem circle_deriv {t A B r p : ℝ} {f g : ℝ → ℝ}
    (hr : HasDerivAt f (A*r) t) (hp : HasDerivAt g B t) (hf : f t = r) (hg : g t = p) :
    HasDerivAt (fun v => circle (f v) (g v)) (rotor A B (circle r p)) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivAt (fun v => f v * cos (g v)) (A*(r*cos p)-B*(r*sin p)) t
    convert hr.mul hp.cos using 1
    rw [hf,hg]
    ring
  · change HasDerivAt (fun v => f v * sin (g v)) (A*(r*sin p)+B*(r*cos p)) t
    convert hr.mul hp.sin using 1
    rw [hf,hg]
    ring

theorem point_deriv {z w θ φ : ℝ → ℝ} {t A B C : ℝ}
    (hz : HasDerivAt z (A*z t) t) (hw : HasDerivAt w (A*w t) t)
    (hθ : HasDerivAt θ B t) (hφ : HasDerivAt φ C t) :
    HasDerivAt (fun v => point (z v) (w v) (θ v) (φ v))
      (rotate A B C (point (z t) (w t) (θ t) (φ t))) t :=
  (circle_deriv hz hθ rfl rfl).prodMk (circle_deriv hw hφ rfl rfl)

theorem circle_cover (z : Fin 2 → ℝ) :
    ∃ t : ℝ, circle (√(z 0 ^ 2 + z 1 ^ 2)) t = z := by
  let u : ℂ := ⟨z 0,z 1⟩
  have h : ‖u‖ = √(z 0 ^ 2 + z 1 ^ 2) := by
    rw [Complex.norm_def,Complex.normSq_apply]
    simp [u,sq]
  refine ⟨Complex.arg u,?_⟩
  rw [← h]
  funext i
  fin_cases i
  · change ‖u‖ * cos u.arg = u.re
    simp
  · change ‖u‖ * sin u.arg = u.im
    simp

theorem point_cover (x : State) :
    ∃ t p : ℝ, point (√(Z x)) (√(W x)) (t/2) (p/2) = x := by
  obtain ⟨t,ht⟩ := circle_cover x.1
  obtain ⟨p,hp⟩ := circle_cover x.2
  refine ⟨2*t,2*p,?_⟩
  rw [mul_div_cancel_left₀ _ two_ne_zero,mul_div_cancel_left₀ _ two_ne_zero]
  exact Prod.ext ht hp

end Stability.Isolation.Geometry
