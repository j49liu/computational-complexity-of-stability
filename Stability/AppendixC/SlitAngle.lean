import Stability.AppendixC.SlitPoincare
import Stability.AppendixC.SlitPhysical

/-! # Reparametrizing a trapped orbit by the argument of z -/
noncomputable section
namespace Stability.Slit
open Real Set Filter Topology Turns
open Complex (I)
variable {X : Path} {p q C : ℝ} {F : ℂ → ℂ}

theorem rotating {z v : ℝ → ℂ} (hv : ContinuousOn v (Ici 0))
    (hz : z 0 ≠ 0) (hz' : z 0 = (‖z 0‖:ℂ))
    (hd : ∀ t, 0 ≤ t → HasDerivAt z (z t * v t) t)
    (hi : ∀ t, 0 ≤ t → (v t).im = 1) :
    ∀ t, 0 ≤ t → z t = ‖z t‖ * Complex.exp (t * I) := by
  obtain ⟨w,_,hw,he⟩ := lift hv hz hd
  have hf (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (fun u => (w u).im-u) 0 t := by
    have h := (im_deriv (v := v) (hw t ht)).sub (hasDerivAt_id' t)
    rwa [hi t ht,sub_self] at h
  have hpolar (t : ℝ) (ht : 0 ≤ t) :
      (‖z t‖:ℂ) * Complex.exp ((w t).im * I) = z t := by
    rw [← he t ht,Complex.norm_exp,Complex.ofReal_exp,← Complex.exp_add,Complex.re_add_im]
  have h0 : Complex.exp ((w 0).im * I) = 1 := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
    rw [hpolar 0 le_rfl,mul_one]
    exact hz'
  intro t ht
  have hm := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := t)
    (C := 0) (f := fun u => (w u).im-u) (f' := fun _ => 0)
    (fun x hx => (hf x hx.1).hasDerivWithinAt) (fun x _ => by simp)
    t (right_mem_Icc.mpr ht)
  have him : (w t).im = (w 0).im + t := by
    simp only [zero_mul,norm_le_zero_iff,sub_eq_zero,sub_zero] at hm
    linarith
  have he' := hpolar t ht
  rw [him,Complex.ofReal_add,add_mul,Complex.exp_add,h0,one_mul] at he'
  exact he'.symm

/-- The inverse angular speed is 2(1+ps). -/
structure Clock (p : ℝ) (X : Path) (τ : ℝ ≃o ℝ) : Prop where
  zero : τ 0 = 0
  deriv : ∀ t, 0 ≤ t → HasDerivAt τ (2*(1+p*X.s (τ t))) t

theorem Clock.nonneg {τ : ℝ ≃o ℝ} (hτ : Clock p X τ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ τ t := hτ.zero ▸ τ.monotone ht

theorem Orbit.clock (h : Orbit C F X) (hp : 0 < p)
    (hs : ∀ t, 0 ≤ t → X.s t ≤ 4*q^4) : ∃ τ, Clock p X τ := by
  have hc : ContinuousOn (fun t => 2*(1+p*X.s t)) (Ici 0) := by
    have hX : ContinuousOn X.s (Ici 0) := HasDerivAt.continuousOn (fun _ ht => h.s_deriv ht)
    fun_prop
  obtain ⟨τ,h₀,hd⟩ := time_change hc
    (fun t ht => by have := h.pos t ht; positivity) (M := 2*(1+p*(4*q^4)))
    (fun t ht => by linarith [mul_le_mul_of_nonneg_left (hs t ht) hp.le])
  exact ⟨τ,h₀,hd⟩

theorem Orbit.polar (h : Orbit C F X) {τ : ℝ ≃o ℝ} (hτ : Clock p X τ)
    (hp : X.p 0 = p) (hp₀ : 0 < p) (hL : 0 < X.L 0)
    (hz : X.z 0 = (‖X.z 0‖:ℂ)) :
    ∀ t, 0 ≤ t → X.z (τ t) = ‖X.z (τ t)‖ * Complex.exp (t * I) := by
  let v := fun t => ((2*(1+p*X.s (τ t)):ℝ):ℂ)*(X.v C (τ t)/2)
  have hc : ContinuousOn v (Ici 0) := by
    have hs : ContinuousOn X.s (Ici 0) := HasDerivAt.continuousOn (fun _ ht => h.s_deriv ht)
    have hm : MapsTo τ (Ici 0) (Ici 0) := fun _ ht => hτ.nonneg ht
    have h₁ := hs.comp τ.continuous.continuousOn hm
    have h₂ := h.v_cont.comp τ.continuous.continuousOn hm
    unfold v
    simp only [Function.comp_def] at h₁ h₂
    fun_prop
  have hn : X.z 0 ≠ 0 := by
    intro he
    simp [Path.L,he] at hL
  refine rotating (z := X.z ∘ τ) hc (by simpa only [Function.comp_apply,hτ.zero])
    (by simpa only [Function.comp_apply,hτ.zero]) ?_ ?_
  · intro t ht
    convert (h.z _ (hτ.nonneg ht)).scomp t (hτ.deriv t ht) using 1
    rw [Complex.real_smul]
    simp only [Function.comp_apply,v]
    ring
  intro t ht
  have hs := h.pos _ (hτ.nonneg ht)
  rw [show v t = _ from rfl,Complex.im_ofReal_mul,Complex.div_ofNat_im,Path.v_im,
    h.ω_formula hL (hτ.nonneg ht),hp]
  field_simp

theorem Orbit.point_exp (h : Orbit C F X) {τ : ℝ ≃o ℝ} (hτ : Clock p X τ)
    (hp : X.p 0 = p) (hp₀ : 0 < p) (hL : 0 < X.L 0)
    (hz : X.z 0 = (‖X.z 0‖:ℂ)) (t : ℝ) (ht : 0 ≤ t) :
    Complex.exp (point p t (X.s (τ t))) = X.ζ (τ t) := by
  have he : radius p (X.s (τ t)) = X.L (τ t) := by
    rw [← Path.norm_ζ,h.ζ_formula hL (hτ.nonneg ht),hp]
    rfl
  rw [point,he,logPoint,Complex.exp_add,← Complex.ofReal_exp,
    Real.exp_log (h.L_pos hL (hτ.nonneg ht)),Path.ζ,h.polar hτ hp hp₀ hL hz t ht,
    mul_pow,Path.L,Complex.ofReal_pow,← Complex.exp_nat_mul]
  push_cast
  rw [mul_assoc]

end Stability.Slit
