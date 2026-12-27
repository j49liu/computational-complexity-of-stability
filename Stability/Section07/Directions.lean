import Stability.Section07.Sphere
import Stability.Section07.Cuts

/-! Projective coordinates and invariance of the two hemispheres.
All derivatives are taken in physical time. -/
noncomputable section
namespace Stability.Radial.Sphere
open Plane Pad Power Euler Set Real Filter Topology intervalIntegral

variable {n : ℕ} {x : Space n} {u : ℝ → Space n} (V : Sphere n)

/-- The chart derivative when the ambient column has been homogenized
with exponent ℓ+1. -/
theorem chart (hu : ODE.Solves V.field x u) (i : Fin (n+2)) {t : ℝ}
    (ht : 0 < t) (hw : coord (u t) V.w ≠ 0) {ℓ : ℕ} {p : ℝ}
    (he : coord (V.P (u t)) i =
      (coord (u t) V.w / radius (u t))^(ℓ+1)*p) :
    HasDerivAt (fun s => coord (u s) i / coord (u s) V.w)
      (radius (u t)^V.d * V.law.χ (u t) *
        (coord (u t) V.w / radius (u t))^ℓ * p) t := by
  have hn : u t ≠ 0 := fun hh => hw (by simp [hh,coord])
  have hp := radius_pos hn
  have hd := V.law.chart_deriv hu ht i V.w hw _ rfl (V.last _)
  rw [he,pow_succ _ ℓ] at hd
  convert hd using 1
  change _ = radius (u t)^V.d * V.law.χ (u t) * radius (u t) * _ / _
  field_simp

def normal (x : Space n) :=
  V.law.rate x - radius x ^ V.d * V.law.χ x * (dot x (V.P x)/radius x)

theorem vertical (x : Space n) :
    coord (V.field x) V.w = V.normal x * coord x V.w := by
  have hv := V.last x
  change _ = (radius x^V.d * (V.β x - V.γ*((radius x^2)^(V.k-4*V.J) + (radius x^2)^V.k))
    - radius x^V.d * parity V.k V.J V.i x * (dot x (V.P x)/radius x)) * coord x V.w
  simp only [field,project,coord,map_smul,map_add,map_sub,Pi.smul_apply,smul_eq_mul,
    Pi.sub_apply,Pi.add_apply] at hv ⊢
  rw [hv]
  ring

theorem normal_cont (hf : Continuous V.field)
    (hp : ContinuousOn V.P {x | x ≠ 0}) :
    ContinuousOn V.normal {x | x ≠ 0} := by
  have hc : ContinuousOn V.law.rate {x | x ≠ 0} := by
    have hh : Continuous (fun x => dot x (V.field x)) :=
      continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp (sep n).symm.continuous).mul
          ((continuous_apply i).comp ((sep n).symm.continuous.comp hf))
    apply (hh.continuousOn.div (radius_cont.pow 2).continuousOn
      (fun x hx => (sq_pos_of_pos (radius_pos hx)).ne')).congr
    intro x hx
    change V.law.rate x = dot x (V.field x) / radius x ^ 2
    rw [V.law.radial,mul_div_cancel_right₀ _ (sq_pos_of_pos (radius_pos hx)).ne']
  have hd : ContinuousOn (fun x => dot x (V.P x)) {x | x ≠ 0} :=
    continuousOn_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (sep n).symm.continuous).continuousOn.mul
        (((continuous_apply i).comp (sep n).symm.continuous).comp_continuousOn hp)
  exact hc.sub (((radius_cont.pow V.d).mul (parity_cont V.k V.J V.i)).continuousOn.mul
    (hd.div radius_cont.continuousOn fun _ hx => (radius_pos hx).ne'))

theorem hemisphere (hf : LocallyLipschitz V.field) (hp : ContinuousOn V.P {x | x ≠ 0})
    (hu : ODE.Solves V.field x u) (hx : x ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    ∃ c : ℝ, 0 < c ∧ coord (u t) V.w = c * coord x V.w := by
  let v (s : ℝ) := u (max s 0)
  have hc : Continuous v := hu.2.continuousOn.comp_continuous
    (continuous_id.max continuous_const) (fun _ => mem_Ici.mpr (le_max_right _ _))
  have hv : Continuous (fun s => V.normal (v s)) :=
    (V.normal_cont hf.continuous hp).comp_continuous hc
      (fun s => avoid (t := max s 0) hf V.law.zero hu hx (le_max_right _ _))
  let y (s : ℝ) := coord (u s) V.w
  let a (s : ℝ) := ∫ r in (0:ℝ)..s, V.normal (v r)
  have hd (s : ℝ) (hs : 0 ≤ s) :
      HasDerivWithinAt (fun s => exp (-(a s)) * y s) 0 (Ici 0) s := by
    have hm : HasDerivWithinAt y (coord (V.field (u s)) V.w) (Ici 0) s :=
      coord_deriv (hu.2 s hs) _
    rw [V.vertical] at hm
    have ha : HasDerivAt a (V.normal (v s)) s :=
      integral_hasDerivAt_right (hv.intervalIntegrable _ _)
        (hv.stronglyMeasurableAtFilter _ _) hv.continuousAt
    rw [show v s = u s by simp [v,max_eq_left hs]] at ha
    convert (ha.neg.exp.hasDerivWithinAt).fun_mul hm using 1
    unfold y
    ring
  have he := constant_of_has_deriv_right_zero
    (show ContinuousOn (fun s => exp (-(a s)) * y s) (Icc 0 t) from
      fun s hs => (hd s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs => (hd s hs.1).mono (Ici_subset_Ici.mpr hs.1)) t (right_mem_Icc.mpr ht)
  have hz : a 0 = 0 := by simp [a]
  rw [hz,neg_zero,exp_zero,one_mul,show y 0 = coord x V.w by simp [y,hu.1]] at he
  refine ⟨exp (a t),exp_pos _,?_⟩
  rw [← he,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]

end Stability.Radial.Sphere

namespace Stability.Radial
open Plane Pad Power Euler Set Filter Topology Real

variable {n e : ℕ} {K : ℝ} {F : Space n → Space n} {u : ℝ → Space n}
    {x : Space n} {A : Law F} {φ : ℝ → ℝ}

theorem Frame.no_epoch (B : Frame e K) (h : ∀ t, 0 ≤ t → φ t ≤ B.w) :
    B.Itinerary u φ := by
  have hh (i : ℕ) {t : ℝ} (ht : Cut φ ((i+2:ℝ)*B.w) t) : False := by
    have hw := B.turn
    linarith [ht.2.1,h t ht.1,show 0 ≤ (i:ℝ)*B.w by positivity]
  refine ⟨fun _ => 0,fun _ => 0,fun i _ _ _ ht => (hh i ht).elim,fun hv => ?_⟩
  obtain ⟨t,ht⟩ := hv 1
  exact (hh 0 (t := t) (by norm_num at ht ⊢; exact ht)).elim

/-- A strictly downward cut cannot yield a completed epoch. -/
theorem Frame.negative (B : Frame e K) (g : A.Angle x u φ) (hz : φ 0 < B.w)
    (ht : ∀ t : ℝ, 0 < t → φ t = B.w → A.angular (u t) < 0) : B.Itinerary u φ := by
  apply B.no_epoch
  intro t ht'
  apply neg_le_neg_iff.mp
  exact no_reverse (φ := fun t => -φ t) (v := fun t => -A.angular (u t))
    g.cont.neg (fun s hs => (g.velocity s hs).neg) (neg_inj.not.mpr hz.ne)
    (fun s hs h => neg_pos.mpr (ht s hs (neg_inj.mp h))) le_rfl (neg_le_neg hz.le) ht'

theorem Sphere.equatorial (V : Sphere n) (B : Frame e K)
    (hf : LocallyLipschitz V.field) (hp : ContinuousOn V.P {x | x ≠ 0})
    (hu : ODE.Solves V.field x u) (hx : x ≠ 0) (hw : coord x V.w = 0) :
    B.Itinerary u (V.law.phase u 0) := by
  have he (t : ℝ) : V.law.angular (u (max t 0)) = 0 := by
    obtain ⟨_,_,hh⟩ := V.hemisphere hf hp hu hx (le_max_right t 0)
    rw [hw,mul_zero] at hh
    have hb : V.law.β (u (max t 0)) = 0 := V.equator _ hh
    rw [Law.angular,hb,mul_zero,mul_zero]
  exact B.no_epoch fun t ht => by simpa [Law.phase,he] using B.turn.le

end Stability.Radial
