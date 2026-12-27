import Stability.Section07.HomRealizeCode
import Stability.Section07.HomDamped

/-! Realization of the damped spherical equations. The degree threshold
depends only on the chart polynomials. The damping coefficient may depend
on the chosen degree and on the input to the reduction. -/
noncomputable section
namespace Stability.Homogeneous
open Filter Radial.Lift.Transport
open Plane Plane.Pad.Power Radial Radial.Lift Scalar Numeric

variable {G : U → U} {Q : U → ℂ}

namespace Realization

private theorem components {F : E → E} {x : E} {u : U} {s d : ℝ}
    (hx : radius x = 1) (he : F x = s • push x u + d • x) :
    tangent F x = s • push x u ∧ drift F x = d := by
  have hin (v : E) :
      Radial.dot x (v + d • x) = Radial.dot x v + d * radius x^2 := by
    rw [radius_sq]
    simp only [Radial.dot,coord,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hm (v : E) : Radial.dot x (s • v) = s * Radial.dot x v := by
    simpa using dot_mul 1 s x v
  have hd : drift F x = d := by
    rw [drift,he,hin,hm,push,project_tangent,hx,one_pow,mul_one,mul_zero,zero_add]
  exact ⟨by rw [tangent,hd,hx,one_pow,one_smul,he,add_sub_cancel_right],hd⟩

theorem damped {P : Fin 3 → Lift.Polynomial} {H : Lift.Polynomial}
    {l : ℕ} (h : (patch P H).Fits l) {a δ : QCode} {V : U → ℝ}
    (hδ : 0 < val δ) (hG : Continuous G) (hQ : ContDiff ℝ 1 Q)
    (hor : ∀ z, Ray (Q z) → 0 < (logarithmic G Q z).im)
    (hV : Continuous V) (hrim : ∀ z, Q z = 0 → V z = 0 ∨ G z = 0)
    (hmotion : ∀ z, Probe.field P (val a) z = V z • G z)
    (hrate : ∀ z, readAt (val a) z H = V z * (logarithmic G Q z).im) :
    Damped (fun x => principal h (val a) x + damping l (val δ) x)
      (2*(l+1)) (val δ) G Q (fun z => delay l z * V z) where
  smooth := (form_smooth (principal_form h) a).add (form_smooth (damping_form l) δ)
  hom c x := by
    dsimp only
    rw [(principal_form h).scale,(damping_form l).scale,smul_add]
  positive := hδ
  base := hG
  mark := hQ
  speed := by
    have hc : Continuous (delay l) :=
      ((radius_cont.comp embed_diff.continuous).inv₀ (fun z => (section_pos z).ne')).pow _
    exact hc.mul hV
  rim z hz := (hrim z hz).imp_left fun he => by rw [he,mul_zero]
  orientation := hor
  equator x hx hw := by
    rw [← zero_smul ℝ (push x 0)]
    apply components hx
    simp [equator h _ hw,damping,hx]
  components x hx hw := by
    apply components hx
    rw [chart h hmotion hrate hx hw,smul_add,smul_smul,damping,hx,one_pow,one_pow,
      mul_one,add_assoc,← add_smul,sub_eq_add_neg]

end Realization

open Realization

theorem realize_damped {q : ℕ → QCode} {V : ℕ → U → ℝ}
    (hq : Computable q) (P : Fin 3 → Lift.Polynomial) (H : Lift.Polynomial)
    (hG : Continuous G) (hQ : ContDiff ℝ 1 Q)
    (hor : ∀ z, Ray (Q z) → 0 < (logarithmic G Q z).im)
    (hV : ∀ e, Continuous (V e)) (hrim : ∀ e z, Q z = 0 → V e z = 0 ∨ G z = 0)
    (hmotion : ∀ e z, Probe.field P (val (q e)) z = V e z • G z)
    (hrate : ∀ e z, readAt (val (q e)) z H = V e z * (logarithmic G Q z).im) :
    ∀ᶠ l : ℕ in atTop, ∀ δ : ℕ → QCode, Computable δ → (∀ e, 0 < val (δ e)) →
      ∃ g : ℕ → ℕ, Computable g ∧ ∀ e, Poly.Domain 2 (2*(l+1)+1) (g e) ∧
        Damped (Poly.field 2 (g e)) (2*(l+1)) (val (δ e)) G Q (fun z => delay l z * V e z) := by
  filter_upwards [(patch P H).fits] with l h
  intro δ hδ hp
  obtain ⟨f,hf,he⟩ := sum_codes (principal_form h) (damping_form l)
  refine ⟨fun e => f (q e) (δ e),hf.to_comp.comp hq hδ,fun e => ?_⟩
  have hd : Damped (Poly.field 2 (f (q e) (δ e))) (2*(l+1)) (val (δ e))
      G Q (fun z => delay l z * V e z) := by
    rw [he]
    exact damped h (hp e) hG hQ hor (hV e) (hrim e) (hmotion e) (hrate e)
  refine ⟨Poly.homogeneous_domain (Nat.succ_pos _) hd.hom ⟨embed 0,fun hz => ?_⟩,hd⟩
  exact (section_pos 0).ne' (by rw [hd.unique.mp hz,radius_zero])

end Stability.Homogeneous
