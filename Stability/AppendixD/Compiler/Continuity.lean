import Stability.AppendixD.Compiler.Realization
import Stability.AppendixD.Physical.Interface

/-! # Continuity of the physical angular rates away from zero -/
noncomputable section
namespace Stability.Isolation.Compiler
open Plane Pad Power Stability.Isolation.Geometry

theorem Sphere.continuous {f : ScalarFamily} (h : Sphere f) (e : ℕ) :
    ContinuousOn (f e) {x | x ≠ 0} := by
  induction h with
  | constant _ => exact continuousOn_const
  | mon k j _ =>
    have hm : Continuous (fun x : State => monomial x k) := by unfold monomial; fun_prop
    exact hm.continuousOn.div (continuous_X.pow j).continuousOn
      (fun _ hx => pow_ne_zero _ (X_pos hx).ne')
  | add _ _ ih jh => exact ih.add jh
  | sub _ _ ih jh => exact ih.sub jh
  | mul _ _ ih jh => exact ih.mul jh
  | congr _ he ih => exact ih.congr (fun x hx => (he e x hx).symm)

namespace Cleared

variable {p : Cleared} {U : ScalarFamily} {even : Bool} {ℓ e : ℕ}

theorem contB : ContinuousOn (p.model U even ℓ e).B {x | x ≠ 0} :=
  ((continuous_X.pow _).continuousOn.mul (p.den.continuous e)).div_const _

theorem contC : ContinuousOn (p.model U even ℓ e).C {x | x ≠ 0} := by
  have h : ContinuousOn (p.model U even ℓ e).correction {x | x ≠ 0} := by
    cases even
    · exact continuousOn_const
    exact ((continuous_X.pow _).continuousOn.mul (p.loss_sphere.continuous e)).mul
      (by fun_prop : ContinuousOn (fun x : State => x.1 0) {x | x ≠ 0})
  exact ((continuous_X.pow _).continuousOn.mul ((p.v_sphere.continuous e).add h)).div_const _

theorem Valid.posB (v : p.Valid) {x : State} (hs : 0 < p.S e x)
    (hu : p.S e x < Scalar.Numeric.val (p.c e)) :
    0 < (p.model U even ℓ e).B x := by
  have ha : ¬(Z x = 0 ∨ W x = 0) := fun h => hu.ne (s_axis _ h)
  push Not at ha
  have hn : x ≠ 0 := by rintro rfl; exact ha.1 Z_zero
  exact div_pos (mul_pos (pow_pos (X_pos hn) _)
    (v.interior _ _ ((Z_nonneg x).lt_of_ne ha.1.symm) ((W_nonneg x).lt_of_ne ha.2.symm) hs)) two_pos

theorem Valid.hom_data_lip (v : p.Valid) (hf : LocallyLipschitz (p.homogeneous ℓ e).field) :
    Physical.Data (p.homogeneous ℓ e) :=
  ⟨hf,v.homogeneous _ _,contB,contC,fun _ hs hu => v.posB hs hu⟩

theorem Valid.general_data_lip (v : p.Valid)
    (hf : LocallyLipschitz (p.general even ℓ e).field) :
    Physical.Data (p.general even ℓ e) :=
  ⟨hf,v.general _ _ _,contB,contC,fun _ hs hu => v.posB hs hu⟩

theorem Valid.hom_data (v : p.Valid) (hc : p.HomCode ℓ) (e : ℕ) :
    Physical.Data (p.homogeneous ℓ e) := by
  obtain ⟨g,_,h⟩ := hc
  apply v.hom_data_lip
  rw [← (h e).1]
  exact (Poly.name _ _).locallyLipschitz

theorem Valid.general_data {k : ℕ} (v : p.Valid) (hc : p.GeneralCode k ℓ even) (e : ℕ) :
    Physical.Data (p.general even ℓ e) := by
  obtain ⟨g,_,h⟩ := hc
  apply v.general_data_lip
  rw [← (h e).1]
  exact (Poly.name _ _).locallyLipschitz

end Cleared
end Stability.Isolation.Compiler
