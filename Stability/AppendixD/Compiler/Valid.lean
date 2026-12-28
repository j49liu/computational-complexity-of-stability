import Stability.AppendixD.Compiler.Rows
import Stability.AppendixD.Offsets.Endpoint

/-! # Verification of the cleared field at stationary clock angles -/
noncomputable section
namespace Stability.Isolation.Compiler.Rows
open Offsets Stability.Isolation.Geometry
variable {f g : Test} {p : Plan f g} {z : p.Choice} (r : Rows z)

theorem valid : r.table.Valid := by
  refine ⟨z.positive,by change 0 < M p.L + 8; omega,by change 0 < q p; unfold q; omega,
    r.axes,r.interior,?_⟩
  intro e x hz hw hs hd
  change s (Scalar.Numeric.val (z.code e)) x = 0 at hs
  change r.D e x = 0 at hd
  change r.E e x ≠ 0
  have ha := Real.sqrt_pos.mpr hz
  have hb := Real.sqrt_pos.mpr hw
  obtain ⟨t,u,he⟩ := point_cover x
  change doubledPoint _ _ _ _ = x at he
  have hm := pow_ne_zero r.k (mask_pos hz hw).ne'
  have hd' := r.d_eq e _ _ t u ha hb
  have he' := r.e_eq e _ _ t u ha hb
  dsimp only at hd' he'
  rw [he,hs,hd] at hd'
  rw [he,hs] at he'
  rw [he']
  exact mul_ne_zero hm (Factors.stop p e t u ((mul_eq_zero.mp hd'.symm).resolve_left hm))

private theorem same_mask {a : ℝ} (ha : 0 < a) (t u : ℝ) :
    mask (doubledPoint a a t u) = 1/4 := by
  rw [mask,Geometry.a,doubledPoint,X_point,Z_point]
  field_simp
  ring

theorem stops (e : ℕ) : ∃ θ, r.table.Stops e θ := by
  obtain ⟨t,ht⟩ := Factors.endpoint p e
  refine ⟨t/2,fun a ha u => ?_⟩
  have hzero (v : ℝ) : s (Scalar.Numeric.val (z.code e)) (doubledPoint a a t v) = 0 := by
    rw [doubledPoint,s_point _ _ _ ha.ne']
    simp
  have hd := r.d_eq e a a t (2*u) ha ha
  have he (v : ℝ) := r.e_eq e a a t v ha ha
  have he' : ∀ v, r.E e (doubledPoint a a t v) = (1/4)^r.k * Factors.E p e 0 t 0 := by
    intro v
    rw [he v,hzero,same_mask ha]
    rfl
  dsimp only at hd
  rw [hzero,ht,mul_zero] at hd
  change r.D e (point a a (t/2) u) = 0 ∧
    r.E e (point a a (t/2) u) = r.E e (point a a (t/2) 0)
  simpa [doubledPoint] using And.intro hd ((he' (2*u)).trans (he' 0).symm)

theorem periodic_homogeneous (ℓ e : ℕ) :
    PeriodicNear (r.table.homogeneous ℓ e).field := by
  obtain ⟨_,ht⟩ := r.stops e
  exact Model.periodic_near (r.valid.homogeneous ℓ e) (r.valid.endpoint ht)

theorem periodic_general (even : Bool) (ℓ e : ℕ) :
    PeriodicNear (r.table.general even ℓ e).field := by
  obtain ⟨_,ht⟩ := r.stops e
  exact Model.periodic_near (r.valid.general even ℓ e) (r.valid.endpoint ht)

end Stability.Isolation.Compiler.Rows
