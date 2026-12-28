import Stability.Section08.IsolatedSphere

/-! # Zeros of the damped tensor cubic

On the complement of the tube the radial component is strictly
negative. In the tube the constraint penalty decreases strictly
until it vanishes. On its zero set the core block reads off the
original angular velocity with a nonzero constant multiplier. -/

noncomputable section
namespace Stability.Uniform.Tensor
open Set Filter Topology Real
open scoped BigOperators ContDiff
variable {n k : ℕ} {J : Type} [Fintype J]

namespace Dynamics.Damped
variable {G : Dynamics n k} {e : ℕ} {d : ℝ} (H : G.Damped e d)

include H in
theorem on_sheet_of_zero {y : State n k} (hy : sq y = 1) (hz : G.field e d y = 0) :
    y ∈ sheet n k := by
  have hr : radialRate sq (G.field e d) y = 0 := by
    rw [radialRate,hz,map_zero,zero_div]
  have ha : angularField sq (G.field e d) y = 0 := by
    rw [angularField,hz,hr,zero_smul,sub_zero]
  have hi : penalty y < H.η := by
    by_contra! h
    have hp := H.depth.trans_le h
    rw [G.radial,hy,mul_one,loss] at hr
    nlinarith [H.outside y hy h,mul_pos H.pos hp]
  have hw : penalty y = 0 := by
    obtain ht | ht := (penalty_nonneg y).eq_or_lt
    · exact ht.symm
    have hd := H.decrease y hy hi.le
    rw [ha,map_zero] at hd
    nlinarith [mul_pos (zero_lt_one.trans_le H.bounds.one) ht]
  obtain ⟨p,hp,h⟩ := near hy (hi.le.trans H.small)
  rw [hw,Real.sqrt_zero,mul_zero] at h
  rwa [sub_eq_zero.mp (norm_le_zero_iff.mp h)]

include H in
theorem unique (hn : ∀ p ∈ sheet n k, G.D e p ≠ 0) (y : State n k) :
    G.field e d y = 0 ↔ y = 0 := by
  constructor
  · intro hy
    by_contra h
    have hq := lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr h) 2) (norm_le_sq y)
    let p : State n k := (√(sq y))⁻¹ • y
    have hu : sq p = 1 := by
      unfold p
      rw [sq_scale,inv_pow,
        Real.sq_sqrt hq.le,inv_mul_cancel₀ hq.ne']
    have hz : G.field e d p = 0 := by
      unfold p
      rw [G.field_scale,hy,smul_zero]
    have hp := H.on_sheet_of_zero hu hz
    apply hn p hp
    rw [← (G.restricted e d hp).2.1,angularField,radialRate,hz,map_zero,
      zero_div,zero_smul,sub_zero]
  · rintro rfl
    simpa using G.field_scale e d 0 0

end Dynamics.Damped

namespace Sphere.Lift
variable {S : Sphere n J} (B : S.Lift k)

theorem moving (hn : ∀ e x, sq x = 1 → S.T e x ≠ 0)
    (e : ℕ) (p : State n k) (hp : p ∈ sheet n k) : B.dynamics.D e p ≠ 0 := by
  obtain ⟨σ,x,hs,hx,rfl⟩ := hp
  intro hz
  apply hn e x hx
  change B.D e (lift k σ x) = 0 at hz
  have hc := congrArg core hz
  change applyM (B.matrix e (lift k σ x)) (core (lift k σ x)) = (0 : V (Fin n)) at hc
  have hmul (A : Matrix n) :
      applyM A (half • x) = half • applyM A x := by
    funext i
    simp only [applyM,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [B.lifted_matrix e hs hx,lift_core,hmul,rotate_apply _ _ (S.tangent e x hx) hx] at hc
  exact (smul_eq_zero.mp hc).resolve_left half_pos.ne'

end Sphere.Lift

/-- A cubic source in fixed dimension. The index only changes the
rational coefficients. -/
theorem isolated_source :
    ∃ n k, 2 ≤ n ∧ ∃ G : Dynamics n k, ∀ e, ∀ p ∈ sheet n k, G.D e p ≠ 0 := by
  obtain ⟨k,D,j,F,Q,_,hd,he,_,hj⟩ := Positive.polynomial
  have h : Direction.Family (max D Q.totalDegree+1) F Q :=
    ⟨Nat.lt_succ_of_le (le_max_right _ _),
      fun e => Nat.lt_succ_of_le ((hd e).trans (le_max_left _ _)),he⟩
  obtain ⟨r,⟨B⟩⟩ := Spin.data (BaseFlow.sphere h hj)
  obtain ⟨l,⟨C⟩⟩ := (B.sphere (by omega)).lift_exists
  exact ⟨_,l,by unfold Spin.N; omega,C.dynamics,C.moving B.never⟩

end Stability.Uniform.Tensor
