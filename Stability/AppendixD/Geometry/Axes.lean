import Stability.AppendixD.Geometry.Model
import Stability.Section07.OddFlow

/-! # The explicit contracting solutions on the two axes -/
noncomputable section
namespace Stability.Isolation.Geometry.Model
open Plane Filter Topology

variable {m : Model} {x : State}

private theorem radial (A : ℝ) (z : Fin 2 → ℝ) : rotor A 0 z = A • z := by
  funext i
  fin_cases i <;> simp [rotor]

private theorem zero_pair {z : Fin 2 → ℝ} (h : z 0 ^ 2 + z 1 ^ 2 = 0) : z = 0 := by
  funext i
  fin_cases i
  · change z 0 = 0
    exact sq_eq_zero_iff.mp (by linarith [sq_nonneg (z 0),sq_nonneg (z 1)])
  · change z 1 = 0
    exact sq_eq_zero_iff.mp (by linarith [sq_nonneg (z 0),sq_nonneg (z 1)])

/-- The even-degree correction is zero as a vector on both axes. -/
theorem axis_field (r : m.Regular) (h : Z x = 0 ∨ W x = 0) :
    m.field x = (-(X x ^ m.ℓ * m.c ^ m.q / 2)) • x := by
  obtain ⟨hd,hu,hp⟩ := r.axes x h
  have ha : m.A x = -(X x ^ m.ℓ * m.c ^ m.q / 2) := by
    rw [A,hu,s_axis _ h]
    ring
  have hb : m.B x = 0 := by simp [B,hd]
  rw [← ha,field,rotate,hb,radial]
  refine Prod.ext rfl ?_
  change rotor (m.A x) (m.C x) x.2 = m.A x • x.2
  rcases h with h|h
  · have hc : m.C x = 0 := by simp [C,hp,correction,zero_pair h]
    rw [hc,radial]
  rw [zero_pair h,rotor_zero,smul_zero]

theorem axis_smul (r : m.Regular) (h : Z x = 0 ∨ W x = 0) (u : ℝ) :
    m.field (u • x) = ((X x ^ m.ℓ * m.c ^ m.q / 2)*(-(u^(2*m.ℓ+1)))) • x := by
  have hu : Z (u • x) = 0 ∨ W (u • x) = 0 := by
    rw [Z_smul,W_smul]
    rcases h with h|h <;> simp [h]
  rw [axis_field r hu,X_smul,mul_pow,← pow_mul,smul_smul,pow_succ]
  congr 1
  ring

/-- The solution is a scalar multiple of the initial point at every
forward time, so in particular neither axis can be left. -/
theorem axis_solution (r : m.Regular) (h : Z x = 0 ∨ W x = 0) :
    ∃ γ, ODE.Solves m.field x γ ∧ (∀ t, 0 ≤ t → ∃ u : ℝ, |u| ≤ 1 ∧ γ t = u • x) ∧
      Tendsto γ atTop (𝓝 0) := by
  by_cases hx : x = 0
  · subst x
    refine ⟨fun _ => 0,⟨rfl,fun t _ => ?_⟩,fun _ _ => ⟨0,by simp,by simp⟩,tendsto_const_nhds⟩
    simpa using (hasDerivAt_const t (0 : State)).hasDerivWithinAt (s := Set.Ici 0)
  let k := X x ^ m.ℓ * m.c ^ m.q / 2
  have hk : 0 < k := by
    have := X_pos hx
    have := r.pos
    unfold k
    positivity
  let u := OddFlow.scalar (2*m.ℓ+1) 1
  have ho : Odd (2*m.ℓ+1) := ⟨_,rfl⟩
  refine ⟨fun t => u (k*t) • x,⟨by simp [u],fun t ht => ?_⟩,fun t ht => ?_,?_⟩
  · have hk' : HasDerivAt (fun v => k*v) k t := by simpa using (hasDerivAt_id' t).const_mul k
    have hd := (OddFlow.scalar_deriv ho 1 (mul_nonneg hk.le ht)).scomp t hk'
    change HasDerivWithinAt _ (m.field (u (k*t) • x)) _ _
    rw [axis_smul r h]
    exact (hd.smul_const x).hasDerivWithinAt
  · exact ⟨_,by simpa [u] using OddFlow.scalar_le ho 1 (mul_nonneg hk.le ht),rfl⟩
  have hu := (OddFlow.scalar_limit ho 1).comp (tendsto_id.const_mul_atTop hk)
  simpa [Function.comp_def,u] using hu.smul_const x

theorem axis_basin (r : m.Regular) (h : Z x = 0 ∨ W x = 0) : ODE.Basin m.field x := by
  obtain ⟨γ,hγ,_,ht⟩ := axis_solution r h
  exact ⟨γ,hγ,ht⟩

end Stability.Isolation.Geometry.Model
