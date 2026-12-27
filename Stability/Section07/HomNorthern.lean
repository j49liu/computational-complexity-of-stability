import Stability.Section07.HomInterval

/-! On a true northern lift it suffices to verify a pointwise identity
for the field. The parametrization, physical duration and initial
radius are constructed here. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport
open Period.Routing.Chart.Segment Period.Routing.Cross

variable {d : Countdown.Devices} {b : ℕ} {f : Panel.Symbol d.m d.H ≃ Stack.Letter b}
  {R η : ℝ} {N : Set U} {G : U → U} {o : CounterChart d f N G R η}
  {γ : ℝ → U} {a c : ℝ} {e r : ℕ}
variable {m : Marker o} {v B : ℝ → ℝ}
open Plane Stability.Uniform Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → E} {x y : ℝ → E} {w : E →L[ℝ] ℝ} {k : ℕ} {K : ℝ}
variable {ι : U → E} {L : U → ℝ}

structure Northern (m : Marker o) (e : ℕ) (F : E → E) (w : E →L[ℝ] ℝ)
    (K : ℝ) (ι : U → E) (L : U → ℝ) : Prop where
  smooth : Differentiable ℝ ι
  speed : Continuous L
  lower : ∀ z, K ≤ ‖ι z‖
  upper : ∀ z, ‖ι z‖ ≤ 1
  north : ∀ z, 0 < w (ι z)
  positive : ∀ γ c, Selected o e γ c → ∀ t ∈ Icc 0 c, 0 < L (γ t)
  field : ∀ z, m.Q z ≠ 0 → F (ι z) =
    L z • (fderiv ℝ ι z (G z) + (logarithmic G m.Q z).im • ι z)

namespace Northern
variable (p : Northern m e F w K ι L)
include p

theorem lift (h : Homogeneous (k+1) F) {u : ℝ} (hu : m.Witness e u) :
    ∃ x : E, ‖x‖ ≤ exp (-u) ∧ 0 < w x ∧
      ∃ D, 0 ≤ D ∧ ∃ z, LocalFlow.Arc F x D z ∧ K ≤ ‖z D‖ := by
  obtain ⟨γ,c,θ,hc,hs,hd,rfl⟩ := hu
  let r (t : ℝ) := exp (θ t - θ c)
  have hr (t) : 0 < r t := exp_pos _
  let v (t) := (r t ^ k * L (γ t))⁻¹
  have hv (t) (ht : t ∈ Icc 0 c) : 0 < v t :=
    inv_pos.mpr (mul_pos (pow_pos (hr t) _) (p.positive _ _ hs t ht))
  have ht : ContinuousOn θ (Icc 0 c) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hg : ContinuousOn γ (Icc 0 c) :=
    fun t ht => (hs.1 t ht).1.continuousAt.continuousWithinAt
  have cv : ContinuousOn v (Icc 0 c) :=
    (((ht.sub continuousOn_const).rexp.pow k).mul
      (p.speed.comp_continuousOn hg)).inv₀ fun t ht =>
        (mul_pos (pow_pos (hr t) _) (p.positive _ _ hs t ht)).ne'
  let x (t : ℝ) := r t • ι (γ t)
  have hx (t) (ht : t ∈ Icc 0 c) : HasDerivAt x (v t • F (x t)) t := by
    have scale : v t * (r t^(k+1) * L (γ t)) = r t := by
      have hL := p.positive _ _ hs t ht
      have hp := hr t
      unfold v
      rw [pow_succ]
      field_simp
    have hi := (p.smooth _).hasFDerivAt.comp_hasDerivAt t (hs.1 _ ht).1
    unfold x
    rw [h,p.field _ (m.avoids _ _ _ hs t ht),smul_smul,smul_smul,mul_assoc,scale,
      smul_add,smul_smul]
    exact ((hd t ht).sub_const (θ c)).exp.fun_smul hi
  obtain ⟨D,hD,z,hz,he⟩ := interval_clock hc cv hv hx
  refine ⟨x 0,?_,?_,D,hD,z,hz,?_⟩
  · rw [show x 0 = _ • _ from rfl,norm_smul,Real.norm_of_nonneg (hr 0).le,neg_sub]
    exact mul_le_of_le_one_right (hr 0).le (p.upper _)
  · rw [show x 0 = _ • _ from rfl,map_smul,smul_eq_mul]
    exact mul_pos (hr _) (p.north _)
  rw [he,show x c = _ • _ from rfl,show r c = 1 by simp [r],one_smul]
  exact p.lower _
end Northern

end Stability.Homogeneous
