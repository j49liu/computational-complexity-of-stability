import Stability.AppendixC.SlitAngle

/-! # Shooting from the positive real ray

At each allowed initial value of s there is a unique point on the
chosen sheet with T positive and z positive real. The choice of the
forward trajectory may be arbitrary for this argument. -/
noncomputable section
namespace Stability.Slit
open Real Set Filter Topology Turns
open Complex (I)

variable {p q C x : ℝ} {F J U : ℂ → ℂ} {X : Path} {τ : ℝ ≃o ℝ}

def Forward (C : ℝ) (F : ℂ → ℂ) : Prop :=
  ∀ (z Y : ℂ) (T : ℝ), 0 < ‖z‖^2 + (‖Y‖^2 + T^2) →
    ∃ X : Path, Orbit C F X ∧ X.z 0 = z ∧ X.Y 0 = Y ∧ X.T 0 = T

structure Shot (p q C : ℝ) (F U : ℂ → ℂ) (x : ℝ) (X : Path) : Prop where
  orbit : Orbit C F X
  start : X.s 0 = x
  label : X.p 0 = p
  label' : X.q 0 = q
  pos : 0 < X.L 0
  real : X.z 0 = (‖X.z 0‖:ℂ)
  sheet : 0 < X.T 0
  onGraph : ∀ t, 0 ≤ t → X.W t = U (X.ζ t)
  trap : ∀ t, 0 ≤ t → X.s t ∈ Icc (q^4) (4*q^4)

/-- Initial data on a whole Poincaré section. -/
theorem shoot (hex : Forward C F) (h : Small p q)
    (hc : C ∈ Icc (0:ℝ) (2+1/1000)) (hf : Differentiable ℂ F)
    (hC : 2*(1+(10*q)^2) < C*(1-q))
    (hJ : ∀ w, HasDerivAt J (kernel p q F w) w)
    (hU : ∀ w, U (Complex.exp w) = H p q w * J w)
    (hb : ∀ z, z ≠ 0 → ‖z‖ ≤ 4*q^4 → ‖U z‖ ≤ 10*q)
    (hx : x ∈ Icc (q^4) (4*q^4)) : ∃ X, Shot p q C F U x X := by
  have hq := h.qpos
  have hp := h.pos
  have hx₀ : 0 < x := (show 0 < q^4 by positivity).trans_le hx.1
  let L := x/(1+p*x)
  have hl : 0 < L := by unfold L; positivity
  have hA : x-L = p*x*L := by
    have he : L*(1+p*x) = x := div_mul_cancel₀ _ (by positivity)
    linarith
  let z := ((√L:ℝ):ℂ)
  have hz : ‖z‖^2 = L := by
    rw [show z = _ from rfl,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hl.le]
  let w := U (z^2)
  let T := √((x-L)/(1+‖w‖^2))
  have ha : 0 < x-L := by rw [hA]; positivity
  have ht : 0 < T := by unfold T; positivity
  have ht' : T^2 = (x-L)/(1+‖w‖^2) := Real.sq_sqrt (by positivity)
  let Y := w*(T:ℂ)
  have hy : ‖Y‖^2 + T^2 = x-L := by
    rw [show Y = _ from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    linarith [(eq_div_iff (by positivity : 1+‖w‖^2 ≠ 0)).mp ht']
  have hs : ‖z‖^2 + (‖Y‖^2 + T^2) = x := by rw [hy,hz]; ring
  obtain ⟨X,hX,hz₀,hy₀,ht₀⟩ := hex z Y T (by rwa [hs])
  have hs₀ : X.s 0 = x := by rw [Path.s,Path.L,Path.A,hz₀,hy₀,ht₀,hs]
  have hl₀ : X.L 0 = L := by rw [Path.L,hz₀,hz]
  have ht₀' : X.T 0 ≠ 0 := ht₀.symm ▸ ht.ne'
  have hl₀' : 0 < X.L 0 := hl₀.symm ▸ hl
  have hp' : X.p 0 = p := by
    rw [Path.p,hs₀,hl₀,Path.A,hy₀,ht₀,hy,div_eq_iff (by positivity),hA,mul_assoc]
  have hq' : X.q 0 = q := by rw [hX.q_formula hl₀' le_rfl,hp',← h.label]
  have hw : X.W 0 = U (X.ζ 0) := by
    rw [Path.W,Path.ζ,hz₀,hy₀,ht₀]
    exact mul_div_cancel_right₀ w (Complex.ofReal_ne_zero.mpr ht.ne')
  have hJ' : ∀ w, HasDerivAt J (kernel (X.p 0) (X.q 0) F w) w := by rwa [hp',hq']
  have hU' : ∀ w, U (Complex.exp w) = H (X.p 0) (X.q 0) w * J w := by rwa [hp',hq']
  refine ⟨X,hX,hs₀,hp',hq',hl₀',?_,by rwa [ht₀],
    hX.graph_invariant hf hl₀' ht₀' hJ' hU' hw,fun t ht => ?_⟩
  · rw [hz₀,show z = _ from rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
  rw [← hq']
  exact hX.graph_trap hc hf hl₀' ht₀' (by rwa [hq']) (by rwa [hq',hs₀]) hJ' hU'
    (by rwa [hq']) hw t ht

namespace Shot

variable (s : Shot p q C F U x X)
include s

theorem positive (hf : Differentiable ℂ F) (t : ℝ) (ht : 0 ≤ t) : 0 < X.T t := by
  by_contra! hn
  have hc : ContinuousOn X.T (Icc 0 t) :=
    fun y hy => (s.orbit.T y hy.1).continuousAt.continuousWithinAt
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc' ht hc (show 0 ∈ Icc (X.T t) (X.T 0)
    from ⟨hn,s.sheet.le⟩)
  exact s.sheet.ne' ((s.orbit.T_zero hf hy.1).mp he)

theorem radial_deriv (hp : 0 < p) (hτ : Clock p X τ)
    (hc : C ∈ Icc (0:ℝ) (2+1/1000)) (hf : Differentiable ℂ F)
    (hU : ∀ w, U (Complex.exp w) = H p q w * J w)
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (X.s ∘ τ) (driver p q C J t (X.s (τ t))) t := by
  have ht' := hτ.nonneg ht
  have hw := s.orbit.point_exp hτ s.label hp s.pos s.real t ht
  have hd := ((s.orbit.radial hc s.pos).deriv _ ht').comp t (hτ.deriv t ht)
  rw [s.orbit.u_formula ht' (s.positive hf _ ht').ne',s.label',
    s.onGraph _ ht',← hw,hU,mul_comm] at hd
  exact hd

end Shot
end Stability.Slit
