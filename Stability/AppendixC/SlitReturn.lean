import Stability.AppendixC.SlitShoot

/-! # A nonconstant return of the full auxiliary solution

We let z make a full turn, so that ζ makes two. No square-root
ambiguity remains when recovering the initial point. -/
noncomputable section
namespace Stability.Slit
open Real Set Filter Topology Turns
open Complex (I)

variable {p q C x : ℝ} {F J U : ℂ → ℂ} {X : Path} {τ : ℝ ≃o ℝ}

structure Returns (X : Path) (d : ℝ) : Prop where
  pos : 0 < d
  z : X.z d = X.z 0
  Y : X.Y d = X.Y 0
  T : X.T d = X.T 0
  changes : ∃ m ∈ Ioo 0 d, X.z m ≠ X.z 0

namespace Shot

variable (s : Shot p q C F U x X)
include s

theorem recover (hf : Differentiable ℂ F) {t : ℝ} (ht : 0 ≤ t)
    (hs : X.s t = X.s 0) (hz : X.z t = X.z 0) :
    X.Y t = X.Y 0 ∧ X.T t = X.T 0 := by
  have hl : X.L t = X.L 0 := by rw [Path.L,Path.L,hz]
  have ha : X.A t = X.A 0 := by
    rw [Path.s,Path.s,hl] at hs
    exact add_left_cancel hs
  have hd : X.D t = X.D 0 := by rw [Path.D,Path.D,ha,hs,hl]
  have hw : X.W t = X.W 0 := by
    rw [s.onGraph t ht,s.onGraph 0 le_rfl,Path.ζ,Path.ζ,hz]
  have hT := s.positive hf t ht
  have hu : X.u t = X.u 0 := by
    rw [s.orbit.u_formula ht hT.ne',s.orbit.u_formula le_rfl s.sheet.ne',hw]
  have hT' : X.T t = X.T 0 := by
    rw [Path.u,Path.u,hd,div_left_inj' (s.orbit.Dpos le_rfl).ne'] at hu
    nlinarith [s.sheet]
  rw [Path.W,Path.W,hT',div_left_inj' (Complex.ofReal_ne_zero.mpr s.sheet.ne')] at hw
  exact ⟨hw,hT'⟩

theorem closes (hf : Differentiable ℂ F) (hp : 0 < p) (hτ : Clock p X τ)
    (hs : X.s (τ (2*π)) = X.s 0) : Returns X (τ (2*π)) := by
  have hπ : 0 < 2*π := by positivity
  have hpos := τ.strictMono hπ
  rw [hτ.zero] at hpos
  have hl : X.L (τ (2*π)) = X.L 0 := by
    rw [← Path.norm_ζ,← Path.norm_ζ,s.orbit.ζ_formula s.pos hpos.le,
      s.orbit.ζ_formula s.pos le_rfl,hs]
  have hnorm : ‖X.z (τ (2*π))‖ = ‖X.z 0‖ := by
    unfold Path.L at hl
    nlinarith [norm_nonneg (X.z 0),norm_nonneg (X.z (τ (2*π)))]
  have he := s.orbit.polar hτ s.label hp s.pos s.real
  have hz := he (2*π) hπ.le
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.exp_two_pi_mul_I,
    mul_one,hnorm,← s.real] at hz
  obtain ⟨hy,ht⟩ := s.recover hf hpos.le hs hz
  refine ⟨hpos,hz,hy,ht,τ π,⟨?_,τ.strictMono (by linarith [pi_pos])⟩,?_⟩
  · exact hτ.zero ▸ τ.strictMono pi_pos
  have he' := he π pi_pos.le
  rw [Complex.exp_pi_mul_I,mul_neg_one] at he'
  intro hn
  rw [hn] at he'
  have hzero : X.z 0 = 0 := by
    linear_combination (1/2:ℂ) * he' + (1/2:ℂ) * s.real
  have hL := s.pos
  simp [Path.L,hzero] at hL

end Shot

/-- Select a trajectory for every initial radius and apply the scalar
fixed point argument to the resulting family of reparametrized radii. -/
theorem return_on_graph (hex : Forward C F) (h : Small p q)
    (hc : C ∈ Icc (0:ℝ) (2+1/1000)) (hf : Differentiable ℂ F)
    (hC : 2*(1+(10*q)^2) < C*(1-q))
    (hJ : ∀ w, HasDerivAt J (kernel p q F w) w)
    (hU : ∀ w, U (Complex.exp w) = H p q w * J w)
    (hb : ∀ z, z ≠ 0 → ‖z‖ ≤ 4*q^4 → ‖U z‖ ≤ 10*q) :
    ∃ (x : ℝ) (X : Path) (d : ℝ), Shot p q C F U x X ∧ Returns X d := by
  have hq := h.qpos
  have hp := h.pos
  have hs : ∀ x : ℝ, ∃ (X : Path) (τ : ℝ ≃o ℝ), x ∈ Icc (q^4) (4*q^4) →
      Shot p q C F U x X ∧ Clock p X τ := by
    intro x
    by_cases hx : x ∈ Icc (q^4) (4*q^4)
    · obtain ⟨X,hX⟩ := shoot hex h hc hf hC hJ hU hb hx
      obtain ⟨τ,hτ⟩ := hX.orbit.clock hp (fun t ht => (hX.trap _ ht).2)
      exact ⟨X,τ,fun _ => ⟨hX,hτ⟩⟩
    exact ⟨⟨0,0,0⟩,OrderIso.refl ℝ,fun h => (hx h).elim⟩
  choose X τ hX using hs
  let f := fun x => (X x).s ∘ τ x
  have hi : ∀ x ∈ Icc (q^4) (4*q^4), f x 0 = x := by
    intro x hx
    simp only [f,Function.comp_apply,(hX x hx).2.zero,(hX x hx).1.start]
  obtain ⟨x,hx,he⟩ := fixed_return
    (v := driver p q C J) (d := 2*π)
    (driver_smooth hp (by positivity) hJ) (by positivity)
    (by linarith [show 0 ≤ q^4 by positivity]) hi
    (fun x hx => (hX x hx).1.radial_deriv hp (hX x hx).2 hc hf hU)
    (fun x hx t ht => (hX x hx).1.trap _ ((hX x hx).2.nonneg ht))
  obtain ⟨s,hτ⟩ := hX x hx
  simp only [f,Function.comp_apply,hτ.zero] at he
  exact ⟨x,X x,_,s,s.closes hf hp hτ he⟩

theorem auxiliary_return (hex : Forward C F) (h : Small p q) (hp : rotation p = 1)
    (hf : Differentiable ℂ F) (hF : ∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ 1) (hj : jump p q F = 0)
    (hc : C ∈ Icc (0:ℝ) (2+1/1000)) (hC : 2*(1+(10*q)^2) < C*(1-q)) :
    ∃ (X : Path) (d : ℝ), Orbit C F X ∧ X.p 0 = p ∧ Returns X d ∧
      ∀ t, 0 ≤ t → X.s t ∈ Icc (q^4) (4*q^4) := by
  obtain ⟨J,U,hJ,hU,hb⟩ := graph h hp hf hF hj
  obtain ⟨_,X,d,s,hr⟩ := return_on_graph hex h hc hf hC hJ hU hb
  exact ⟨X,d,s.orbit,s.label,hr,s.trap⟩

end Stability.Slit
