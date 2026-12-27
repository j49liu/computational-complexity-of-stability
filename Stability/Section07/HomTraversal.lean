import Stability.Section07.HomReaches
import Stability.Section08.Clock

/-! A positive-speed path determines a clock and a normalized
argument. Its forward hits give the ordinary chart epochs. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport

open Radial Radial.Lift Stability.Uniform
variable {K : ℝ} {γ : ℝ → U} {d : ℝ → ℝ}

theorem positive_traversal (Z : Probe.Site K) (e : ℕ)
    (hd : Continuous d) (hp : ∀ t, 0 ≤ t → 0 < d t)
    (hm : ∀ t, HasDerivAt γ (d t • Probe.field Z.L.G (Z.param e) (γ t)) t)
    (ha : ∀ t, 0 ≤ t → γ t ∈ Z.R.N) (hz : Z.L.Q (Z.param e) (γ 0) ≠ 0)
    (hi : {t | 0 ≤ t ∧ Ray (Z.L.Q (Z.param e) (γ t))}.Infinite) :
    ∃ σ φ, Z.Traversal e γ σ d φ ∧ ∀ i, ∃ x, Cut φ (Z.mark i) x := by
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hm t).continuousAt
  let q (t) := (d t : ℂ) * Z.L.H (Z.param e) (γ t)
  have hq : Continuous q := (Complex.continuous_ofReal.comp hd).mul
    ((Probe.smooth _ _ _).continuous.comp hc)
  let y := Z.L.Q (Z.param e) ∘ γ
  have hy : Continuous y := (Probe.smooth _ _ _).continuous.comp hc
  have hq' (t) : HasDerivAt y (q t * y t) t := by
    have hQ : ContDiff ℝ 1 (Z.L.Q (Z.param e)) := Probe.smooth _ _ _
    have hv := ((hQ.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t (hm t)
    rw [map_smul,Z.L.chain_rule,Complex.real_smul,← mul_assoc] at hv
    exact hv
  obtain ⟨z,hz₀,hz'⟩ := starts hz Z.pos
  rw [← Z.width] at hz₀
  let g t := d t * Z.turn e (γ t)
  have hg : Continuous g := hd.mul (continuous_const.mul ((Inspection.regular _ _).continuous.comp hc))
  let ψ t := z + Uniform.clock g t
  have hψ (t) : HasDerivAt ψ (g t) t := (clock_deriv hg t).const_add _
  have cψ : Continuous ψ := continuous_iff_continuousAt.mpr fun t => (hψ t).continuousAt
  have h₀ : ψ 0 = z := by simp [ψ,clock_zero]
  have hr (t) (ht : 0 ≤ t) : Ray (y t) ↔ ∃ j : ℤ, ψ t = (j:ℝ)*Z.B.w := by
    rw [Z.width]
    apply ray_all Z.pos (by rw [h₀]; exact hz') hy.continuousOn hq.continuousOn
      (fun s _ => hq' s) cψ.continuousOn _ ht
    intro s _
    refine (hψ s).congr_deriv ?_
    simp only [g,q,Probe.Site.turn,Probe.H,Probe.im,Complex.mul_im,Complex.ofReal_im,
      Complex.ofReal_re,zero_mul,add_zero]
    ring
  have hstart : ψ 0 ∈ Ico 0 Z.B.w := h₀.symm ▸ hz₀
  have cv : Continuous (Uniform.clock d) :=
    continuous_iff_continuousAt.mpr fun t => (clock_deriv hd t).continuousAt
  refine ⟨_,ψ,⟨hc.continuousOn,cv.continuousOn,hd.continuousOn,cψ.continuousOn,clock_zero _,
    hstart,by rw [h₀]; exact hz',ha,fun t _ => clock_deriv hd t,fun t _ => hm t,
    fun t _ => hψ t,fun j t ht he => ⟨(hr t ht.le).mpr ⟨j,by simpa using he⟩,hp _ ht.le⟩⟩,?_⟩
  apply reaches_turns Z.B.turn (fun t _ => hψ t) hstart
  · intro t ht he
    have h := (hr t ht).mpr he
    exact mul_pos (hp t ht) (mul_pos Z.pos (Z.L.up _ _ h (Z.upward _
      (Inspection.positive _ _) _ h)))
  exact hi.mono fun t h => ⟨h.1,(hr t h.1).mp h.2⟩


end Stability.Homogeneous
