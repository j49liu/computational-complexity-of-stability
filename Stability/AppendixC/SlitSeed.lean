import Stability.AppendixC.SlitGraph
import Stability.AppendixC.SlitLabels

/-! # Initial data on the invariant graph -/
noncomputable section
namespace Stability.Slit
open Real Set Filter Topology Turns

theorem seed {p q C : ℝ} {F : ℂ → ℂ}
    (h : Small p q) (hp : rotation p = 1) (hf : Differentiable ℂ F)
    (hF : ∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ 1) (hj : jump p q F = 0)
    (hc : C ∈ Icc (0:ℝ) (2+1/1000)) (hC : 2*(1+(10*q)^2) < C*(1-q)) :
    ∃ (z Y : ℂ) (T : ℝ), ‖z‖^2 + (‖Y‖^2 + T^2) = q^4 ∧
      ∀ X : Path, Orbit C F X → X.z 0 = z → X.Y 0 = Y → X.T 0 = T →
        X.p 0 = p ∧ (∀ t, 0 ≤ t → X.s t ∈ Icc (q^4) (4*q^4)) ∧
          ¬ Tendsto X.s atTop (𝓝 0) := by
  obtain ⟨J,U,hJ,hU,hb⟩ := graph h hp hf hF hj
  have hq := h.qpos
  have hp₀ := h.pos
  let L := q^4/(1+p*q^4)
  have hl : 0 < L := by unfold L; positivity
  have hA : q^4-L = p*q^4*L := by
    have he : L*(1+p*q^4) = q^4 := div_mul_cancel₀ _ (by positivity)
    linarith
  let z := ((√L:ℝ):ℂ)
  have hz : ‖z‖^2 = L := by
    rw [show z = _ from rfl,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hl.le]
  let w := U (z^2)
  let T := √((q^4-L)/(1+‖w‖^2))
  have ha : 0 < q^4-L := by rw [hA]; positivity
  have ht : 0 < T := by unfold T; positivity
  have ht' : T^2 = (q^4-L)/(1+‖w‖^2) := Real.sq_sqrt (by positivity)
  let Y := w*(T:ℂ)
  have hy : ‖Y‖^2 + T^2 = q^4-L := by
    rw [show Y = _ from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    linarith [(eq_div_iff (by positivity : 1+‖w‖^2 ≠ 0)).mp ht']
  have hs : ‖z‖^2 + (‖Y‖^2 + T^2) = q^4 := by rw [hy,hz]; ring
  refine ⟨z,Y,T,hs,fun X hX hz₀ hy₀ ht₀ => ?_⟩
  have hs₀ : X.s 0 = q^4 := by rw [Path.s,Path.L,Path.A,hz₀,hy₀,ht₀,hs]
  have hl₀ : X.L 0 = L := by rw [Path.L,hz₀,hz]
  have ht₀' : X.T 0 ≠ 0 := ht₀.symm ▸ ht.ne'
  have hl₀' : 0 < X.L 0 := hl₀.symm ▸ hl
  have hp' : X.p 0 = p := by
    rw [Path.p,hs₀,hl₀,Path.A,hy₀,ht₀,hy,div_eq_iff (by positivity),hA,mul_assoc]
  have hq' : X.q 0 = q := by rw [hX.q_formula hl₀' le_rfl,hp',← h.label]
  have hw : X.W 0 = U (X.ζ 0) := by
    rw [Path.W,Path.ζ,hz₀,hy₀,ht₀]
    exact mul_div_cancel_right₀ w (Complex.ofReal_ne_zero.mpr ht.ne')
  have htrap : ∀ t, 0 ≤ t → X.s t ∈ Icc (q^4) (4*q^4) := by
    intro t ht
    rw [← hq']
    apply hX.graph_trap hc hf hl₀' ht₀' _ _ (J := J) (U := U) _ _ _ hw t ht
    · rwa [hq']
    · rw [hq',hs₀]
      exact ⟨le_rfl,by linarith [show 0 ≤ q^4 by positivity]⟩
    · rwa [hp',hq']
    · rwa [hp',hq']
    · rwa [hq']
  refine ⟨hp',htrap,fun he => ?_⟩
  have hlim : q^4 ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds he
    ((eventually_ge_atTop (0:ℝ)).mono (fun t ht => (htrap t ht).1))
  exact (not_le.mpr (by positivity)) hlim

end Stability.Slit
