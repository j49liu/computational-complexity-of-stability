import Stability.Section08.Existence
import Stability.Section08.Grid
import Stability.Section08.Phase
import Stability.Section08.Ratios

/-! # Lemma 8.3. Uniform output bound and realization of each positive zero -/
noncomputable section
namespace Stability.Uniform
open Set Filter Topology
variable {k D : ℕ} {P : MvPolynomial (Fin k) ℤ}

namespace Base
variable {v : ℝ → Base k}

def Exceptional (P : MvPolynomial (Fin k) ℤ) (x : Base k) : Prop :=
  0 < alpha x ∧ ∃ m : Fin k → ℕ, gridValue P m = 0 ∧
    ∀ i, |(m i : ℝ) - freq x i| < 1/4

theorem Orbit.vanish (h : Orbit D P v) (hs : energy (v 0) ≤ 1) (hd : 1 ≤ D)
    (h0 : ¬ (0 < alpha (v 0) ∧ (v 0).2.2.2 ≠ 0)) :
    (fun t => output D (v t)) = (0 : ℝ → ℝ) := by
  funext t
  rw [output,h.alpha_eq]
  by_cases ha : 0 < alpha (v 0)
  · have hw := (h.w_zero_iff hs t).mpr (not_ne_iff.mp (fun hn => h0 ⟨ha,hn⟩))
    simp [hw]
  have hh := le_antisymm (not_lt.mp ha) (alpha_nonneg _)
  simp [hh,zero_pow (by omega : 2*D ≠ 0)]

variable [Nonempty (Fin k)]

/-- The constant depends only on the input polynomial and the degree bound. -/
theorem uniform_bound (hd : 1 ≤ D) (hp : P.totalDegree ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ v, Orbit D P v → energy (v 0) ≤ 1 →
      Exceptional P (v 0) ∨
        (MeasureTheory.Integrable (fun t => output D (v t)) ∧
          (∫ t, output D (v t)) ≤ C) := by
  obtain ⟨K,hK,hg⟩ := grid_approx P hd hp
  have hc : 0 < 16*K+Real.pi := by linarith [Real.pi_pos]
  refine ⟨_,hc,fun v h hs => ?_⟩
  by_cases hn : 0 < alpha (v 0) ∧ (v 0).2.2.2 ≠ 0
  · obtain ⟨ha,hw⟩ := hn
    obtain ⟨ha',_,hX⟩ := pieces _ hs
    obtain ⟨hy,hz⟩ := coeff_bounds hs
    have hm (i : Fin k) : alpha (v 0) * freq (v 0) i ≤ 1 := by
      rw [freq,mul_div_cancel₀ _ ha.ne']
      exact hX i
    have hn' (i : Fin k) : 0 ≤ freq (v 0) i := div_nonneg (X_nonneg _ _) ha.le
    exact (test (gridValue P) (h.ratios hd hp hs ha hw) hy hz hK
      (hg _ ha ha' _ hn' hm)).imp_left (fun hm' => ⟨ha,hm'⟩)
  right
  change MeasureTheory.Integrable (fun t => output D (v t)) ∧
    MeasureTheory.integral _ (fun t => output D (v t)) ≤ _
  rw [h.vanish hs hd hn]
  exact ⟨MeasureTheory.integrable_zero _ _ _,by simpa using hc.le⟩

theorem Orbit.diverges (h : Orbit D P v) (hd : 1 ≤ D) (hp : P.totalDegree ≤ D)
    (hs : energy (v 0) ≤ 1) (ha : 0 < alpha (v 0)) (hw : (v 0).2.2.2 ≠ 0)
    {m : Fin k → ℕ} (hm : gridValue P m = 0) (hf : freq (v 0) = fun i => (m i : ℝ))
    (he : ∀ i, (yCoeff (v 0) i * zCoeff (v 0)^m i).re = B (v 0)) :
    Tendsto (fun t => ∫ s in (0:ℝ)..t, output D (v s)) atTop atTop := by
  have hr := h.ratios hd hp hs ha hw
  rw [hf,gridValue_cast,hm,Int.cast_zero,mul_zero] at hr
  obtain ⟨hy,hz⟩ := coeff_bounds hs
  exact divergent hr hy hz he (h.output_identity hs hw)

/-- The exact resonance has arbitrarily small squared norm. -/
theorem realize (hd : 1 ≤ D) (hp : P.totalDegree ≤ D)
    {m : Fin k → ℕ} (hm : gridValue P m = 0) (hpos : ∀ i, 0 < m i)
    {ε : ℝ} (he : 0 < ε) :
    ∃ v, Orbit D P v ∧ energy (v 0) < ε ∧ 0 < alpha (v 0) ∧
      freq (v 0) = (fun i => (m i : ℝ)) ∧
      Tendsto (fun t => ∫ s in (0:ℝ)..t, output D (v s)) atTop atTop := by
  obtain ⟨x,hx,ha,hw,hf,hc⟩ := resonance_input m hpos (lt_min he one_pos)
  obtain ⟨hx',hs⟩ := lt_min_iff.mp hx
  obtain ⟨v,h,rfl⟩ := orbit_exists D P hs.le
  exact ⟨v,h,hx',ha,hf,h.diverges hd hp hs.le ha hw hm hf hc⟩

end Base
end Stability.Uniform
