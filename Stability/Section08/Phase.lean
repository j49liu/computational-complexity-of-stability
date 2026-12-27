import Stability.Section08.Base

/-! # Simultaneous resonant phases at arbitrarily small energy

Assign half the energy budget to the pure rotations. Positivity of the
integer coordinates leaves a positive interval for the common value of B.
The phase of each rotating coordinate is then chosen independently. -/
noncomputable section
namespace Stability.Uniform.Base
open Filter Topology

theorem resonance_input {k : ℕ} (m : Fin k → ℕ) (hp : ∀ i, 0 < m i)
    {ε : ℝ} (he : 0 < ε) :
    ∃ x : Base k, energy x < ε ∧ 0 < alpha x ∧ x.2.2.2 ≠ 0 ∧
      freq x = (fun i => (m i : ℝ)) ∧
      ∀ i, ((star (x.2.1 i))^2 * (x.1^2/2)^(m i)).re = B x := by
  let a := (ε/2) / (1 + ∑ i, (m i : ℝ))
  have ha : 0 < a := by unfold a; positivity
  have hrot : a + ∑ i, a * (m i : ℝ) = ε/2 := by
    rw [← Finset.mul_sum,show a + a * (∑ i, (m i : ℝ)) =
      a * (1 + ∑ i, (m i : ℝ)) by ring]
    exact div_mul_cancel₀ _ (by positivity)
  have hr : ∀ᶠ b : ℝ in 𝓝[>] 0, ∀ i, b < a * (m i : ℝ) * (a/2)^(m i) := by
    refine eventually_all.mpr fun i => (eventually_lt_nhds ?_).filter_mono nhdsWithin_le_nhds
    have := hp i
    positivity
  have hs : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b ∧ b < ε/2 :=
    eventually_mem_nhdsWithin.and ((eventually_lt_nhds (half_pos he)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨b,⟨hb,hb'⟩,hphase⟩ := (hs.and hr).exists
  choose y hy hz using fun i => select_phase (half_pos ha) hb (hphase i)
  let x : Base k := (Real.sqrt a,y,0,Real.sqrt b)
  have hα : alpha x = a := by
    change ‖(Real.sqrt a : ℂ)‖^2 = a
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt ha.le]
  have hB : B x = b := by simp [B,x,Real.sq_sqrt hb.le]
  have hX (i) : X x i = a * (m i : ℝ) := hy i
  refine ⟨x,?_,hα.symm ▸ ha,(Real.sqrt_pos_of_pos hb).ne',?_,?_⟩
  · simp only [energy,hα,hX,hrot,hB]
    linarith
  · funext i
    rw [freq,hX,hα,mul_div_cancel_left₀ _ ha.ne']
  intro i
  rw [hB]
  change ((star (y i))^2 * ((Real.sqrt a : ℂ)^2/2)^(m i)).re = b
  rw [← Complex.ofReal_pow,Real.sq_sqrt ha.le]
  simpa using hz i

end Stability.Uniform.Base

