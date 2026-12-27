import Stability.Section11.PowerRepair

/-! The isolated-zero Łojasiewicz inequality in finite dimension.
Increasing the exponent lets us set the multiplicative constant to one. -/
noncomputable section
namespace Stability.PowerBound
open Filter Set Topology


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ}

theorem isolated (hf : AnalyticAt ℝ f 0) (h0 : f 0 = 0)
    (hz : ∀ᶠ x in 𝓝 (0:E), f x = 0 → x = 0) :
    ∃ j : ℕ, ∀ᶠ x in 𝓝 (0:E), ‖x‖ ^ (j+1) ≤ |f x| := by
  by_contra hn
  have hbad (i : ℕ) : ∃ x, |f x| < ‖x‖ ^ (i+1) ∧ dist x 0 < 1/((i:ℝ)+1) := by
    have h : ¬ ∀ᶠ x in 𝓝 (0:E), ‖x‖ ^ (i+1) ≤ |f x| := fun g => hn ⟨i,g⟩
    obtain ⟨x,hx,hd⟩ := ((not_eventually.mp h).and_eventually
      (Metric.ball_mem_nhds (0:E) (show (0:ℝ) < 1/(i+1:ℝ) by positivity))).exists
    exact ⟨x,lt_of_not_ge hx,hd⟩
  choose x hlt hdist using hbad
  have hx : Tendsto x along (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    exact ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε).filter_mono
      (Ultrafilter.of_le _)).mono fun i hi => (hdist i).trans hi
  have hp (i : ℕ) : 0 < ‖x i‖ := by
    apply norm_pos_iff.mpr
    intro he
    simpa [he,h0] using hlt i
  let r : Rate := ⟨fun i => ‖x i‖,Eventually.of_forall hp,by simpa using hx.norm⟩
  have he : Flat r (fun i => f (x i)) := by
    intro k
    filter_upwards [late k,r.lt_one] with i hi hu
    rw [Real.norm_eq_abs]
    exact (hlt i).trans_le (pow_le_pow_of_le_one (hp i).le hu.le (Nat.le_succ_of_le hi))
  obtain ⟨y,hy,hy'⟩ := repair E f hf r x hx he
  obtain ⟨i,hi,hj,hk⟩ := ((hy 1).and (hy'.and ((hy.near hx).eventually hz))).exists
  have hd : ‖y i - x i‖ < ‖x i‖ := by simpa [r] using hi
  simp [hk hj] at hd

theorem positive (hf : AnalyticAt ℝ f 0) (h0 : f 0 = 0)
    (hp : ∀ᶠ x in 𝓝 (0:E), x ≠ 0 → 0 < f x) :
    ∃ a : ℝ, 0 < a ∧ ∃ j : ℕ, ∀ᶠ x in 𝓝 (0:E), a * ‖x‖ ^ j ≤ f x := by
  have hz : ∀ᶠ x in 𝓝 (0:E), f x = 0 → x = 0 :=
    hp.mono fun _ h he => by_contradiction fun hn => (h hn).ne' he
  obtain ⟨j,hj⟩ := isolated hf h0 hz
  refine ⟨1,one_pos,j+1,?_⟩
  filter_upwards [hj,hp] with x hi hx
  have h : 0 ≤ f x := by
    by_cases g : x = 0
    · simp [g,h0]
    exact (hx g).le
  simpa [abs_of_nonneg h] using hi


end Stability.PowerBound
