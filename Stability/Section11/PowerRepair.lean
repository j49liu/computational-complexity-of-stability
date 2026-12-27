import Stability.Section11.PowerCoordinates

/-! Approximation by exact zeros of real analytic germs.
The induction is on the dimension of the domain. -/
noncomputable section
namespace Stability.PowerBound
open Filter Set Topology


open Module

theorem repair (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Repair E := by
  suffices H : ∀ n : ℕ, ∀ F : Type, ∀ [NormedAddCommGroup F] [NormedSpace ℝ F]
      [FiniteDimensional ℝ F], finrank ℝ F = n → Repair F from H _ E rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro F _ _ _ hd f hf r x hx he
    by_cases h : f =ᶠ[𝓝 0] 0
    · exact ⟨x,by simpa using Flat.zero r F,hx.eventually h⟩
    have h0 : f 0 = 0 := tendsto_nhds_unique (hf.continuousAt.tendsto.comp hx) he.small
    obtain ⟨v,hv,hv'⟩ := direction hf h0 h
    obtain ⟨l,hl⟩ := functional hv
    have H : Repair (hyperplane l) := ih _ ((dimension_drop hl).trans_eq hd) _ rfl
    exact repair_at_line hl H hf hv' hx he


end Stability.PowerBound
