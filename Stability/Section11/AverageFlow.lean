import Stability.Section11.FlowIntegral

/-! Analyticity hypotheses for the Lyapunov certificate of Proposition 11.3. -/
noncomputable section
namespace Stability.Average
open Plane Pad Power
variable {n e : ℕ} {F : Space n → Space n}

theorem analytic_energy (x : Space n) : AnalyticAt ℝ Nonexpansion.energy x := by
  rw [funext (energy_eq (n := n))]
  exact Finset.analyticAt_fun_sum (f := fun (i : Fin (n+2)) y => (Words.coord i y)^2) _
    fun i _ => ((Words.coord i).analyticAt x).pow _

theorem analytic_data (h : Accepts e F) (ha : Nonexpansion.Admissible F) : AnalyticData F := by
  obtain ⟨A,hA⟩ := h.2
  have hf (x : Space n) : AnalyticAt ℝ F x := analytic_field hA x (Set.mem_univ x)
  have hg (x : Space n) : ∃ v, ODE.Solves F x v ∧ AnalyticOnNhd ℝ v (Set.Ici 0) := by
    obtain ⟨γ,hγ⟩ := (ha.2 x).1
    exact Flow.complete_path hf hA.locallyLipschitz hγ
  choose Φ hΦ hΦa using hg
  have hz := (ha.1 0).mpr rfl
  have he := (energy_properties n).2.1
  exact ⟨Φ,hΦ,Flow.analytic_integral hf analytic_energy hz he hΦ,
    fun x t ht => (analytic_energy _).comp (hΦa x t ht)⟩

theorem complete_of_power (h : IsolatedPower n) :
    CompleteOn REPred (Nonexpansion.Valid n) (Nonexpansion.Local n) :=
  complete_of_analysis h (fun _ _ => analytic_data)

end Stability.Average
