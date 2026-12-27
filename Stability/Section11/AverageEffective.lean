import Stability.Section11.AverageDecide

/-! The effective part of Proposition 11.3. Only analytic statements
enter the remaining necessity argument. -/
noncomputable section
namespace Stability.Average
open Plane Pad Power

theorem finite_test (n : ℕ) : PrimrecPred (FiniteTest n) :=
  (QE.feasible_pr.comp (Words.formula_pr n)).of_eq (Words.feasible_iff n)

theorem inequalities (n : ℕ) :
    PrimrecPred (fun w => Inequalities (table n w) (2*(w.1+1))) :=
  (finite_test n).of_eq (fun _ => test_iff_inequalities _ _)

theorem enumerable (n : ℕ) : REPred (search n) :=
  search_re n (finite_test n).computablePred.to_re

theorem complete_of_analysis {n : ℕ} (hl : IsolatedPower n)
    (hd : ∀ i F, Accepts (n := n) i F → Nonexpansion.Admissible F → AnalyticData F) :
    CompleteOn REPred (Nonexpansion.Valid n) (Nonexpansion.Local n) :=
  complete_of_test hl hd (finite_test n).computablePred.to_re

end Stability.Average
