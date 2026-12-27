import Stability.AppendixC.SlitEffective
import Stability.AppendixB.FiveProgramDimensions

/-! A scalar Taylor name with a uniform bound on the absolute
mass. Doubling the radius converts this into a computable tail. -/
noncomputable section
namespace Stability.Slit
open Plane Pad Power Scalar.Numeric

def Named {n : ℕ} (f : ℕ → Space n → ℝ) :=
  ∃ (a : ℕ → Multi n → QCode) (M : ℕ → ℕ), Computable₂ a ∧ Computable M ∧
    (∀ e x, HasSum (fun r => monomial x r * val (a e r)) (f e x)) ∧
    ∀ e (R : ℕ) (s : Finset (Multi n)), ∑ r ∈ s, (R:ℝ)^degree r * |val (a e r)| ≤ M R

def NamedC {n : ℕ} (f : ℕ → Space n → ℂ) :=
  Named (fun e x => (f e x).re) ∧ Named (fun e x => (f e x).im)

end Stability.Slit
