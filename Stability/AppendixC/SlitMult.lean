import Stability.AppendixC.SlitScalar

/-! Scalar multipliers that preserve effective Taylor names. -/
noncomputable section
namespace Stability.Slit
open Plane Pad Power Scalar.Numeric

def Times {n : ℕ} (f : Space n → ℝ) :=
  ∀ {g : ℕ → Space n → ℝ}, Named g → Named (fun e x => f x * g e x)

def TimesC {n : ℕ} (f : Space n → ℂ) :=
  Times (fun x => (f x).re) ∧ Times (fun x => (f x).im)

end Stability.Slit
