import Stability.AppendixC.SlitSum

/-! Algebra of scalar multipliers. -/
noncomputable section
namespace Stability.Slit
open Plane Pad Power Scalar.Numeric Finset
variable {n : ℕ} {f g : ℕ → Space n → ℝ} {u v : Space n → ℝ}

namespace Times

theorem times (hu : Times u) (hf : Named f) : Named (fun e x => u x * f e x) := hu hf

theorem times_right (hu : Times u) (hf : Named f) : Named (fun e x => f e x * u x) := by
  simpa only [mul_comm] using hu hf

theorem name (hu : Times u) : Named (fun _ x => u x) := by
  simpa using hu Named.one

theorem one : Times (fun _ : Space n => (1:ℝ)) := by intro f hf; simpa using hf
theorem zero : Times (fun _ : Space n => (0:ℝ)) := by intro f hf; simpa using rat (n := n) 0 hf

theorem add (hu : Times u) (hv : Times v) : Times (fun x => u x + v x) := by
  intro f hf
  simpa only [add_mul] using (hu hf).add (hv hf)

theorem sub (hu : Times u) (hv : Times v) : Times (fun x => u x - v x) := by
  intro f hf
  simpa only [sub_mul] using (hu hf).sub (hv hf)

theorem neg (hu : Times u) : Times (fun x => -u x) := by
  intro f hf
  simpa only [neg_mul] using (hu hf).neg

theorem mul (hu : Times u) (hv : Times v) : Times (fun x => u x * v x) := by
  intro f hf
  simpa only [mul_assoc] using hu (hv hf)

theorem pow (hu : Times u) (m : ℕ) : Times (fun x => u x ^ m) := by
  induction m with
  | zero => intro f hf; simpa using hf
  | succ m ih => intro f hf; simpa only [pow_succ] using (ih.mul hu) hf

end Times
end Stability.Slit
