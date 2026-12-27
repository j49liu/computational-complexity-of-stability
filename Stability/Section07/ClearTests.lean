import Stability.Section07.Sensor

/-! Clear the inspection denominators simultaneously. The top
coefficient is evaluated by replacing the second sensor by zero. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric

open Filter Topology
namespace Sensor
variable (D Y : Polynomial)

def test (p : Test) (a : ℝ) (u : U) (s : ℝ) :=
  Separation.eval (pair u (sensor D Y a u s)) p

def limit (p : Test) (u : U) := Separation.eval (pair u 0) p

def Cleared (p : Test) (J : ℕ) :=
  Grade (4*J) (fun a u s => factor D Y a u s ^ J * test D Y p a u s)
    (fun _ u => limit p u)

theorem clears (p : Test) : ∀ᶠ J : ℕ in atTop, Cleared D Y p J := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    filter_upwards with J
    apply ((power D Y J).mul (Grade.scalar (MvPolynomial.C c))).congr
    all_goals intros; simp [test,limit,Separation.eval,readAt]
  | add p q hp hq =>
    filter_upwards [hp,hq] with J H L
    exact (Grade.add H L).congr (by intros; simp [test,mul_add])
      (by intros; simp [limit])
  | mul_X p i hp =>
    obtain ⟨n,hn⟩ := eventually_atTop.mp hp
    filter_upwards [eventually_gt_atTop n] with J hJ
    obtain ⟨J,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show J ≠ 0 by omega)
    have h := Grade.mul (hn J (by omega)) (axis D Y i)
    unfold Cleared
    rw [Nat.mul_succ]
    apply h.congr
    · intros
      simp [test,Separation.eval,pow_succ]
      ring
    intros
    simp [limit,Separation.eval]

def weight (S Ψ : Test) (J : ℕ) (a : ℝ) (u : U) (s : ℝ) :=
  Barrier.denominator J a s (readAt a u D) (readAt a u Y) *
    test D Y S a u a * test D Y Ψ a u s

def leading (S Ψ : Test) (J : ℕ) (a : ℝ) (u : U) :=
  factor D Y a u a ^ J * test D Y S a u a * limit Ψ u

theorem clears_both {S Ψ : Test} {J : ℕ} (hS : Cleared D Y S J) (hΨ : Cleared D Y Ψ J) :
    Grade (4*J) (weight D Y S Ψ J) (leading D Y S Ψ J) := by
  apply (Grade.mul hΨ (Grade.substitute hS)).congr
  · intros
    simp only [weight,factor,Barrier.denominator,mul_pow]
    ring
  intros
  unfold leading
  ring

end Sensor
end Stability.Radial.Lift
