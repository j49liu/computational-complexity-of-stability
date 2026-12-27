import Stability.Section07.HomExtendFamily
import Stability.Section07.HomDamped

/-! # From four-dimensional damped fields to all odd degrees above a threshold

The effective family may depend on the degree. The first admissible
degree works in every dimension after the independent scalar equations
are appended. -/
namespace Stability.Homogeneous
open Plane Filter Radial.Lift

theorem EscapeReduction.of_damped {k : ℕ} {g : ℕ → ℕ} {δ : ℕ → ℝ}
    {G : U → U} {Q : U → ℂ} {L : ℕ → U → ℝ} (hg : Computable g)
    (h : ∀ e, Damped (Poly.field 2 (g e)) k (δ e) G Q (L e))
    (yes : ∀ e, Index.Total e → ODE.GAS (Poly.field 2 (g e)))
    (no : ∀ e, ¬ Rates.Universal.U e 0 → ∃ x, Escapes (Poly.field 2 (g e)) x) :
    EscapeReduction 2 (k+1) HaltsZero := by
  apply EscapeReduction.of_sections hg
  intro e
  refine ⟨Poly.homogeneous_domain (Nat.succ_pos _) (h e).hom ?_,(h e).hom,
    fun _ => (h e).unique,yes e,no e⟩
  obtain ⟨x,hx⟩ := exists_ne (0 : Pad.Power.Space 2)
  exact ⟨x,fun he => hx ((h e).unique.mp he)⟩

theorem EscapeReduction.of_eventually
    (h : ∀ᶠ l : ℕ in atTop, EscapeReduction 2 (2*(l+1)+1) HaltsZero) :
    ∃ d₀ ≥ 3, ∀ n ≥ 2, ∀ d ≥ d₀, Odd d → EscapeReduction n d HaltsZero ∧
      CompleteOn REPred (fun i => Poly.Domain n d i ∧ Homogeneous d (Poly.field n i))
        (fun i => ODE.LAS (Poly.field n i)) ∧
      CompleteOn REPred (fun i => Poly.Domain n d i ∧ Homogeneous d (Poly.field n i))
        (fun i => ODE.GAS (Poly.field n i)) := by
  obtain ⟨l,hl⟩ := eventually_atTop.1 h
  refine ⟨2*(l+1)+1,by omega,EscapeReduction.above_four ?_⟩
  rintro d hd ⟨k,hk⟩
  rw [show d = 2*((k-1)+1)+1 by omega]
  exact hl _ (by omega)

end Stability.Homogeneous
