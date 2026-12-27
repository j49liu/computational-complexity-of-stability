import Stability.Section08.BalanceControl
import Stability.Section08.LowDegrees

/-! # A finite-arc criterion for the remaining cubic construction

Both inequalities here concern trajectories on compact intervals.
There is no completeness or stability hypothesis on either answer. -/
noncomputable section
namespace Stability.Uniform.Balance
open Plane Pad Power
variable {n d i k : ℕ}

theorem of_arcs (i k : ℕ → ℕ) (hi : Primrec i) (hk : Primrec k)
    (hd : ∀ e, Poly.Domain n 3 (i e)) (hh : ∀ e, Homogeneous 3 (Poly.field n (i e)))
    (hh' : ∀ e (c : ℝ) x, loss n (k e) (c • x) = c^4 * loss n (k e) x)
    (hp : ∀ e x, 0 ≤ loss n (k e) x)
    (H : ∀ e, Energy (Poly.field n (i e)) (loss n (k e)))
    (hfin : ∀ e, Index.FiniteSection e → ∃ L : ℝ, (H e).Allowance L)
    (hinf : ∀ e, ¬ Index.FiniteSection e →
      ∀ δ : ℝ, 0 < δ → ∃ (v : ℝ → Space n) (T : ℝ), 0 ≤ T ∧ ‖v 0‖ < δ ∧
        (∀ t ∈ Set.Icc 0 T, HasDerivAt v (Poly.field n (i e) (v t)) t) ∧ 1 ≤ ‖v T‖) :
    Source n := by
  refine ⟨i,k,hi,hk,fun e => ⟨⟨hd e,hh e,hh' e,hp e,⟨H e⟩⟩,?_,?_⟩⟩
  · intro hf
    obtain ⟨L,hL⟩ := hfin e hf
    exact hL.controlled (Poly.name _ _).locallyLipschitz (hd e).1 loss_smooth.continuous (hp e)
  intro hs
  by_contra he
  obtain ⟨δ,hδ,hu⟩ :=
    (arc_stability (Poly.name _ _).locallyLipschitz (hd e).1).mp hs 1 one_pos
  obtain ⟨v,T,ht,h₀,hv,h₁⟩ := hinf e he δ hδ
  exact (hu v T ht h₀ hv).not_ge h₁

end Stability.Uniform.Balance
