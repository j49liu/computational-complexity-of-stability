import Stability.Section08.CompileReverse

/-! # Odd homogeneous compilation for forward Lyapunov stability -/
noncomputable section
namespace Stability.Uniform
open Plane

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem compile_odd (u : E ≃L[ℝ] (Fin (n+2) → ℝ)) (f : ℕ → E → E)
    (hp : ∀ i, ∃ p : MvPolynomial (Option (Fin (n+2))) ℚ,
      ∀ (e : ℕ) x, eval e (u x) p = u (f e x) i)
    (ho : ∀ e x, f e (-x) = -f e x)
    (hne : ∀ e, ∃ x, (∑ i, u x i ^ 2) = 1 ∧ f e x ≠ 0) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, Odd d → ∃ g : ℕ → ℕ, Primrec g ∧ ∀ e,
      Poly.Domain n d (g e) ∧ Homogeneous d (Poly.field n (g e)) ∧
      ∃ F : E → E, LocallyLipschitz F ∧ Homogeneous d F ∧
        (∀ x, (∑ i, u x i ^ 2) = 1 → F x = f e x) ∧
        (ODE.LS (Poly.field n (g e)) ↔ ODE.LS F) := by
  obtain ⟨d₀, h⟩ := compile_reverse u f hp ho hne
  refine ⟨d₀, fun d hd hodd => ?_⟩
  obtain ⟨g, hg, hfield⟩ := h d hd hodd
  refine ⟨g, hg, fun e => ?_⟩
  obtain ⟨hdg, hhom, F, hl, hF, hs, hls, _⟩ := hfield e
  exact ⟨hdg, hhom, F, hl, hF, hs, hls⟩

end Stability.Uniform
