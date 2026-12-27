import Stability.Section01.Padding

/-!
# Theorem 1.1 from constructions in four coordinates alone

Only the unqualified classification is propagated. The linear padding
does not preserve a vanishing first jet.
-/

noncomputable section
namespace Stability
open Plane Pad Power Euler Scalar Rates

variable {n d : ℕ}

namespace Padding

theorem valid {e : ℕ} (hd : 1 < d) (h : Poly.Domain n d e) :
    Poly.Domain (n+1) d (index n e) := by
  simp only [Poly.Domain,Poly.field,index,Poly.decode_encode]
  refine ⟨(split n).injective ?_,degree_exact hd h.2⟩
  rw [conjugate,map_zero]
  exact Prod.ext h.1 (by simp [Pad.field])

theorem equivalent (n e : ℕ) :
    (ODE.LS (Poly.field (n+1) (index n e)) ↔ ODE.LS (Poly.field n e)) ∧
    (ODE.LAS (Poly.field (n+1) (index n e)) ↔ ODE.LAS (Poly.field n e)) ∧
    (ODE.GAS (Poly.field (n+1) (index n e)) ↔ ODE.GAS (Poly.field n e)) := by
  simp only [Poly.field,index,Poly.decode_encode]
  have h := conjugate (Poly.decode n e)
  exact ⟨(Cube.conjugate_ls h).trans (Pad.ls 1 _),
    (Cube.conjugate_las h).trans (Pad.las 1 _),(Cube.conjugate_gas h).trans (Pad.gas 1 _)⟩

theorem transfer {C : (ℕ → Prop) → Prop} {A B : ℕ → Prop}
    (hd : 1 < d) (h : Hard C (Poly.Domain n d) A)
    (hu : Upper C (Poly.Domain (n+1) d) B)
    (he : ∀ e, B (index n e) ↔ A e) : CompleteOn C (Poly.Domain (n+1) d) B := by
  refine ⟨hu,?_⟩
  intro Q hQ
  obtain ⟨f,hf,hq⟩ := h Q hQ
  exact ⟨index n ∘ f,(index_pr n).to_comp.comp hf,fun e =>
    ⟨valid hd (hq e).1,(hq e).2.trans (he _).symm⟩⟩

end Padding

theorem PolynomialResult.succ (h : PolynomialResult n d) (hd : 1 < d) :
    PolynomialResult (n+1) d := by
  obtain ⟨hl,ha,hg⟩ := Poly.upper (n+1) d
  exact ⟨Padding.transfer hd h.1.2 hl (fun e => (Padding.equivalent n e).1),
    Padding.transfer hd h.2.1.2 ha (fun e => (Padding.equivalent n e).2.1),
    Padding.transfer hd h.2.2.2 hg (fun e => (Padding.equivalent n e).2.2)⟩

theorem PolynomialResult.taylor (h : PolynomialResult n d) : TaylorResult n := by
  obtain ⟨hl,ha,hg⟩ := Taylor.upper n
  exact ⟨⟨hl,Taylor.of_polynomial h.1.2⟩,⟨ha,Taylor.of_polynomial h.2.1.2⟩,
    ⟨hg,Taylor.of_polynomial h.2.2.2⟩⟩

theorem PolynomialResult.higher (h : PolynomialResult 2 d) (hd : 1 < d) (m : ℕ) :
    PolynomialResult (m+2) d := by
  induction m with
  | zero => exact h
  | succ m ih => exact ih.succ hd

/-- A single common degree threshold works in all physical dimensions
at least four. The two input families need exist only in physical dimension four. -/
theorem main_from_dimension_four {K : ℝ}
    (hls : ∃ d₁, ∀ d : ℕ, d₁ ≤ d → PulseConstruction 2 d)
    (ha : ∃ d₂, ∀ d : ℕ, d₂ ≤ d → AttractionConstruction 2 d K) :
    ∃ d₀, ∀ m : ℕ,
      ListResult (m+2) ∧ TaylorResult (m+2) ∧ NonpolyResult (m+2) ∧
      ∀ d : ℕ, d₀ ≤ d → PolynomialResult (m+2) d := by
  obtain ⟨a,h₁⟩ := hls
  obtain ⟨b,h₂⟩ := ha
  let N := max 2 (max a b)
  have all (m d : ℕ) (hd : N ≤ d) : PolynomialResult (m+2) d := by
    unfold N at hd
    exact (classify (h₁ d (by omega)) (h₂ d (by omega))).1.higher (by omega) m
  refine ⟨N,fun m => ?_⟩
  have h := all m N le_rfl
  exact ⟨h.lists,h.taylor,h.nonpoly,all m⟩

end Stability
