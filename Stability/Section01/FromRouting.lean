import Stability.Section01.Realization
import Stability.Section07.PatchTheorem

/-! Combine the chart construction with the degree, padding and
representation results. The routing hypothesis is entirely in the
three chart coordinates with a continuous scalar input. -/
noncomputable section
namespace Stability
open Plane Pad Power Scalar Rates PowerPadding Radial Radial.Lift

variable {J l d : ℕ} {K : ℝ}

theorem Radial.ChartFamily.with_jet (D : ChartFamily 2 d K) {p : ℕ}
    (jet : ∀ e, Gaussian.ZeroJet p (D.V e).field) :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ e, AttractionInput 2 d p K (g e) ∧
      (ODE.LAS (Poly.field 2 (g e)) ↔ Index.Cofinite e) ∧
      (ODE.GAS (Poly.field 2 (g e)) ↔ Index.Total e) := by
  refine ⟨Template.program D.C.m D.table,Template.program_pr _ _,fun e => ?_⟩
  have hf : LocallyLipschitz (D.V e).field := by
    rw [← D.identity,← Template.program_field]
    exact (Poly.name _ _).locallyLipschitz
  unfold AttractionInput Promised Poly.Domain
  rw [Template.program_field,D.identity]
  have hd : Poly.ExactDegree d (Poly.decode 2 (Template.program D.C.m D.table e)) := by
    rw [Template.program,Poly.decode_encode]
    exact D.exact _
  exact ⟨⟨⟨⟨(D.V e).law.zero,hd⟩,(D.instanceAt e).restricted hf⟩,jet e⟩,
    (D.instanceAt e).attraction hf⟩

variable {P : Patch J} {B : Constants K} {b : Budget} (hJ : 0 < J)
  (h : P.Fits l) (hv : P.Sound B.m) (route : P.Routing B l b)

include hJ h hv route

theorem main_from_routing :
    ∃ d₀, ∀ m : ℕ,
      ListResult (m+2) ∧ TaylorResult (m+2) ∧ NonpolyResult (m+2) ∧
      ∀ d : ℕ, d₀ ≤ d → PolynomialResult (m+2) d := by
  obtain ⟨d₀,H⟩ := P.all_degrees hJ h hv route 0
  exact main_from_charts (K := K) ⟨d₀,fun d hd => ⟨(H d hd).choose⟩⟩

theorem promises_from_routing (hK : 1 ≤ K) (p : ℕ) :
    ∃ d₀, ∀ n, StrongEntire (n+2) p K ∧ ∀ d ≥ d₀, StrongPolynomial (n+2) d p K := by
  obtain ⟨d₀,H⟩ := P.all_degrees hJ h hv route p
  refine promises_from_attraction hK ⟨d₀,fun d hd => ?_⟩
  obtain ⟨D,jet⟩ := H d hd
  obtain ⟨g,hg,he⟩ := D.with_jet jet
  exact ⟨g,hg.to_comp,he⟩

end Stability
