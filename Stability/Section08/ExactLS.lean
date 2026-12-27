import Stability.Section03.LSTheorem
import Stability.Section10.MomentClassification
import Stability.Section10.DegreePadding

/-! # Theorem 8.1 from Theorems 3.1 and 10.1

Choose the first jet and a single sufficiently large degree in the
four-dimensional construction. The dimension of the ensuing quadratic
lift is then fixed before the target degree and the input index. -/
noncomputable section
namespace Stability
open Plane Pad Power Scalar Rates Gaussian PowerPadding

theorem flat_of_first_jet {n i : ℕ} (h : ZeroJet 1 (Poly.field n i)) :
    HasFDerivAt (𝕜 := ℝ) (Poly.field n i) 0 0 := by
  have hj := congrArg norm (h 1 le_rfl)
  rw [norm_iteratedFDeriv_one,norm_zero,norm_eq_zero] at hj
  have hf : ContDiff ℝ 1 (Poly.field n i) := (smooth_list _).of_le (by simp)
  exact hj ▸ (hf.differentiable one_ne_zero 0).hasFDerivAt

theorem quadratic_ls_family :
    ∃ m, ∃ g : ℕ → ℕ, Computable g ∧ ∀ e,
      Poly.Domain m 2 (g e) ∧ (ODE.LS (Poly.field m (g e)) ↔ FiniteRows e) := by
  obtain ⟨a,ha⟩ := four_local 1
  let D := max a 2
  have hd : 2 ≤ D := le_max_right _ _
  obtain ⟨f,hf,h⟩ := ha D (le_max_left _ _)
  obtain ⟨m,_,g,hg,hg'⟩ := Moments.Polynomial.list_lift 2 hd
  refine ⟨m,g ∘ f,hg.to_comp.comp hf,fun e => ?_⟩
  obtain ⟨⟨hD,hz,_⟩,he⟩ := h e
  have hb := ((Endpoint.Code.exactDegree_iff _ (by omega : 0 < D)).mp hD.2).1
  obtain ⟨hv,hs,_⟩ := hg' _ hb hD.1 (flat_of_first_jet hz)
  exact ⟨hv,hs.trans he⟩

theorem exact_degree_ls :
    ∃ n₀, ∀ n ≥ n₀, ∀ d ≥ 2,
      CompleteOn PiThree (Poly.Domain n d) (fun i => ODE.LS (Poly.field n i)) := by
  obtain ⟨m,f,hf,h⟩ := quadratic_ls_family
  refine ⟨m+2,fun n hn d hd => ?_⟩
  obtain ⟨g,hg,hg'⟩ := DegreePad.padding hn hd
  refine ⟨(Poly.upper n d).1,hard_of_complete_index finiteRows_complete
    (hg.to_comp.comp hf) (fun e => ?_)⟩
  obtain ⟨hv,hs⟩ := hg' _ (h e).1
  exact ⟨hv,hs.ls.trans (h e).2⟩

end Stability
