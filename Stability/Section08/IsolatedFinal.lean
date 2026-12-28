import Stability.Section08.IsolatedLists
import Stability.Section07.HomExtend
import Stability.Section04.AttractionConstruction

/-! # Corollary 10.4 for homogeneous fields of odd degree

Each new coordinate obeys the scalar equation y' = -y^d.
The origin remains the only equilibrium in every larger dimension. -/

noncomputable section
namespace Stability.Uniform
open Plane

private def IsolatedReduction (n d : ℕ) : Prop :=
  ∃ g : ℕ → ℕ, Primrec g ∧ ∀ e,
    Poly.Domain n d (g e) ∧ Homogeneous d (Poly.field n (g e)) ∧
    (∀ x, Poly.field n (g e) x = 0 ↔ x = 0) ∧
    (ODE.LS (Poly.field n (g e)) ↔ Index.FiniteSection e)

private theorem isolated_pad {m n d : ℕ} (hm : m ≤ n) (hd : 0 < d) (ho : Odd d)
    (h : IsolatedReduction m d) : IsolatedReduction n d := by
  induction n, hm using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    obtain ⟨g,hg,hg'⟩ := ih
    refine ⟨_,(PowerPadding.index_pr n d).comp hg,fun e => ?_⟩
    obtain ⟨hi,hh,hz,hs⟩ := hg' e
    refine ⟨Homogeneous.extension_domain hd hi hh,Homogeneous.homogeneous_lift hh,?_,
      (PowerPadding.tests ho n (g e)).1.trans hs⟩
    rw [PowerPadding.realizes]
    exact PowerPadding.equilibrium hd hz

/-- The lower bound on dimension is independent of the odd degree.
The physical dimension of a list indexed by n is n+2. -/
theorem isolated_homogeneous_ls :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ d ≥ 3, Odd d →
      CompleteOn Scalar.SigmaTwo (fun i => Poly.Domain n d i ∧
        Homogeneous d (Poly.field n i) ∧ (∀ x, Poly.field n i x = 0 → x = 0))
        (fun i => ODE.LS (Poly.field n i)) := by
  obtain ⟨m,h⟩ := Tensor.isolated_lists
  refine ⟨m,fun n hn d hd ho => ?_⟩
  have hm : IsolatedReduction m d := by
    obtain ⟨a,ha⟩ := ho
    rw [show d = 3+2*(a-1) by omega]
    exact h (a-1)
  obtain ⟨g,hg,hg'⟩ := isolated_pad hn (by omega) ho hm
  obtain ⟨U,hu,ha⟩ := Poly.homogeneous_upper n d
  refine ⟨⟨U,hu,fun i hi => ha i ⟨hi.1,hi.2.1⟩⟩,
    hard_of_complete_index Index.finite_complete hg.to_comp (fun e => ?_)⟩
  obtain ⟨hi,hh,hz,hs⟩ := hg' e
  exact ⟨⟨hi,hh,fun x => (hz x).mp⟩,hs⟩

end Stability.Uniform
