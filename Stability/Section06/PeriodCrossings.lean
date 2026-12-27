import Stability.Section06.PeriodPairs
import Stability.Section06.PeriodTypes
import Stability.Section06.PeriodCoordinateFit
import Stability.Section06.PeriodRatioFit

/-! # From transverse, labelled crossings to the smooth factors -/
noncomputable section
namespace Stability.Period.Routing
open Set Filter Topology Real
variable {ι : Type} [Fintype ι] {S K : Set (Point ι)} {p : Point ι → Point Output}

structure Transverse (S : Set (Point ι)) (p : Point ι → Point Output) : Prop where
  opened : IsOpen S
  smooth : ∀ x ∈ S, ContDiffAt ℝ 1 p x
  curves : ∀ x ∈ S, OnCurves (p x)
  disjoint : ∀ x ∈ S, p x .radius₁ ≠ 0 ∨ p x .radius₂ ≠ 0
  first : ∀ x ∈ S, p x .radius₁ = 0 → fderiv ℝ (fun w => p w .radius₁) x ≠ 0
  second : ∀ x ∈ S, p x .radius₂ = 0 → fderiv ℝ (fun w => p w .radius₂) x ≠ 0
  ratio : ∀ x ∈ S, Factors.split (p x) = 0 → fderiv ℝ (fun w => Factors.split (p w)) x ≠ 0

structure Crossings (S : Set (Point ι)) (p : Point ι → Point Output) : Prop
    extends Transverse S p where
  r : BothSides S (fun x => p x .radius₁) (fun x => p x .ordinate₁)
  q : BothSides S (fun x => p x .radius₂) (fun x => p x .ordinate₂)
  split : BothSides S (fun x => Factors.split (p x)) (fun x => p x .radius₁ * p x .radius₂)

abbrev First (S : Set (Point ι)) (p : Point ι → Point Output) :=
  Pairing S (fun x => p x .radius₁) (fun x => p x .ordinate₁)
abbrev Second (S : Set (Point ι)) (p : Point ι → Point Output) :=
  Pairing S (fun x => p x .radius₂) (fun x => p x .ordinate₂)
abbrev Ratio (S : Set (Point ι)) (p : Point ι → Point Output) :=
  Pairing S (fun x => Factors.split (p x)) (fun x => p x .radius₁*p x .radius₂)

namespace Crossings
variable (h : Crossings S p)
include h

theorem component (i : Output) (x) (hx : x ∈ S) : ContDiffAt ℝ 1 (fun w => p w i) x :=
  contDiffAt_pi.mp (h.smooth x hx) i

theorem pairs : (∃ a c g, First S p a c g) ∧ (∃ a c g, Second S p a c g) ∧
    ∃ a c g, Ratio S p a c g := by
  have hs (x) (hx : x ∈ S) : ContDiffAt ℝ 1 (fun w => Factors.split (p w)) x := by
    have h₁ := h.component .radius₁ x hx
    have h₂ := h.component .radius₂ x hx
    have h₃ := h.component .ordinate₁ x hx
    have h₄ := h.component .ordinate₂ x hx
    unfold Factors.split splitLeft
    fun_prop
  exact ⟨pairing h.opened (h.component _) (h.component _) h.first
    (fun x hx hz => (first_cut (h.curves x hx) hz).1) h.r,
    pairing h.opened (h.component _) (h.component _) h.second
    (fun x hx hz => (second_cut (h.curves x hx) hz).1) h.q,
    pairing h.opened hs (fun x hx =>
      (h.component .radius₁ x hx).mul (h.component .radius₂ x hx)) h.ratio
      (fun x hx hz => (split_cut (h.curves x hx) (h.disjoint x hx) hz).2.2.1) h.split⟩

end Crossings
end Stability.Period.Routing
