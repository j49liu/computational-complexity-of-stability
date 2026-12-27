import Stability.Section05.PeriodLocal

/-! # The real period operations and inspection formula

The same affine coordinates work for the dilation, both independent
translations and inspection. The last statement quantifies over
all finite piecewise C² connectors in the negative chart. -/
noncomputable section
namespace Stability.Period.Pull
open Filter Topology Param Branch

theorem Param.Connector.paths {L : List (Param ℝ)} {x y : Node} (h : Connector L x y) :
    ∀ p ∈ L, p.path := by
  induction h with
  | one hp => simpa using hp.path
  | cons hp _ _ ih => simpa using And.intro hp.path ih

/-- Given a reading at the end of a connector, transport backwards
and decode. The computed pair is unique for that connector. -/
theorem recover (a : Actions) {L : List (Param ℝ)} {x y : Node} (h : Connector L x y)
    (z : ℝ × ℝ) :
    ∃! w : ℝ × ℝ, travel L (a.code w.1 w.2) z := by
  obtain ⟨U,_,hu⟩ := period_flat h.paths
  have he (w : ℝ × ℝ) : travel L (a.code w.1 w.2) z ↔ w = a.decode (U.undo z) := by
    rw [hu _ (.refl L)]
    constructor
    · intro hh
      rw [hh,U.left,a.decode_code]
    intro hh
    rw [hh,a.code_decode,U.right]
  exact ⟨_,(he _).mpr rfl,fun w hw => (he w).mp hw⟩

/-- Lemma 5.2, with the loops given in the chart of the two algebraic
curves and transport defined by the affine differential equations.
The transfer laws hold on every real input and persist under the
fixed-endpoint deformations of Lemma 5.1. -/
theorem periods {x y : ℝ} (hx : Small 1 x) (hy : Small 4 y) :
    ∃ (a : Actions) (γ : Loop → Param ℝ),
      (∀ i, (γ i).Based x y) ∧
      (∀ L : List Loop, ∀ K, Deform (L.map γ) K →
        ∀ u v, travel K u v ↔ v = a.run L u) ∧
      (∀ l r v, travel [γ .base] (a.code l r) v ↔
        v = a.code (rho*l) (rho⁻¹*r)) ∧
      (∀ l r (left pos : Bool) v,
        travel ((Actions.unitWord left pos).map γ) (a.code l r) v ↔
          v = a.code (l + if left then (if pos then 1 else -1) else 0)
                     (r + if left then 0 else (if pos then 1 else -1))) ∧
      a.kappa ≠ 0 ∧
      ∀ᶠ q in 𝓝 (ref x y), q.1 = 0 →
        (∃ L, Connector L (ref x y) q) ∧
        ∀ L, Connector L (ref x y) q → ∀ z : ℝ × ℝ,
          (∃! w : ℝ × ℝ, travel L (a.code w.1 w.2) z) ∧
          ∀ l r, travel L (a.code l r) z → z.2 = a.kappa * q.2.1^(1/4:ℝ) * (r-l) := by
  obtain ⟨s⟩ := System.exists_system hx hy
  refine ⟨s.actions,s.paths,s.based,fun L _ h => s.deformed L h,
    s.dilation,s.translation,s.actions.kappa_neg.ne,?_⟩
  filter_upwards [nearby hx hy] with q hq hu
  exact ⟨⟨_,hq hu⟩,fun _ hL z => ⟨recover _ hL z,
    fun l r => hL.inspection rfl hu rfl _ l r⟩⟩

end Stability.Period.Pull
