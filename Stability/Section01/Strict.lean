import Stability.Section01.FromGraph
import Stability.Section11.LocalStrict

/-! Joint transfer to the strict coordinate-tail convention, with
the local and global representation promises stated separately. -/
noncomputable section
namespace Stability.StrictTaylor
open Plane Pad Power Scalar Rates PowerPadding Gaussian

def Conclusions (n k : ℕ) (K : ℝ) :=
  Both Entire PiThree (ODE.LS (E := Space n)) (EntirePromise k BoundedImages) ∧
  Both Accepts PiThree (ODE.LS (E := Space n)) (LocalPromise k) ∧
  Both Entire SigmaThree (ODE.LAS (E := Space n)) (EntirePromise k (Restricted K)) ∧
  Both Accepts SigmaThree (ODE.LAS (E := Space n)) (LocalPromise k) ∧
  Both Entire PiTwo (ODE.GAS (E := Space n)) (EntirePromise k (Restricted K))

theorem from_graph {K : ℝ} (R : Radial.Lift.Probe.Realization K) (hK : 1 < K) (k : ℕ) :
    ∃ d₀, ∀ n, Conclusions (n+2) k K ∧ ∀ d ≥ d₀, StrongPolynomial (n+2) d k K := by
  obtain ⟨d₀,hd⟩ := promises_from_graph R hK k
  refine ⟨d₀,fun n => ⟨?_,(hd n).2⟩⟩
  obtain ⟨hl,hg⟩ := ((hd n).2 d₀ le_rfl).2
  obtain ⟨ls,ls'⟩ := ls_complete n k
  obtain ⟨las,las'⟩ := las_with_jet hl.2
  exact ⟨ls,ls',las,las',gas_with_jet hg.2⟩

end Stability.StrictTaylor
