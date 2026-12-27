import Stability.Section07.Epoch
import Stability.AppendixA.FiniteBounds

/-!
# Using the finite stack reduction in the radial construction

The input consists of a concrete finite table and the two distinct
finite-run bounds needed in Appendix A. The compact machine and the
three-cell reversible walk are those of the compiled binary tape.
-/

noncomputable section
namespace Stability.Radial

open Rates.Universal Exchange

def ofExchange {e n : ℕ} {J Q : Type} [Fintype J] [Fintype Q] [DecidableEq Q]
    (M : Table J Q) {js : List J} (all : ∀ j, j ∈ js)
    (len : ∀ j, Balanced (M j)) (det : Deterministic (FinStep M))
    (hu : U e n → Uniform (FinStep M)) (hb : Bounded (FinStep M) → U e n) :
    Machine e n := by
  let _ : Fintype (Binary.State (Exchange.program M js)) := (Binary.finite _).fintype
  exact ofTape _ (reduction M all len det hu hb)

end Stability.Radial
