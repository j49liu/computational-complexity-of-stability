import Stability.Section03.LSCompactDamping
import Stability.Section03.LSFlatCoded
import Stability.Section03.LSRealized
import Stability.Section01.Local
import Stability.Section07.Forward

/-! # Theorem 3.1

The exponents and the arithmetic predicate are chosen before the degree.
The prescribed jet affects the mask. Padding is applied after verifying
both boundedness regimes and the equivalence with row finiteness.
-/

noncomputable section
namespace Stability.Pulses.Word.Coded
open Plane Pad Power Filter Topology Real Set Stability.Pulses.Lie Coordinate Rows

variable {m D J d : ℕ} {P : MvPolynomial (Vars m) ℤ} {a : Rows.Axis m → ℕ}
    (A : Coded P a D J d)

theorem all_bounds (e : ℕ) :
    ∃ L, BoundedData (A.flow e) X (fun u => (Z u)⁻¹) L (test P a D e) := by
  obtain ⟨w,H,N,h⟩ := A.implements
  refine ⟨N+4,continuous_X,X_le,A.bound e,?_,A.turns e,A.compact_damping (h _)⟩
  intro u hu t _ _
  have hz : Z u = 0 := le_antisymm (inv_nonpos.mp hu) (Z_nonneg _)
  exact A.fixed (Or.inl hz) t

theorem forward_images (e : ℕ) : Gaussian.BoundedImages (Poly.field 2 (A.code e)) := by
  obtain ⟨L,hL⟩ := A.all_bounds e
  obtain ⟨hs,h⟩ := bounded_images (A.realizes e) hL
  exact (PowerPadding.orbit_bound_iff _).mp ⟨fun x => ⟨_,hs x⟩,h⟩

end Stability.Pulses.Word.Coded

namespace Stability
open Plane Pad Power Scalar Rates Pulses.Word PowerPadding

theorem four_local (k : ℕ) :
    ∃ d₀, ∀ d ≥ d₀, ∃ g : ℕ → ℕ, Computable g ∧ ∀ e,
      LocalInput 2 d k (g e) ∧ (ODE.LS (Poly.field 2 (g e)) ↔ FiniteRows e) := by
  obtain ⟨m,P,a,D,J,_,_,h⟩ := Rows.signs
  obtain ⟨d₀,h₀⟩ := flat_coded_arcs P a D J k
  refine ⟨d₀,fun d hd => ?_⟩
  obtain ⟨A,hA⟩ := h₀ d hd
  refine ⟨A.code,A.effective.to_comp,fun e =>
    ⟨⟨A.degree e,hA e,A.forward_images e⟩,?_⟩⟩
  exact ((A.physical_returns e).estimates (h e).1 (h e).2).ls_iff (A.realizes e)

/-- Theorem 3.1, including all the promises and the nonpolynomial
globally Lipschitz variant in Corollary 11.1. -/
theorem lyapunov_stability (k : ℕ) :
    ∃ d₀, ∀ n, LocalConsequences (n+2) d₀ k :=
  local_from_four four_local k

end Stability
