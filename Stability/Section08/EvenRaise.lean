import Stability.Section08.Flip
import Stability.Section08.FlipPrint

/-! # Raising the degree by an even integer

On a constant slice the speed is either positive or zero. A positive
slice recovers the original stability condition. The argument includes
exponent zero, which simply appends an independent frozen variable. -/
noncomputable section
namespace Stability.Uniform
open Plane

namespace Flip
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem frozen_even (f : E → E) (a : ℕ) : ODE.LS (frozen (2*a) f) ↔ ODE.LS f := by
  refine ⟨of_frozen, ?_⟩
  intro h ε hε
  obtain ⟨δ, hδ, hu⟩ := h ε hε
  refine ⟨min ε δ, lt_min hε hδ, ?_⟩
  rintro ⟨x,c⟩ hx
  rw [Prod.norm_def, max_lt_iff, lt_min_iff, lt_min_iff] at hx
  refine slice_frozen.mpr ⟨?_, hx.2.1⟩
  have hnn : 0 ≤ c ^ (2*a) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg c) a
  rcases hnn.eq_or_lt with hzero | hpos
  · rw [← hzero]
    simpa only [zero_smul] using zero_safe hx.1.1
  · exact (scale_iff hpos).mpr (hu _ hx.1.2)

end Flip

theorem raise_even {n d : ℕ} (hd : 0 < d) (a : ℕ) :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ i, Poly.Domain n d i → Homogeneous d (Poly.field n i) →
      Poly.Domain (n+1) (d+2*a) (g i) ∧ Homogeneous (d+2*a) (Poly.field (n+1) (g i)) ∧
      (ODE.LS (Poly.field (n+1) (g i)) ↔ ODE.LS (Poly.field n i)) := by
  obtain ⟨g, hg, h⟩ := frozen_print (n := n) hd (2*a)
  refine ⟨g, hg, fun i hi hh => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := h i hi hh
  exact ⟨h₁, h₂, h₃.trans (Flip.frozen_even _ a)⟩

end Stability.Uniform
