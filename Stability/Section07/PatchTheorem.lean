import Stability.Section07.OrbitTests

/-! One chart suffices for every sufficiently high exact degree.
The exponent of the radial factor can be chosen after fixing the
chart and the budget. It prescribes a common jet at the origin. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric

open Filter Topology Set

namespace Patch
variable {J l : ℕ} (P : Patch J) {a : ℝ} {K : ℝ} {e : ℕ}
variable {B : Constants K} {b : Budget}

open Columns

set_option maxHeartbeats 900000 in
theorem all_degrees (hJ : 0 < J) (h : P.Fits l) (hv : P.Sound B.m)
    (route : P.Routing B l b) (p : ℕ) :
    ∃ d₀, ∀ d ≥ d₀, ∃ D : ChartFamily 2 d K, ∀ e, Gaussian.ZeroJet p (D.V e).field := by
  let C := P.lift h
  obtain ⟨γ,_,hd⟩ := C.damping
  let k₀ := b.threshold (Parameter.base ^ B.m) B.w (γ:ℝ) (exponent l p) J
    (by linarith [B.large]) B.turn hd.1
  refine ⟨order l p (max (4*J+1) k₀),fun d hd' => ?_⟩
  obtain ⟨k,hk,i,hi,hdeg⟩ := Columns.all_degrees _ _ _ w hd'
  obtain ⟨hk',hbudget⟩ := max_le_iff.mp hk
  have hs : 4*J < k := hk'
  obtain ⟨L,hL,hdegree⟩ := C.exact_table p k hd.1 hJ hs (P.leading h hv) i hi
  let V := P.sphere h hv hd p k hs.le i
  have he (e : ℕ) : Template.eval L (val (Parameter.code B.m e)) = (V e).field := by
    rw [hL]
    exact (P.physical _ _ _ _ _ _ _ _).symm
  have hf (e : ℕ) : LocallyLipschitz (V e).field := by
    rw [← he,← Template.program_field]
    exact (Poly.name _ _).locallyLipschitz
  refine ⟨⟨B,b,L,V,he,hdeg ▸ hdegree,fun _ => hbudget,
    fun e => P.readings route (hf e),fun e => P.selected route (hf e)⟩,fun e => ?_⟩
  change Gaussian.ZeroJet p (V e).field
  rw [← he,hL]
  exact C.jet _ _ hd.1 hJ hs (P.leading h hv) i hi e

end Patch
end Stability.Radial.Lift
