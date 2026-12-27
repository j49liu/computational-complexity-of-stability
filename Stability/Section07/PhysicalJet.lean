import Stability.Section07.ParityDegree
import Stability.Section07.ColumnIdentity
import Stability.Section03.LSFlat

/-! The spare even radial factor imposes all the prescribed zero
derivatives without changing the angular chart. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric
open Finset

variable {l J : ℕ}

namespace Columns

variable (C : Columns l J)

open scoped ContDiff

theorem at_zero (p k : ℕ) (γ : ℚ) (i : Option (Fin 4)) (a : ℝ) :
    C.field p k γ i a 0 = 0 := by
  rw [C.field_eq,radius_zero,zero_pow (by unfold exponent; omega : exponent l p ≠ 0),zero_smul]

theorem jet (p k : ℕ) {γ : ℚ} (hγ : 0 < (γ:ℝ)) {a : ℕ → QCode} {w : Fin 4}
    (hJ : 0 < J) (hk : 4*J < k) (hn : C.Leading a w) (i : Option (Fin 4))
    (hi : i = none ∨ i = some w) (e : ℕ) :
    Gaussian.ZeroJet p (C.field p k γ i (val (a e))) := by
  obtain ⟨L,hL,_⟩ := C.exact_table 0 k hγ hJ hk hn i hi
  have hg : ContDiff ℝ ∞ (C.field 0 k γ i (val (a e))) := by
    rw [← hL,← Template.evaluate]
    exact Gaussian.smooth_list _
  have hs : ContDiff ℝ ∞ (fun x : E => radius x^2) := by
    simp only [radius_sq,coord]
    fun_prop
  rw [show C.field p k γ i (val (a e)) =
      (fun x => (radius x^2)^p • C.field 0 k γ i (val (a e)) x) from
    funext (C.field_factor _ _ _ _ _)]
  exact Pulses.Word.Common.vanishing_power hs hg (by simp [radius_zero])
    (C.at_zero _ _ _ _ _) p

end Columns
end Stability.Radial.Lift
