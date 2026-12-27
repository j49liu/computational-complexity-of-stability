import Stability.AppendixC.ReturnSound
import Stability.AppendixC.ReturnFree
import Stability.AppendixC.ReturnComplete
import Stability.AppendixC.ReturnGrid
import Stability.AppendixC.ReturnRE
import Stability.Section02.Tests

/-! The upper bound in Corollary C.5. Only stability, forward existence
and uniqueness of the equilibrium are needed on the promised domain. -/
namespace Stability.Period
open Plane Euler Pad Power Scalar Rates

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def Promised (F : E → E) :=
  ODE.LS F ∧ (∀ x, ∃ γ, ODE.Solves F x γ) ∧ (∀ x, F x = 0 → x = 0)

theorem spec {F : E → E} {g : Grid E} {p : Routines} {e : ℕ}
    (hf : LocallyLipschitz F) (hz : F 0 = 0) (hv : Valid g p e F)
    (h : Promised F) : (∃ j, ∀ m, Check g p e j m) ↔ Free F := by
  obtain ⟨f,hr,he⟩ := model hf hz
  have hl (x t) (ht : 0 ≤ t) : f.live x t := by
    obtain ⟨γ,hγ⟩ := h.2.1 x
    exact (he.maximal _ _ hγ t ht).1
  rw [free_iff hr he hl h.1 h.2.2,near_iff hl]
  exact exists_congr fun _ => forall_congr' fun _ => ⟨sound hr hv,complete hr hv hl⟩

theorem upper (n : ℕ) :
    Upper SigmaThree (Taylor.Holds (n := n) Promised) (Taylor.Holds (n := n) Free) := by
  obtain ⟨p,hp⟩ := routines (decoder n)
  refine ⟨_,test_class (grid n) p (gap_grid n),?_⟩
  rintro e ⟨F,hF,h⟩
  obtain ⟨A,ha⟩ := hF.2
  exact (spec ha.locallyLipschitz hF.1 (hp _ _ _ ha) h).trans (Taylor.holds_iff hF _).symm

end Stability.Period
