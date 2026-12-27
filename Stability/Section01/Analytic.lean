import Stability.Section01.Four
import Stability.AppendixC.SlitClassification

/-! # Analytic classifications in physical dimensions at least five

These consequences of Theorem 3.1 and Appendix C do not use the chart
construction of Sections 4–7. The normalizations of the cutoff bound
are separated to keep the two notions of valid Taylor index explicit. -/
namespace Stability
open Plane Pad Power Scalar Rates

/-- The same family proves all three lower bounds on a fixed common jet. -/
theorem Slit.Family.strict {m k : ℕ} {K : ℝ} {G : Space m → Space m}
    (h : Slit.Family K k G) :
    StrictTaylor.Both StrictTaylor.Entire SigmaThree ODE.LAS (Slit.Common K k G) ∧
    StrictTaylor.Both StrictTaylor.Entire PiTwo ODE.GAS (Slit.Common K k G) ∧
    CompleteOn SigmaThree (IndexTest.Holds StrictTaylor.Entire (Slit.Common K k G))
      (IndexTest.Holds (StrictTaylor.Entire (n := m)) Period.Free) :=
  ⟨Slit.strict_entire (StrictTaylor.entire_upper m).2.1 h.las.2,
   Slit.strict_entire (StrictTaylor.entire_upper m).2.2 h.gas.2,
   Slit.strict_free (fun _ hp => hp.1.promised) h.free.2⟩

/-- Theorem 1.1 for unrestricted entire Taylor indices and the local
claims of Corollary 11.1 above dimension four. The variable n is the
physical dimension, with two coordinates grouped into the first pair. -/
theorem analytic_five (n : ℕ) (hn : 5 ≤ n) :
    TaylorResult (n-2) ∧
    CompleteOn PiThree (IndexTest.Domain (StrictTaylor.Entire (n := n-2)))
      (IndexTest.Holds (StrictTaylor.Entire (n := n-2)) ODE.LS) ∧
    CompleteOn SigmaThree (IndexTest.Domain (StrictTaylor.Entire (n := n-2)))
      (IndexTest.Holds (StrictTaylor.Entire (n := n-2)) ODE.LAS) ∧
    CompleteOn PiTwo (IndexTest.Domain (StrictTaylor.Entire (n := n-2)))
      (IndexTest.Holds (StrictTaylor.Entire (n := n-2)) ODE.GAS) ∧
    CompleteOn PiThree (IndexTest.Domain (StrictTaylor.Accepts (n := n-2)))
      (IndexTest.Holds (StrictTaylor.Accepts (n := n-2)) ODE.LS) ∧
    CompleteOn SigmaThree (IndexTest.Domain (StrictTaylor.Accepts (n := n-2)))
      (IndexTest.Holds (StrictTaylor.Accepts (n := n-2)) ODE.LAS) := by
  rw [show n-2 = (n-4)+2 by omega]
  obtain ⟨_,hls⟩ := lyapunov_stability 0
  obtain ⟨G,h⟩ := Slit.reduction (K := 2) (by norm_num) 0 ((n-4)+2) (by omega)
  have sub : ∀ i, Taylor.Holds (Slit.Common 2 0 G) i → Domain ((n-4)+2) i :=
    fun _ ⟨F,hF,_⟩ => ⟨F,hF⟩
  obtain ⟨he,hl⟩ := StrictTaylor.ls_complete (n-4) 0
  obtain ⟨ha,hg,_⟩ := h.strict
  exact ⟨⟨(hls (n-4)).entire,h.las.enlarge sub (Taylor.upper _).2.1,
    h.gas.enlarge sub (Taylor.upper _).2.2⟩,he.1,ha.1,hg.1,hl.1,(Slit.strict_las h.las.2).2⟩

end Stability
