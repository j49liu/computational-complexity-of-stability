import Stability.AppendixB.FiveFlowCriterion

/-!
# Common jets and failure of local attraction in Appendix B

The same forward complete family witnesses LS hardness on both answers
even when no instance is locally attractive. The added coordinates do not
change either test.
-/

noncomputable section
namespace Stability.Five
open Plane Pad Power Euler Scalar Rates
open Stability.Five.Program

theorem effective_family (k n : ℕ) (hn : 3 ≤ n) :
    ∃ G : Space n → Space n, ∃ g : ℕ → ℕ, Primrec g ∧ ∀ e,
      FixedJet k G (g e) ∧ (Taylor.Holds (n := n) ODE.LS (g e) ↔ FiniteRows e) :=
  Program.reduction k n hn (forward_complete k) (stability_iff k)

theorem nonattractive_family (k n : ℕ) (hn : 3 ≤ n) :
    ∃ f : Family k n, ∀ e, Forward (f.F e) ∧ ¬ ODE.LAS (f.F e) ∧
      (ODE.LS (f.F e) ↔ FiniteRows e) := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨five k,fun e => ⟨?_,?_,(Cube.conjugate_ls (conjugate k e)).symm.trans
      (stability_iff k e)⟩⟩
    · intro x
      obtain ⟨γ,hγ⟩ := forward_complete k e (chart.symm x)
      exact ⟨_,by simpa only [chart.apply_symm_apply] using!
        PowerPadding.change_coordinates (conjugate k e) hγ⟩
    · exact fun h => not_locally_attractive k e ((Cube.conjugate_las (conjugate k e)).mpr h)
  | succ n _ ih =>
    obtain ⟨f,hf⟩ := ih
    refine ⟨f.pad,fun e => ⟨f.forward e (hf e).1,?_,(f.ls e).trans (hf e).2.2⟩⟩
    intro ha
    exact (hf e).2.1 ((Pad.las 1 _).mp
      ((Cube.conjugate_las (FivePad.conjugate (f.F e))).mp ha))

theorem without_attraction (k n : ℕ) (hn : 3 ≤ n) :
    ∃ G : Space n → Space n,
      CompleteOn PiThree (fun i => FixedJet k G i ∧ ¬Taylor.Holds (n := n) ODE.LAS i)
        (Taylor.Holds (n := n) ODE.LS) := by
  obtain ⟨f,hf⟩ := nonattractive_family k n hn
  obtain ⟨g,hg,ha⟩ := f.compile
  obtain ⟨U,hU,hu⟩ := (Taylor.upper n).1
  refine ⟨f.F 0,⟨U,hU,?_⟩,?_⟩
  · rintro i ⟨⟨F,hF,_⟩,_⟩
    exact hu i ⟨F,hF⟩
  intro Q hQ
  obtain ⟨v,hv,h⟩ := finiteRows_complete.2 Q hQ
  refine ⟨g ∘ v,hg.to_comp.comp hv,fun e => ?_⟩
  obtain ⟨hsol,hnlas,hls⟩ := hf (v e)
  exact ⟨⟨⟨_,ha _,hsol,f.common _ 0⟩,mt (Taylor.holds_iff (ha _) ODE.LAS).mp hnlas⟩,
    (h e).trans (hls.symm.trans (Taylor.holds_iff (ha _) ODE.LS).symm)⟩

end Stability.Five
