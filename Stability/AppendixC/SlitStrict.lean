import Stability.AppendixC.ReturnUpper
import Stability.Section11.LocalStrict

/-! # Strict componentwise Taylor names in Appendix C

The entire translation preserves all field promises, including forward
existence. Restriction to a local name preserves the LAS answer because
that answer depends only on the germ at zero. -/
namespace Stability.Slit
open Plane Pad Power Rates IndexTest

variable {n : ℕ} {R : (Space n → Space n) → Prop}

private theorem hard_entire {C : (ℕ → Prop) → Prop} {P : (Space n → Space n) → Prop}
    (hh : Hard C (Taylor.Holds R) (Taylor.Holds P)) :
    Hard C (Holds StrictTaylor.Entire R) (Holds StrictTaylor.Entire P) := by
  obtain ⟨f,hf,ht⟩ := StrictTaylor.from_entire n
  intro A hA
  obtain ⟨g,hg,hr⟩ := hh A hA
  refine ⟨f ∘ g,hf.to_comp.comp hg,fun e => ?_⟩
  obtain ⟨⟨F,hF,hR⟩,he⟩ := hr e
  have h := ht _ _ hF
  exact ⟨⟨F,h,hR⟩,he.trans ((Taylor.holds_iff hF P).trans (h.holds P).symm)⟩

theorem strict_entire {C : (ℕ → Prop) → Prop} {P : (Space n → Space n) → Prop}
    (hu : Upper C (IndexTest.Domain (StrictTaylor.Entire (n := n))) (Holds StrictTaylor.Entire P))
    (hh : Hard C (Taylor.Holds R) (Taylor.Holds P)) :
    StrictTaylor.Both StrictTaylor.Entire C P R := by
  have sub : ∀ e, Holds StrictTaylor.Entire R e →
      IndexTest.Domain (StrictTaylor.Entire (n := n)) e := fun _ ⟨F,hF,_⟩ => ⟨F,hF⟩
  have hs : CompleteOn C (Holds StrictTaylor.Entire R) (Holds StrictTaylor.Entire P) := by
    obtain ⟨Q,hQ,h⟩ := hu
    exact ⟨⟨Q,hQ,fun e he => h e (sub e he)⟩,hard_entire hh⟩
  exact ⟨hs.enlarge sub hu,hs⟩

theorem strict_las
    (hh : Hard SigmaThree (Taylor.Holds R) (Taylor.Holds (n := n) ODE.LAS)) :
    StrictTaylor.Both StrictTaylor.Entire SigmaThree ODE.LAS R ∧
    CompleteOn SigmaThree (IndexTest.Domain (StrictTaylor.Accepts (n := n)))
      (Holds (StrictTaylor.Accepts (n := n)) ODE.LAS) := by
  refine ⟨strict_entire (StrictTaylor.entire_upper n).2.1 hh,(StrictTaylor.local_upper n).2,?_⟩
  obtain ⟨f,hf,ht⟩ := LocalTaylor.of_entire n
  obtain ⟨g,hg,hg'⟩ := StrictTaylor.from_local n
  intro A hA
  obtain ⟨u,hu,hr⟩ := hh A hA
  refine ⟨g ∘ f ∘ u,hg.to_comp.comp (hf.to_comp.comp hu),fun e => ?_⟩
  obtain ⟨⟨F,hF,_⟩,he⟩ := hr e
  have hl := hg' _ _ (ht _ _ hF)
  exact ⟨⟨F,hl⟩,he.trans ((Taylor.holds_iff hF ODE.LAS).trans hl.las.symm)⟩

theorem strict_free (hR : ∀ F, R F → Period.Promised F)
    (hh : Hard SigmaThree (Taylor.Holds R) (Taylor.Holds (n := n) Period.Free)) :
    CompleteOn SigmaThree (Holds StrictTaylor.Entire R)
      (Holds (StrictTaylor.Entire (n := n)) Period.Free) := by
  refine ⟨?_,hard_entire hh⟩
  obtain ⟨f,hf,ht⟩ := StrictTaylor.to_entire n
  obtain ⟨Q,hQ,h⟩ := Period.upper n
  refine ⟨_,IndexTest.sigmaThree hQ hf,?_⟩
  rintro e ⟨F,hF,hp⟩
  have ha := ht _ _ hF
  exact (h _ ⟨F,ha,hR F hp⟩).trans
    ((Taylor.holds_iff ha Period.Free).trans (hF.holds Period.Free).symm)

end Stability.Slit
