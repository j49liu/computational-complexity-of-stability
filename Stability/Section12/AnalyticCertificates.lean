import Stability.Section12.LocalCertificates
import Stability.AppendixC.SlitClassification

/-! A sound search for LAS certificates can miss a GAS field even
among inputs with a fixed common jet and a prescribed growth bound. -/
namespace Stability.Certificates
open Plane Pad Power Scalar Rates Rates.Separation
variable {n k : ℕ} {K : ℝ} {G : Space n → Space n}
  {p : ℕ → (Space n → Space n) → Prop}

/-- The predicate may depend on the program and need only be sound on
the promised family. The output witness is an entire field even if the
program under test supplies only local Taylor data. -/
theorem analytic_no_separator (h : Slit.Family K k G)
    (hp : ∃ f : ℕ → ℕ, Primrec f ∧ ∀ i F, Accepts i F → p (f i) F)
    {Q : ℕ → Prop} (hq : SigmaTwo Q)
    (hs : ∀ i F, p i F → Slit.Common K k G F → Q i → ODE.LAS F) :
    ∃ i j F, p i F ∧ Accepts j F ∧ Slit.Common K k G F ∧ ODE.GAS F ∧ ¬ Q i := by
  obtain ⟨g,hg,he⟩ := h
  obtain ⟨t,ht,ht'⟩ := hp
  obtain ⟨f,hf,ha⟩ := downward
  obtain ⟨u,hu,hr⟩ := Index.infinite_complete.2 _ Index.total_complete.1
  by_contra! hall
  apply Index.total_not_sigma
  refine sigmaTwo_comp hq (ht.to_comp.comp (hg.to_comp.comp (hf.to_comp.comp hu))) (fun e => ?_)
  obtain ⟨F,hF,hi⟩ := he (f (u e))
  have hp := ht' _ _ hF
  exact ⟨fun h => hall _ _ _ hp hF hi.common (hi.gas.mpr ((ha _).1.mpr ((hr e).mp h))),
    fun h => (hr e).mpr ((ha _).2.mp (hi.las.mp (hs _ _ hp hi.common h)))⟩

def MissesGlobal (p : ℕ → (Space n → Space n) → Prop) (K : ℝ) (k : ℕ)
    (G : Space n → Space n) :=
  ∀ V : ℕ → ℕ → Prop, REPred (fun z : ℕ × ℕ => V z.1 z.2) →
    (∀ i F l, p i F → Slit.Common K k G F → V i l → ODE.LAS F) →
    ∃ i j F, p i F ∧ Accepts j F ∧ Slit.Common K k G F ∧ ODE.GAS F ∧ ∀ l, ¬ V i l

theorem analytic_search (h : Slit.Family K k G)
    (hp : ∃ f : ℕ → ℕ, Primrec f ∧ ∀ i F, Accepts i F → p (f i) F) :
    MissesGlobal p K k G := by
  intro V hv hs
  obtain ⟨i,j,F,hi,hj,hc,hg,hn⟩ := analytic_no_separator h hp
    (re_sigmaTwo (Index.project_enumerable (P := V) hv))
    (fun i F hi hc ⟨l,hl⟩ => hs i F l hi hc hl)
  exact ⟨i,j,F,hi,hj,hc,hg,not_exists.mp hn⟩

theorem analytic_misses_global (hk : 1 < K) (k d : ℕ) (hd : 5 ≤ d) :
    ∃ G : Space (d-2) → Space (d-2),
      MissesGlobal StrictTaylor.Entire K k G ∧ MissesGlobal StrictTaylor.Accepts K k G := by
  obtain ⟨G,h⟩ := Slit.reduction hk k (d-2) (by omega)
  refine ⟨G,analytic_search h (StrictTaylor.from_entire _),analytic_search h ?_⟩
  obtain ⟨f,hf,ht⟩ := LocalTaylor.of_entire (d-2)
  obtain ⟨g,hg,hg'⟩ := StrictTaylor.from_local (d-2)
  exact ⟨g ∘ f,hg.comp hf,fun _ _ ha => hg' _ _ (ht _ _ ha)⟩

end Stability.Certificates
