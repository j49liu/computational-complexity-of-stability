import Stability.Section08.HighLS
import Stability.Section08.LossLS

/-! # A sufficient pair of polynomial lists for degrees three and four

The extra condition on the positive instances is an integral bound
for a nonnegative quartic. On the negative instances only instability
of the cubic is required. No such pair is assumed in HighLS. -/
noncomputable section
namespace Stability.Uniform.Balance
open Plane Pad Power
variable {n d i k : ℕ}

def Source (n : ℕ) :=
  ∃ i k : ℕ → ℕ, Primrec i ∧ Primrec k ∧ ∀ e,
    Valid n 3 (i e) (k e) ∧
    (Index.FiniteSection e → Controlled (Poly.field n (i e)) (loss n (k e))) ∧
    (ODE.LS (Poly.field n (i e)) → Index.FiniteSection e)

theorem Source.both (h : Source n) : EncodesFinite n 3 ∧ EncodesFinite (n+1) 4 := by
  obtain ⟨i,k,hi,hk,h⟩ := h
  obtain ⟨g,hg,hr⟩ := reduction n (by decide : 0 < 3)
  refine ⟨⟨i,hi,fun e => ?_⟩,fun e => g (i e) (k e),hg.comp hi hk,fun e => ?_⟩
  · obtain ⟨hv,hp,hu⟩ := h e
    exact ⟨hv.1,hv.2.1,hu,fun hp' => (hp hp').ls (Poly.name _ _).locallyLipschitz⟩
  obtain ⟨hv,hp,hu⟩ := h e
  obtain ⟨ha,hb,hc⟩ := hr _ _ hv
  exact ⟨ha,hb,hc.trans ⟨fun h' => hu (h'.ls (Poly.name _ _).locallyLipschitz),hp⟩⟩

end Stability.Uniform.Balance
