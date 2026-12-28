import Stability.AppendixD.Compiler.Realization
import Stability.AppendixD.GeneralTest
import Stability.AppendixD.HomogeneousTest
import Stability.Section07.IsolatedOdd

/-! # From physical passages to the two computable families

In each case a single cleared polynomial template is used at every
large degree. The exponent ℓ is chosen after the template, before the
input index. Each local estimate refers to a smooth physical field.
-/

namespace Stability.Isolation
open Plane LocalFlow Passage Stability.Isolation.Geometry Compiler

variable {B G : ℕ → ℝ → ℝ} {p : Cleared}

theorem general_from_arcs (t : Arithmetic.Tests B G) (v : p.Valid)
    (h : ∀ even ℓ e, let m := p.general even ℓ e
      ∀ hf : LocallyLipschitz m.field,
        let f := evolution_lip hf m.field_zero
        RadialData f (fun x => (s m.c x)⁻¹) (G e) ∧ Starts f (G e)) (k : ℕ) :
    ∃ d₀, ∀ d ≥ d₀, Family 2 d k := by
  obtain ⟨d₀,hd₀⟩ := v.general_degrees k
  refine ⟨d₀,fun d hd => ?_⟩
  obtain ⟨ℓ,even,rfl,g,hg,he⟩ := hd₀ d hd
  refine ⟨g,hg,fun e => ?_⟩
  obtain ⟨heq,hv,hj,hz⟩ := he e
  have hs : LocallyLipschitz (p.general even ℓ e).field := by
    rw [← heq]
    exact (Endpoint.Code.realization (Poly.decode _ _)).smooth.locallyLipschitz
  obtain ⟨ha,hb⟩ := h even ℓ e hs
  obtain ⟨hc,hl⟩ := Passage.general t e (realizes_lip hs (Model.field_zero _)) ha hb
  rw [← heq] at hc hl
  exact ⟨⟨⟨hv,hj,hc⟩,hz⟩,hl⟩

theorem homogeneous_from_arcs (t : Arithmetic.Tests B G) (v : p.Valid)
    (stop : ∀ e, ∃ θ, p.Stops e θ)
    (h : ∀ ℓ e, let m := p.homogeneous ℓ e
      LocallyLipschitz m.field → HomData m (B e)) :
    ∃ d₀, ∀ d ≥ d₀, Odd d → OddFamily 2 d := by
  obtain ⟨d₀,hd₀⟩ := v.hom_degrees
  refine ⟨d₀,fun d hd ho => ?_⟩
  obtain ⟨ℓ,rfl,g,hg,he⟩ := hd₀ d hd ho
  refine ⟨g,hg,fun e => ?_⟩
  obtain ⟨heq,hv,hh,hz⟩ := he e
  have hs : LocallyLipschitz (p.homogeneous ℓ e).field := by
    rw [← heq]
    exact (Endpoint.Code.realization (Poly.decode _ _)).smooth.locallyLipschitz
  obtain ⟨hb,ha,hl⟩ := Passage.homogeneous t e (v.homogeneous ℓ e) hs (h ℓ e hs)
  obtain ⟨θ,hθ⟩ := stop e
  refine ⟨⟨hv,hh,hz⟩,?_,?_⟩
  · rw [heq]
    exact ⟨hb,ha,Model.periodic_near (v.homogeneous ℓ e) (v.endpoint hθ)⟩
  rwa [heq]

end Stability.Isolation
