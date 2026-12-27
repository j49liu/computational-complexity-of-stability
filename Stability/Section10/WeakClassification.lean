import Stability.Section10.FactorReduction
import Stability.Section10.ExactDegrees
import Stability.Section08.ExactLS

/-! # Corollary 10.3 and an unconditional consequence for LS

The obstruction is a promise on both answers. The simultaneous family
of Theorem 9.1 enters only the attraction result. -/
noncomputable section
namespace Stability.Factor
open Plane Pad Power Scalar Rates DegreePad
variable {n m d D : ℕ}

def Restricted (m d i : ℕ) :=
  Promise m d i ∧ ¬ Weak (Poly.field m i)

def Joint (m d : ℕ) :=
  ∃ g : ℕ → ℕ, Computable g ∧ ∀ e, Restricted m d (g e) ∧
    (ODE.LAS (Poly.field m (g e)) ↔ Index.Cofinite e) ∧
    (ODE.GAS (Poly.field m (g e)) ↔ Index.Total e)

theorem joint (h : Family n 2) (hm : n+11 ≤ m) (hd : 2 ≤ d) : Joint m d := by
  obtain ⟨f,hf,h⟩ := h
  obtain ⟨g,hg,hg'⟩ := reduction hm hd
  refine ⟨g ∘ f,hg.to_comp.comp hf,fun e => ?_⟩
  obtain ⟨⟨hv,hs,hb,_,hp⟩,ha,ht⟩ := h e
  obtain ⟨hz,t,hw⟩ := hg' _ hv
  exact ⟨⟨promise_of hz (t.ls.mpr hs) (t.bounded hb) (t.periodic hp),hw⟩,
    t.las.trans ha,t.gas.trans ht⟩

theorem Joint.classify (h : Joint m d) : Classification m (Restricted m d) := by
  obtain ⟨g,hg,h⟩ := h
  obtain ⟨_,⟨a,ha,ha'⟩,b,hb,hb'⟩ := Poly.upper m d
  exact ⟨⟨⟨a,ha,fun i hi => ha' i hi.1.1⟩,
    hard_of_complete_index Index.cofinite_complete hg (fun e => ⟨(h e).1,(h e).2.1⟩)⟩,
    ⟨⟨b,hb,fun i hi => hb' i hi.1.1⟩,
    hard_of_complete_index Index.total_complete hg (fun e => ⟨(h e).1,(h e).2.2⟩)⟩⟩

theorem no_weak_attraction (hd : 2 ≤ D) (h : Source n D) :
    ∀ m ≥ (n+2+D).choose D - 1 + 9, ∀ d ≥ 2,
      Joint m d ∧ Classification m (Restricted m d) := by
  obtain ⟨k,hk,hq⟩ := h.quadratic hd
  intro m hm d hd'
  have hj := joint hq (show k+11 ≤ m by omega) hd'
  exact ⟨hj,hj.classify⟩

theorem no_weak_ls :
    ∃ n₀, ∀ n ≥ n₀, ∀ d ≥ 2, CompleteOn PiThree
      (fun i => Poly.Domain n d i ∧ ¬ Weak (Poly.field n i))
      (fun i => ODE.LS (Poly.field n i)) := by
  obtain ⟨k,f,hf,h⟩ := quadratic_ls_family
  refine ⟨k+11,fun n hn d hd => ?_⟩
  obtain ⟨g,hg,hg'⟩ := reduction hn hd
  obtain ⟨U,hU,hu⟩ := (Poly.upper n d).1
  refine ⟨⟨U,hU,fun i hi => hu i hi.1⟩,hard_of_complete_index finiteRows_complete
    (hg.to_comp.comp hf) (fun e => ?_)⟩
  obtain ⟨hv,t,hw⟩ := hg' _ (h e).1
  exact ⟨⟨hv,hw⟩,t.ls.trans (h e).2⟩

end Stability.Factor
