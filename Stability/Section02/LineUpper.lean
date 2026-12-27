import Stability.Section02.LineProgram

/-! # Theorem 2.1 for scalar local and entire Taylor programs -/
noncomputable section
namespace Stability.Line
open Plane Pad Power Scalar Rates IndexTest

theorem to_local : ∃ f : ℕ → ℕ, Primrec f ∧ ∀ e F,
    Local e F → LocalTaylor.Accepts (f e) (field F) := by
  obtain ⟨f,hf,hi⟩ := LocalTaylor.graph_index program
  obtain ⟨g,hg,hg'⟩ := StrictTaylor.to_local 0
  refine ⟨g ∘ f,hg.comp hf,fun e F h => hg' _ _ ?_⟩
  obtain ⟨A,hA⟩ := h.2
  obtain ⟨hr,hc,ht⟩ := hi e
  have hx := hA.expand
  exact ⟨zero h.1,coeff A,by simpa only [hr] using hx.represents,
    by simpa only [hc] using hx.get,by simpa only [hc] using hx.exactCoeff,
    by simpa only [hr,ht] using hx.stop,by simpa only [hr,ht] using hx.tail⟩

theorem to_entire : ∃ f : ℕ → ℕ, Primrec f ∧ ∀ e F,
    Entire e F → Power.Accepts (f e) (field F) := by
  obtain ⟨f,hf,hi⟩ := LocalTaylor.graph_index program
  obtain ⟨g,hg,hg'⟩ := StrictTaylor.to_entire 0
  let a (e : ℕ) := (f (Nat.pair 0 e)).unpair.2
  have ha : Primrec a := Primrec.snd.comp (Primrec.unpair.comp
    (hf.comp (Primrec₂.natPair.comp (.const 0) .id)))
  refine ⟨g ∘ a,hg.comp ha,fun e F h => hg' _ _ ?_⟩
  obtain ⟨A,hA⟩ := h.2
  obtain ⟨_,hc,ht⟩ := hi (Nat.pair 0 e)
  simp only [Nat.unpair_pair] at hc ht
  have hx := hA.expand
  exact ⟨zero h.1,coeff A,hx.represents,by simpa only [a,hc] using hx.get,
    by simpa only [a,hc] using hx.exactCoeff,by simpa only [a,ht] using hx.stop,
    by simpa only [a,ht] using hx.tail⟩

theorem local_upper :
    Upper PiThree (Domain Local) (Holds Local ODE.LS) ∧
    Upper SigmaThree (Domain Local) (Holds Local ODE.LAS) := by
  obtain ⟨hl,ha⟩ := LocalTaylor.upper 0
  exact ⟨pullback piThree to_local ls LocalTaylor.Accepts.ls hl,
    pullback sigmaThree to_local las LocalTaylor.Accepts.las ha⟩

theorem entire_upper :
    Upper PiThree (Domain Entire) (Holds Entire ODE.LS) ∧
    Upper SigmaThree (Domain Entire) (Holds Entire ODE.LAS) ∧
    Upper PiTwo (Domain Entire) (Holds Entire ODE.GAS) := by
  obtain ⟨hl,ha,hg⟩ := Taylor.upper 0
  exact ⟨pullback piThree to_entire ls (fun h => Taylor.holds_iff h ODE.LS) hl,
    pullback sigmaThree to_entire las (fun h => Taylor.holds_iff h ODE.LAS) ha,
    pullback piTwo to_entire gas (fun h => Taylor.holds_iff h ODE.GAS) hg⟩

/-- Even if two realizations differ arbitrarily outside the supplied
interval, both local answers agree with the answer on either one. -/
theorem Local.holds {e : ℕ} {F : ℝ → ℝ} (h : Local e F) :
    (Holds Local ODE.LS e ↔ ODE.LS F) ∧ (Holds Local ODE.LAS e ↔ ODE.LAS F) := by
  obtain ⟨_,_,hi⟩ := to_local
  have hv := hi _ _ h
  constructor
  · exact ⟨fun ⟨G,hG,hp⟩ => (ls _).mp (hv.ls.mp ⟨_,hi _ _ hG,(ls _).mpr hp⟩),
      fun hp => ⟨_,h,hp⟩⟩
  exact ⟨fun ⟨G,hG,hp⟩ => (las _).mp (hv.las.mp ⟨_,hi _ _ hG,(las _).mpr hp⟩),
    fun hp => ⟨_,h,hp⟩⟩

theorem Entire.unique {e : ℕ} {F G : ℝ → ℝ} (h : Entire e F) (h' : Entire e G) : F = G := by
  obtain ⟨_,_,hi⟩ := to_entire
  have he := (hi _ _ h).unique (hi _ _ h')
  funext x
  exact congrArg (fun y : Space 0 => y.1 0) (congrFun he (pair (fun _ => x)))

end Stability.Line
