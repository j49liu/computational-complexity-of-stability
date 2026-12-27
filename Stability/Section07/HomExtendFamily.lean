import Stability.Section07.HomExtend
import Stability.Section08.HomogeneousAttraction
import Stability.Section04.AttractionConstruction

/-! # Lifting the odd-degree attraction reduction

One partial program waits for the given computation on input zero,
independently of its own input. Its domain is either all of ℕ or empty.
The same output code tests local and global attraction. -/
namespace Stability.Homogeneous
open Plane Pad Power Rates Rates.Universal

def HaltsZero (e : ℕ) := U e 0

private theorem reindex {α β : Type} [Primcodable α] [Primcodable β]
    (p : β → Prop) (f : α → β) (hp : REPred p) (hf : Computable f) :
    REPred (fun x => p (f x)) := Partrec.comp hp hf

private theorem repeat_pred {P : ℕ → Prop} (hp : REPred P) :
    Scalar.Enumerable (fun e _ => P e) :=
  reindex P (Prod.fst : ℕ × ℕ → ℕ) hp .fst

theorem haltsZero_complete : Index.Complete REPred HaltsZero := by
  have hu : REPred (fun p : ℕ × ℕ => U p.1 p.2) := enumerable
  have hr := reindex (fun p : ℕ × ℕ => U p.1 p.2) (fun n => (n,0)) hu
    (Computable.id.pair (.const 0))
  refine ⟨hr,fun P hP => ?_⟩
  obtain ⟨g,hg,h⟩ := universal (repeat_pred hP)
  exact ⟨g,hg.to_comp,fun e => h e 0⟩

def EscapeReduction (n d : ℕ) (P : ℕ → Prop) :=
  ∃ g : ℕ → ℕ, Computable g ∧ ∀ e, Poly.Domain n d (g e) ∧
    Homogeneous d (Poly.field n (g e)) ∧
    (∀ x, Poly.field n (g e) x = 0 ↔ x = 0) ∧
    (P e → ODE.GAS (Poly.field n (g e))) ∧
    (¬P e → ¬ODE.LS (Poly.field n (g e)) ∧ ∃ x, Escapes (Poly.field n (g e)) x)

variable {n m d : ℕ} {P : ℕ → Prop}

theorem EscapeReduction.of_sections {g : ℕ → ℕ} (hg : Computable g)
    (h : ∀ e, Poly.Domain n d (g e) ∧ Homogeneous d (Poly.field n (g e)) ∧
      (∀ x, Poly.field n (g e) x = 0 ↔ x = 0) ∧
      (Index.Total e → ODE.GAS (Poly.field n (g e))) ∧
      (¬ U e 0 → ∃ x, Escapes (Poly.field n (g e)) x)) :
    EscapeReduction n d HaltsZero := by
  obtain ⟨f,hf,he⟩ := universal (repeat_pred haltsZero_complete.1)
  refine ⟨g ∘ f,hg.comp hf.to_comp,fun e => ?_⟩
  obtain ⟨hv,hh,hz,hy,hn⟩ := h (f e)
  refine ⟨hv,hh,hz,fun ha => hy (fun j => (he e j).mp ha),fun ha => ?_⟩
  obtain ⟨x,hx⟩ := hn (mt (he e 0).mpr ha)
  exact ⟨(hx.unstable (Poly.name n _).locallyLipschitz hh).1,x,hx⟩

theorem EscapeReduction.succ (h : EscapeReduction n d P) (hd : Odd d) :
    EscapeReduction (n+1) d P := by
  obtain ⟨g,hg,h⟩ := h
  refine ⟨PowerPadding.index n d ∘ g,(PowerPadding.index_pr n d).to_comp.comp hg,fun e => ?_⟩
  obtain ⟨hv,hh,hz,hy,hn⟩ := h e
  obtain ⟨hls,_,hgas⟩ := PowerPadding.tests hd n (g e)
  refine ⟨extension_domain hd.pos hv hh,homogeneous_lift hh,?_,fun he => hgas.mpr (hy he),?_⟩
  · simp only [Function.comp_apply,PowerPadding.realizes]
    exact PowerPadding.equilibrium hd.pos hz
  intro he
  obtain ⟨hs,x,hx⟩ := hn he
  exact ⟨mt hls.mp hs,_,extension_escape hx hd.pos⟩

theorem EscapeReduction.extend (h : EscapeReduction n d P) (hle : n ≤ m) (hd : Odd d) :
    EscapeReduction m d P := by
  induction m, hle using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih.succ hd

/-- On the output family, one computable map reduces the same
predicate to both attraction problems. -/
theorem EscapeReduction.tests (h : EscapeReduction n d P) :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ e, Poly.Domain n d (g e) ∧
      Homogeneous d (Poly.field n (g e)) ∧ (∀ x, Poly.field n (g e) x = 0 ↔ x = 0) ∧
      (ODE.LAS (Poly.field n (g e)) ↔ P e) ∧ (ODE.GAS (Poly.field n (g e)) ↔ P e) ∧
      (¬ P e → ¬ODE.LS (Poly.field n (g e)) ∧ ∃ x, Escapes (Poly.field n (g e)) x) := by
  obtain ⟨g,hg,h⟩ := h
  refine ⟨g,hg,fun e => ?_⟩
  obtain ⟨hv,hh,hz,hy,hn⟩ := h e
  have he : ODE.GAS (Poly.field n (g e)) ↔ P e :=
    ⟨fun hgas => by_contra fun he => (hn he).1 hgas.1,hy⟩
  exact ⟨hv,hh,hz,hh.las_iff_gas.trans he,he,hn⟩

theorem EscapeReduction.complete (h : EscapeReduction n d P) (hp : Index.Complete REPred P) :
    CompleteOn REPred (fun i => Poly.Domain n d i ∧ Homogeneous d (Poly.field n i))
      (fun i => ODE.LAS (Poly.field n i)) ∧
    CompleteOn REPred (fun i => Poly.Domain n d i ∧ Homogeneous d (Poly.field n i))
      (fun i => ODE.GAS (Poly.field n i)) := by
  obtain ⟨g,hg,he⟩ := h.tests
  obtain ⟨S,hS,hs⟩ := Poly.homogeneous_attraction_upper n d
  refine ⟨⟨⟨S,hS,fun i hi => (hs i hi.1 hi.2).1⟩,hard_of_complete_index hp hg ?_⟩,
    ⟨⟨S,hS,fun i hi => (hs i hi.1 hi.2).2⟩,hard_of_complete_index hp hg ?_⟩⟩
  · intro e
    obtain ⟨hv,hh,_,ha,_⟩ := he e
    exact ⟨⟨hv,hh⟩,ha⟩
  intro e
  obtain ⟨hv,hh,_,_,ha,_⟩ := he e
  exact ⟨⟨hv,hh⟩,ha⟩

theorem EscapeReduction.above_four {d₀ : ℕ}
    (h : ∀ d ≥ d₀, Odd d → EscapeReduction 2 d HaltsZero) :
    ∀ n ≥ 2, ∀ d ≥ d₀, Odd d → EscapeReduction n d HaltsZero ∧
      CompleteOn REPred (fun i => Poly.Domain n d i ∧ Homogeneous d (Poly.field n i))
        (fun i => ODE.LAS (Poly.field n i)) ∧
      CompleteOn REPred (fun i => Poly.Domain n d i ∧ Homogeneous d (Poly.field n i))
        (fun i => ODE.GAS (Poly.field n i)) := by
  intro n hn d hd ho
  have he := (h d hd ho).extend hn ho
  exact ⟨he,he.complete haltsZero_complete⟩

end Stability.Homogeneous
