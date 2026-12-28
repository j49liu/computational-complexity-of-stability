import Stability.Section01.IsolatedLocal
import Stability.Section08.ExactLS
import Stability.Section10.MomentTheorem

/-! # The general polynomial lift for Corollary 10.4

At a stationary point of the quadratic system, every moment equals
the corresponding monomial of the original coordinates. The two
extra coordinates used to prescribe the degree must also vanish.
-/

noncomputable section
namespace Stability.Isolation
open Plane Pad Power Scalar Rates

variable {n m d D i : ℕ}

theorem OnlyZero.conjugate {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {F : E → E} {G : H → H}
    (hg : OnlyZero G) (u : E ≃L[ℝ] H) (h : ∀ x, u (F x) = G (u x)) : OnlyZero F := by
  intro x hx
  apply u.injective
  rw [map_zero]
  exact hg _ (by rw [← h,hx,map_zero])

theorem OnlyZero.sink {E : Type} [Zero E] {F : E → E} (h : OnlyZero F) :
    OnlyZero (Pad.field 1 F) := by
  intro x hx
  refine Prod.ext (h _ (congrArg Prod.fst hx)) ?_
  have hh : (-10 : ℝ) • x.2 = 0 := congrArg Prod.snd hx
  exact (smul_eq_zero.mp hh).resolve_left (by norm_num)

theorem OnlyZero.pair {E : Type} [Zero E] {F : E → E} (h : OnlyZero F) (hd : 2 ≤ d) :
    OnlyZero (DegreePad.pair d F) := by
  intro x hx
  have h₁ : x.1 = 0 := h.sink _ (congrArg Prod.fst hx)
  refine Prod.ext h₁ ?_
  have h₂ : -10 * x.2 0 - (x.1.2 0)^d = 0 := congrFun (congrArg Prod.snd hx) 0
  funext i
  fin_cases i
  simpa [h₁,zero_pow (show d ≠ 0 by omega)] using h₂

def Unique (n d i : ℕ) := Poly.Domain n d i ∧ OnlyZero (Poly.field n i)

theorem pad (hm : n+2 ≤ m) (hd : 2 ≤ d) :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ i, Unique n 2 i →
      Unique m d (g i) ∧ (ODE.LS (Poly.field m (g i)) ↔ ODE.LS (Poly.field n i)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    exact ⟨_,DegreePad.index_pr n d,fun i hi => ⟨⟨DegreePad.valid hd hi.1,
      (hi.2.pair hd).conjugate _ (DegreePad.formula n d i)⟩,(DegreePad.preserves n i hd).ls⟩⟩
  | succ j _ ih =>
    obtain ⟨g,hg,h⟩ := ih
    refine ⟨_,(Padding.index_pr j).comp hg,fun i hi => ?_⟩
    obtain ⟨⟨hv,hz⟩,hs⟩ := h i hi
    refine ⟨⟨Padding.valid hd hv,?_⟩,(DegreePad.next j (g i)).ls.trans hs⟩
    simp only [Poly.field,Padding.index,Poly.decode_encode]
    exact hz.sink.conjugate _ (Padding.conjugate _)

open Moments.Polynomial

theorem unique_rows (h : OnlyZero (Poly.field n i)) :
    OnlyZero (original (rows n i)) := by
  apply h.conjugate (sep n).toContinuousLinearEquiv
  exact inverse_field (sep n).symm.toContinuousLinearEquiv (original_rows n i)

theorem moment (n : ℕ) (hd : 2 ≤ D) :
    ∃ m, m+2 = (n+2+D).choose D - 1 ∧ ∃ g : ℕ → ℕ, Primrec g ∧ ∀ i,
      (∀ a, (rows n i a).totalDegree ≤ D) →
      Poly.field n i 0 = 0 → HasFDerivAt (𝕜 := ℝ) (Poly.field n i) 0 0 →
      OnlyZero (Poly.field n i) → Unique m 2 (g i) ∧
      (ODE.LS (Poly.field m (g i)) ↔ ODE.LS (Poly.field n i)) := by
  obtain ⟨m,hm,e,g,hg,t⟩ := encoded_lift n hd
  refine ⟨m,hm,g,hg,fun i hb h₀ hf hz => ?_⟩
  obtain ⟨hv,hl⟩ := t i hb h₀ hf
  have hc := Moments.coordinates (sep n).symm.toContinuousLinearEquiv (original_rows n i)
  exact ⟨⟨hv,hl.stationary_zero (unique_rows hz)⟩,hl.ls.trans hc.1.symm⟩

def AllDegrees : Prop := ∃ n₀, ∀ n ≥ n₀, ∀ d ≥ 2,
  CompleteOn PiThree (Unique n d) (fun i => ODE.LS (Poly.field n i))

theorem all_degrees_of_flat {f : ℕ → ℕ} (hd : 2 ≤ D) (hf : Computable f)
    (h : ∀ e, (∀ a, (rows n (f e) a).totalDegree ≤ D) ∧
      Poly.field n (f e) 0 = 0 ∧ HasFDerivAt (𝕜 := ℝ) (Poly.field n (f e)) 0 0 ∧
      OnlyZero (Poly.field n (f e)) ∧ (ODE.LS (Poly.field n (f e)) ↔ FiniteRows e)) :
    AllDegrees := by
  obtain ⟨m,_,g,hg,t⟩ := moment n hd
  refine ⟨m+2,fun j hj d hd => ?_⟩
  obtain ⟨p,hp,hp'⟩ := pad hj hd
  obtain ⟨U,hU,hu⟩ := (Poly.upper j d).1
  refine ⟨⟨U,hU,fun i hi => hu i hi.1⟩,hard_of_complete_index finiteRows_complete
    (hp.to_comp.comp (hg.to_comp.comp hf)) (fun e => ?_)⟩
  obtain ⟨hb,h₀,hf',hz,he⟩ := h e
  obtain ⟨hv,hs⟩ := t _ hb h₀ hf' hz
  obtain ⟨hp'',hl⟩ := hp' _ hv
  exact ⟨hp'',hl.trans (hs.trans he)⟩

theorem Family.all_degrees (h : Family n D 1) (hd : 2 ≤ D) : AllDegrees := by
  obtain ⟨f,hf,h⟩ := h
  refine all_degrees_of_flat (n := n) hd hf (fun e => ?_)
  obtain ⟨⟨⟨hv,hj,_⟩,hz⟩,he⟩ := h e
  exact ⟨((Endpoint.Code.exactDegree_iff _ (by omega : 0 < D)).mp hv.2).1,hv.1,
    flat_of_first_jet hj,hz,he⟩

end Stability.Isolation
