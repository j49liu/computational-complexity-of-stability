import Stability.Section11.EndpointSearch

/-! Proposition 11.2. The endpoint decision problems admit a single
computable reduction to testing finite systems of rational polynomial
equations over the reals. The last corollary makes the real algebraic
decision step explicit in its hypotheses. -/
noncomputable section
namespace Stability.Endpoint
open Plane Pad Power Euler

/-- Squared Euclidean radius, expressed in the coordinates of the
polynomial decoder. The norm on the implementation space is the max norm. -/
def squared {n : ℕ} (x : Space n) := ∑ i, ((sep n).symm x i) ^ 2

def Promise (n e : ℕ) := Bound (Poly.field n e) squared

theorem promise_iff (n e : ℕ) :
    Promise n e ↔ Bound (Poly.field n e) (fun x => Real.sqrt (squared x)) := by
  have h (x : Space n) : 0 ≤ squared x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [Promise,Bound,Real.sqrt_le_sqrt_iff (h _)]

theorem Promise.stable {n e : ℕ} (h : Promise n e) : ODE.LS (Poly.field n e) := by
  refine Bound.stable h ?_ ?_ ?_
  · exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (sep n).symm.continuous).pow _
  · simp [squared]
  intro x
  simpa only [squared,eval_energy,LinearIsometryEquiv.norm_map] using
    norm_le_energy ((sep n).symm x)

namespace Code

variable {m : ℕ}
abbrev Equations (m : ℕ) := List (Row m)

def Common (L : Equations m) (w : Point m) :=
  ∀ p ∈ L, MvPolynomial.aeval w (poly p) = 0

def Alone (L : Equations m) :=
  ∃ b : ℝ, 0 < b ∧ ∀ w : Point m, (∑ i, w i ^ 2) < b → Common L w → w = 0

def Only (L : Equations m) := ∀ w : Point m, Common L w → w = 0

def equations (B : Field m) (k : ℕ) :=
  (List.range (k+1)).map fun j => iterate B (j+1)

theorem equations_pr (m : ℕ) : Primrec₂ (equations (m := m)) :=
  Primrec.list_map (g := fun (z : Field m × ℕ) j => iterate z.1 (j+1))
    (Primrec.list_range.comp (Primrec.succ.comp .snd))
    (((iterate_pr m).comp (Primrec.fst.comp .fst) (Primrec.succ.comp .snd)).to₂)

theorem common_iff (B : Field m) (k : ℕ) (w : Point m) :
    Common (equations B k) w ↔ Zeros (system B) k w := by
  constructor
  · intro h i
    have hi := h _ (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩)
    simpa only [iterate_spec] using hi
  intro h p hp
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  rw [iterate_spec]
  exact h ⟨j,List.mem_range.mp hj⟩

/-- The transformation of sparse rational lists works in every
dimension, independently of the choice of isometric coordinates. -/
theorem transform (m : ℕ) :
    ∃ f : Field m → Equations m, Computable f ∧
      ∀ (B : Field m) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [ProperSpace E] {F : E → E} {u : E ≃ₗᵢ[ℝ] Point m},
        Realizes F u (system B) → Bound F (fun x => ∑ i, u x i ^ 2) →
        (ODE.LAS F ↔ Alone (f B)) ∧ (ODE.GAS F ↔ Only (f B)) := by
  obtain ⟨g,hg,ha⟩ := search m
  refine ⟨fun B => equations B (g B),
    (equations_pr _).to_comp.comp Computable.id hg,?_⟩
  intro B E _ _ _ F u hF hb
  obtain ⟨a,h⟩ := ha B
  have hp : Bound F (fun x => MvPolynomial.aeval (u x) (energy m)) := by
    simp only [eval_energy]
    exact hb
  simpa only [Alone,Only,common_iff,Isolated,Trivial,eval_energy] using hF.criterion hp h

end Code

/-- For each dimension the same total computable map produces both
finite tests. The input degree need not be fixed. -/
theorem reduction (n : ℕ) :
    ∃ f : ℕ → Code.Equations (n+2), Computable f ∧ ∀ e, Promise n e →
      (ODE.LAS (Poly.field n e) ↔ Code.Alone (f e)) ∧
      (ODE.GAS (Poly.field n e) ↔ Code.Only (f e)) := by
  obtain ⟨g,hg,ha⟩ := Code.transform (n+2)
  have hB := ((Code.ofTable_pr n).comp (Poly.decode_pr n)).to_comp
  exact ⟨_,hg.comp hB,fun e hb => ha _ (Code.realization (Poly.decode n e)) hb⟩

private theorem pull {α : Type} [Primcodable α] {Q : α → Prop} {f : ℕ → α}
    {D P : ℕ → Prop} (hq : ComputablePred Q) (hf : Computable f)
    (he : ∀ e, D e → (P e ↔ Q (f e))) : Upper ComputablePred D P := by
  refine ⟨fun e => Q (f e),?_,fun e h => (he e h).symm⟩
  obtain ⟨g,hg,h⟩ := ComputablePred.computable_iff.mp hq
  exact ComputablePred.computable_iff.mpr ⟨g ∘ f,hg.comp hf,by rw [h]; rfl⟩

/-- The remaining real-closed-field step, restricted to isolation and
absence of other zeros for a list of rational polynomials. -/
theorem decision_of_rcf (n : ℕ)
    (hi : ComputablePred (Code.Alone (m := n+2)))
    (hz : ComputablePred (Code.Only (m := n+2))) :
    Upper ComputablePred (Promise n) (fun e => ODE.LAS (Poly.field n e)) ∧
    Upper ComputablePred (Promise n) (fun e => ODE.GAS (Poly.field n e)) := by
  obtain ⟨f,hf,h⟩ := reduction n
  exact ⟨pull hi hf (fun e he => (h e he).1),pull hz hf (fun e he => (h e he).2)⟩

end Stability.Endpoint
