import Stability.Section09.ProductSmooth
import Stability.Section11.EndpointTables

/-! # A primitive-recursive printer with two varying rational inputs -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open Plane Pad Power Scalar Numeric Stability.Endpoint.Code
namespace Lists
variable {n : ℕ}

def Prints (f : ℕ → Vec (Fin n) → ℝ) :=
  ∃ g : ℕ → Row n, Primrec g ∧ ∀ e x, MvPolynomial.aeval x (poly (g e)) = f e x

theorem parameter {r : ℕ → QCode} (hr : Primrec r) :
    Prints (n := n) (fun e _ => val (r e)) := by
  refine ⟨fun e => [(0,r e)],
    Primrec.list_cons.comp ((Primrec.const _).pair hr) (.const []),fun e x => ?_⟩
  have h₀ : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 := by ext; rfl
  simp [Endpoint.Code.term,h₀]

theorem program : Prints (n := n) (fun e _ => e) := by
  simpa only [nat_val] using parameter (n := n) natQ_pr

theorem multiplier {N H : ℕ} (C : Setup N H) : Prints (n := n) (fun e _ => C.β e) := by
  obtain ⟨q,hq⟩ := rat_onto (C.c/4)
  have hi := invQ_pr.comp (natQ_pr.comp (Primrec.nat_add.comp C.compute (.const 2)))
  have h := parameter (n := n) (mulQ_pr.comp (.const q) hi)
  have he (e : ℕ) : val (mulQ q (invQ (natQ (C.K e + 2)))) = C.β e := by
    rw [mul_val,inv_val,nat_val,← rat_cast,hq,Setup.β]
    push_cast
    rw [← div_eq_mul_inv,div_div]
  simpa only [he] using h

theorem variable_row (i : Fin n) : Prints (fun _ x => x i) := by
  obtain ⟨l,hl⟩ := onto (MvPolynomial.X i)
  exact ⟨fun _ => l,.const _,fun e x => by rw [hl,MvPolynomial.aeval_X]⟩

theorem polynomial {f : Vec ι → ℝ} (hf : Form f)
    {z : ℕ → Vec (Fin n) → Vec ι} (hz : ∀ i, Prints (fun e x => z e x i)) :
    Prints (fun e x => f (z e x)) := by
  induction hf with
  | rat c =>
    obtain ⟨l,hl⟩ := onto (MvPolynomial.C c : MvPolynomial (Fin n) ℚ)
    exact ⟨fun _ => l,.const _,fun e x => by simp [hl]⟩
  | var i => exact hz i
  | add _ _ h k =>
    obtain ⟨a,ha,he⟩ := h
    obtain ⟨b,hb,hg⟩ := k
    exact ⟨fun e => a e ++ b e,Primrec.list_append.comp ha hb,
      fun e x => by rw [append,map_add,he,hg]⟩
  | mul _ _ h k =>
    obtain ⟨a,ha,he⟩ := h
    obtain ⟨b,hb,hg⟩ := k
    exact ⟨fun e => times (a e) (b e),(times_pr n).comp ha hb,
      fun e x => by rw [times_spec,map_mul,he,hg]⟩

theorem print_field {N H : ℕ} (C : Setup N H) (u : ι ≃ Fin n)
    {f : ℝ → ℝ → Vec ι → Vec ι} (h : VForm (withInputs f)) :
    ∃ g : ℕ → Field n, Primrec g ∧ ∀ e x i,
      MvPolynomial.aeval x (system (g e) i) = f e (C.β e) (x ∘ u) (u.symm i) := by
  let z := fun e : ℕ => fun x : Vec (Fin n) => cap (e:ℝ) (cap (C.β e) (x ∘ u))
  have hz (i : Inputs ι) : Prints (fun e x => z e x i) := by
    rcases i with _ | (_ | i)
    · exact program
    · exact multiplier C
    · exact variable_row (u i)
  choose r hr he using fun i => polynomial (h (u.symm i)) (z := z) hz
  exact ⟨fun e i => r i e,tuple_pr hr,fun e x i => he i e x⟩

end Lists

end Stability.Reward
