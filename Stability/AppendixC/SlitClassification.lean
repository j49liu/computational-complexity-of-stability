import Stability.AppendixC.SlitFamily
import Stability.AppendixC.SlitVector
import Stability.AppendixC.SlitStrict

/-! # Theorem C.1 and Corollary C.5

Space n has n+2 real coordinates. The same index map realizes LAS,
GAS and the absence of small nonconstant cycles. The common Taylor jet
may be fixed before the input index is given. -/
noncomputable section
namespace Stability.Slit
open Plane Pad Power Scalar Rates
variable {K : ℝ} {n k : ℕ}

def Family (K : ℝ) (k : ℕ) (G : Power.Space n → Power.Space n) :=
  ∃ g : ℕ → ℕ, Primrec g ∧ ∀ e, ∃ F, Accepts (g e) F ∧ Instance K k G e F

theorem reduction (hk : 1 < K) (k n : ℕ) (hn : 3 ≤ n) :
    ∃ G : Power.Space n → Power.Space n, Family K k G := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨G,F,hz,h₁,h₂,hi⟩ := realization hk k m
  obtain ⟨g,hg,ha⟩ := named_compile hz h₁ h₂ m
  exact ⟨G,g,hg,fun e => ⟨_,ha e,hi e⟩⟩

variable {G : Power.Space n → Power.Space n}

theorem Family.hard (h : Family K k G) {C A} (ha : Index.Complete C A)
    {P : (Power.Space n → Power.Space n) → Prop}
    (hp : ∀ {e F}, Instance K k G e F → (P F ↔ A e)) :
    Hard C (Taylor.Holds (Common K k G)) (Taylor.Holds P) := by
  obtain ⟨g,hg,hi⟩ := h
  refine hard_of_complete_index ha hg.to_comp (fun e => ?_)
  obtain ⟨F,hF,h⟩ := hi e
  exact ⟨⟨F,hF,h.common⟩,(Taylor.holds_iff hF P).trans (hp h)⟩

theorem Family.las (h : Family K k G) :
    CompleteOn SigmaThree (Taylor.Holds (Common K k G)) (Taylor.Holds (n := n) ODE.LAS) := by
  obtain ⟨Q,hQ,he⟩ := (Taylor.upper n).2.1
  exact ⟨⟨Q,hQ,fun e ⟨F,hF,_⟩ => he e ⟨F,hF⟩⟩,h.hard Index.cofinite_complete Instance.las⟩

theorem Family.gas (h : Family K k G) :
    CompleteOn PiTwo (Taylor.Holds (Common K k G)) (Taylor.Holds (n := n) ODE.GAS) := by
  obtain ⟨Q,hQ,he⟩ := (Taylor.upper n).2.2
  exact ⟨⟨Q,hQ,fun e ⟨F,hF,_⟩ => he e ⟨F,hF⟩⟩,h.hard Index.total_complete Instance.gas⟩

theorem Family.free (h : Family K k G) :
    CompleteOn SigmaThree (Taylor.Holds (Common K k G)) (Taylor.Holds (n := n) Period.Free) := by
  obtain ⟨Q,hQ,he⟩ := Period.upper n
  exact ⟨⟨Q,hQ,fun e ⟨F,hF,h⟩ => he e ⟨F,hF,h.1.promised⟩⟩,
    h.hard Index.cofinite_complete Instance.free⟩

theorem relax
    {C : (ℕ → Prop) → Prop} {P : (Power.Space n → Power.Space n) → Prop}
    (hh : Hard C (Taylor.Holds (Common K k G)) (Taylor.Holds P)) :
    Hard C (Taylor.Holds (n := n) (Admissible K)) (Taylor.Holds P) := by
  intro A hA
  obtain ⟨g,hg,hi⟩ := hh A hA
  refine ⟨g,hg,fun e => ?_⟩
  obtain ⟨⟨F,hF,h₁,_⟩,he⟩ := hi e
  exact ⟨⟨F,hF,h₁⟩,he⟩

/-- Theorem C.1, including the unrestricted local Taylor problem. -/
theorem analytic_las (hk : 1 < K) (k n : ℕ) (hn : 3 ≤ n) :
    (∃ G : Power.Space n → Power.Space n, Family K k G ∧
      CompleteOn SigmaThree (Taylor.Holds (Common K k G)) (Taylor.Holds (n := n) ODE.LAS) ∧
      CompleteOn PiTwo (Taylor.Holds (Common K k G)) (Taylor.Holds (n := n) ODE.GAS) ∧
      StrictTaylor.Both StrictTaylor.Entire SigmaThree ODE.LAS (Common K k G)) ∧
    CompleteOn SigmaThree (Taylor.Holds (n := n) (Admissible K)) (Taylor.Holds (n := n) ODE.LAS) ∧
    StrictTaylor.Both StrictTaylor.Entire SigmaThree (ODE.LAS (E := Power.Space n))
      (Admissible K) ∧
    CompleteOn SigmaThree (IndexTest.Domain (StrictTaylor.Accepts (n := n)))
      (IndexTest.Holds (StrictTaylor.Accepts (n := n)) ODE.LAS) := by
  obtain ⟨G,h⟩ := reduction hk k n hn
  have hhard := relax h.las.2
  obtain ⟨Q,hQ,he⟩ := (Taylor.upper n).2.1
  exact ⟨⟨G,h,h.las,h.gas,(strict_las h.las.2).1⟩,
    ⟨⟨Q,hQ,fun e ⟨F,hF,_⟩ => he e ⟨F,hF⟩⟩,hhard⟩,strict_las hhard⟩

/-- Corollary C.5, with and without a prescribed common jet. -/
theorem periodic_free (hk : 1 < K) (k n : ℕ) (hn : 3 ≤ n) :
    (∃ G : Power.Space n → Power.Space n, Family K k G ∧
      CompleteOn SigmaThree (Taylor.Holds (Common K k G)) (Taylor.Holds (n := n) Period.Free) ∧
      CompleteOn SigmaThree (IndexTest.Holds StrictTaylor.Entire (Common K k G))
        (IndexTest.Holds (StrictTaylor.Entire (n := n)) Period.Free)) ∧
    CompleteOn SigmaThree (Taylor.Holds (n := n) (Admissible K)) (Taylor.Holds (n := n) Period.Free) ∧
    CompleteOn SigmaThree (IndexTest.Holds (StrictTaylor.Entire (n := n)) (Admissible K))
      (IndexTest.Holds (StrictTaylor.Entire (n := n)) Period.Free) := by
  obtain ⟨G,h⟩ := reduction hk k n hn
  have hhard := relax h.free.2
  obtain ⟨Q,hQ,he⟩ := Period.upper n
  exact ⟨⟨G,h,h.free,strict_free (fun _ he => he.1.promised) h.free.2⟩,
    ⟨⟨Q,hQ,fun e ⟨F,hF,h⟩ => he e ⟨F,hF,h.promised⟩⟩,hhard⟩,
    strict_free (fun _ h => h.promised) hhard⟩

end Stability.Slit
