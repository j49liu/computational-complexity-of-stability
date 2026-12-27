import Stability.Section12.Certificates

/-! ## A global counterexample to any one search for local certificates

For the simultaneous family in Theorem 4.1 we can arrange that
totality and cofiniteness agree. On this subfamily a sound test for
local attraction must miss some globally attracting stable field. -/
namespace Stability.Certificates
open Plane Scalar Rates Rates.Universal Rates.Separation

private theorem lower_set (A B : ℕ → Prop) (he : ∀ n, (∃ k, A (n+k)) ↔ B n) :
    ((∀ n, B n) ↔ ¬ Set.Finite {n | A n}) ∧
    (Set.Finite {n | ¬ B n} ↔ ¬ Set.Finite {n | A n}) := by
  have h₁ : ¬ Set.Finite {n | A n} → (∀ n, B n) := by
    intro hi n
    apply (he n).mp
    by_contra hn
    have hn := not_exists.mp hn
    apply hi
    refine (Set.finite_Iio n).subset ?_
    intro k hk
    change k < n
    by_contra h'
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h')
    exact hn l hk
  have h₂ : (∀ n, B n) → Set.Finite {n | ¬ B n} := by
    intro ht
    refine Set.finite_empty.subset (fun n hn => ?_)
    exact (hn (ht n)).elim
  have h₃ : Set.Finite {n | ¬ B n} → ¬ Set.Finite {n | A n} := by
    intro hc hf
    obtain ⟨a,ha⟩ := Set.Finite.bddAbove hc
    obtain ⟨b,hb⟩ := Set.Finite.bddAbove hf
    have hu : B (a+b+1) := by
      by_contra hn
      have : a+b+1 ≤ a := ha hn
      omega
    obtain ⟨l,hl⟩ := (he _).mpr hu
    have : a+b+1+l ≤ b := hb hl
    omega
  exact ⟨⟨h₃ ∘ h₂,h₁⟩,⟨h₃,h₂ ∘ h₁⟩⟩

private theorem below_enum {W : ℕ → ℕ → Prop} (hw : Enumerable W) :
    Enumerable (fun e n => ∃ k, W e (n+k)) := by
  let R := fun (a : ℕ × ℕ) (k : ℕ) => W a.1 (a.2 + k)
  have hr : REPred (fun a : ℕ × ℕ => W a.1 a.2) := hw
  have hpr : Primrec (fun a : (ℕ × ℕ) × ℕ => (a.1.1,a.1.2+a.2)) :=
    (Primrec.fst.comp .fst).pair (Primrec.nat_add.comp (Primrec.snd.comp .fst) .snd)
  have h : REPred (fun a : (ℕ × ℕ) × ℕ => R a.1 a.2) := by
    have haux := Partrec.comp hr hpr.to_comp
    exact haux
  exact Index.project_enumerable (P := R) h

/-- Enumerate all integers below an observed element. The resulting
set is either finite or the whole of ℕ. -/
theorem downward :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ e,
      (Index.Total (g e) ↔ ¬ Index.FiniteSection e) ∧
      (Index.Cofinite (g e) ↔ ¬ Index.FiniteSection e) := by
  obtain ⟨g,hg,he⟩ := universal (below_enum Rates.Universal.enumerable)
  refine ⟨g,hg,fun e => ?_⟩
  exact lower_set (U e) (U (g e)) (he e)

/-- Even an existential-universal predicate sound for LAS cannot cover
every GAS member of the simultaneous family. -/
theorem no_separator {n d : ℕ} {K : ℝ} (h : AttractionConstruction n d K)
    {Q : ℕ → Prop} (hq : SigmaTwo Q)
    (hs : ∀ i, Promised n d K i → Q i → ODE.LAS (Poly.field n i)) :
    ∃ i, Promised n d K i ∧ ODE.GAS (Poly.field n i) ∧ ¬ Q i := by
  obtain ⟨g,hg,he⟩ := h.family
  obtain ⟨f,hf,ha⟩ := downward
  obtain ⟨u,hu,ht⟩ := Index.infinite_complete.2 _ Index.total_complete.1
  by_contra! hall
  apply Index.total_not_sigma
  refine sigmaTwo_comp hq (hg.comp (hf.to_comp.comp hu)) (fun e => ?_)
  obtain ⟨hd,hr,hl,hg'⟩ := he (f (u e))
  have hv : Promised n d K (g (f (u e))) := ⟨hd,hr⟩
  exact ⟨fun h => hall _ hv (hg'.mpr ((ha _).1.mpr ((ht e).mp h))),
    fun h => (ht e).mpr ((ha _).2.mp (hl.mp (hs _ hv h)))⟩

theorem local_misses_global {n d : ℕ} {K : ℝ} (h : AttractionConstruction n d K)
    (V : ℕ → ℕ → Prop) (hv : REPred (fun z : ℕ × ℕ => V z.1 z.2))
    (hs : ∀ i k, Promised n d K i → V i k → ODE.LAS (Poly.field n i)) :
    ∃ i, Promised n d K i ∧ ODE.GAS (Poly.field n i) ∧ ∀ k, ¬ V i k := by
  obtain ⟨i,hi,hg,hn⟩ := no_separator h (re_sigmaTwo (Index.project_enumerable (P := V) hv))
    (fun e he ⟨k,hk⟩ => hs e k he hk)
  exact ⟨i,hi,hg,not_exists.mp hn⟩

end Stability.Certificates
