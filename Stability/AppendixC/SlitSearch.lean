import Mathlib

/-! Uniform search for the next finite polynomial. The relation is
guarded by the current invariant so that search is total on every
code, including codes that cannot occur along a valid computation. -/
namespace Stability.Slit.Interpolation

variable {ι σ : Type} [Primcodable ι] [Primcodable σ]

theorem iterate_search (s₀ : σ) (I : ι → ℕ → σ → Prop) (R : ι → ℕ → σ → σ → Prop)
    (hI : ComputablePred (fun z : ι × ℕ × σ => I z.1 z.2.1 z.2.2))
    (hR : ComputablePred (fun z : ι × ℕ × σ × σ => R z.1 z.2.1 z.2.2.1 z.2.2.2))
    (h₀ : ∀ i, I i 0 s₀)
    (hex : ∀ i n s, I i n s → ∃ t, R i n s t)
    (hstep : ∀ i n s t, R i n s t → I i (n+1) t) :
    ∃ P : ι → ℕ → σ, Computable₂ P ∧ (∀ i n, I i n (P i n)) ∧
      ∀ i n, R i n (P i n) (P i (n+1)) := by
  classical
  let uncode (b : ℕ) := (@Encodable.decode σ Primcodable.toEncodable b).getD s₀
  have hu : Primrec uncode := Primrec.option_getD.comp .decode (.const _)
  let test (z : ι × ℕ × σ) (b : ℕ) := I z.1 z.2.1 z.2.2 → R z.1 z.2.1 z.2.2 (uncode b)
  have ht : ComputablePred (fun z : (ι × ℕ × σ) × ℕ => test z.1 z.2) := by
    have h₁ := hI.decide.comp (Computable.fst (α := ι × ℕ × σ) (β := ℕ))
    have h₂ := hR.decide.comp ((Computable.fst.comp .fst).pair
      ((Computable.fst.comp (Computable.snd.comp .fst)).pair
        ((Computable.snd.comp (Computable.snd.comp .fst)).pair (hu.to_comp.comp .snd))))
    apply Computable.computablePred
    exact (h₁.cond h₂ (.const true)).of_eq (fun z => by
      by_cases h : I z.1.1 z.1.2.1 z.1.2.2 <;> simp [test,h])
  have hs (z : ι × ℕ × σ) : ∃ b, test z b := by
    by_cases hi : I z.1 z.2.1 z.2.2
    · obtain ⟨t,ht⟩ := hex _ _ _ hi
      refine ⟨@Encodable.encode σ Primcodable.toEncodable t,fun _ => ?_⟩
      simp only [uncode,@Encodable.encodek σ Primcodable.toEncodable,Option.getD_some]
      exact ht
    exact ⟨0,fun h => (hi h).elim⟩
  let step (z : ι × ℕ × σ) := uncode (Nat.find (hs z))
  have hc : Computable step := hu.to_comp.comp (Computable.find (P := test) ht hs)
  let P (i : ι) := Nat.rec (motive := fun _ => σ) s₀ (fun n s => step (i,n,s))
  have hp : Computable₂ P := Computable.nat_rec (h := fun z : ι × ℕ =>
    fun p => step (z.1,p)) Computable.snd (.const _) (hc.comp ((Computable.fst.comp .fst).pair .snd)).to₂
  have hi (i : ι) (n : ℕ) : I i n (P i n) := by
    induction n with
    | zero => exact h₀ i
    | succ n ih => exact hstep i n _ _ (Nat.find_spec (hs (i,n,P i n)) ih)
  exact ⟨P,hp,hi,fun i n => Nat.find_spec (hs (i,n,P i n)) (hi i n)⟩

end Stability.Slit.Interpolation
