import Stability.AppendixA.CounterForwardPR
import Stability.AppendixA.CounterInverse

/-! # The ordered reversible walk for the numbered compiler

The two record algorithms are uniform in the table. They are partial
inverses even on malformed numerical records. On real tape configurations
the successful update is precisely the cyclic turn and crossing.
-/

namespace Stability.Counter.Print.Ordered
open PortWalk PortWalk.Tape Rates.Universal

theorem candidate_pr {A : Type} [Primcodable A]
    {l : A → Table} {w : A → Header} {a : A → ℕ}
    (hl : Primrec l) (hw : Primrec w) (ha : Primrec a) :
    Primrec (fun x => candidate (l x) (w x) (a x)) :=
  hw.pair ((direction_pr hl hw ha).pair ha)

private theorem perWindow_pr :
    Primrec (fun x : (Table × ℕ) × Cells =>
      (List.range (x.1.1.length+1)).map (candidate x.1.1 (x.1.2,x.2))) := by
  have hl : Primrec (fun x : (Table × ℕ) × Cells => x.1.1) := Primrec.fst.comp .fst
  have hw : Primrec (fun x : (Table × ℕ) × Cells => (x.1.2,x.2)) :=
    (Primrec.snd.comp .fst).pair .snd
  exact Primrec.list_map (g := fun x => candidate x.1.1 (x.1.2,x.2))
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp hl)))
    (candidate_pr (hl.comp .fst) (hw.comp .fst) .snd)

theorem cohort_pr : Primrec₂ cohort :=
  Primrec.list_flatMap
    (g := fun (x : Table × ℕ) b => (List.range (x.1.length+1)).map (candidate x.1 (x.2,b)))
    (.const cellsList) perWindow_pr

theorem candidates_pr : Primrec candidates :=
  Primrec.list_flatMap (Primrec.list_range.comp .list_length) cohort_pr

theorem inverse_pr : Primrec₂ inverse :=
  Primrec.list_head?.comp (filter_pr
    (p := fun t : Table × Data => fun x => decide (forward t.1 x = some t.2))
    (candidates_pr.comp .fst)
    (Primrec.eq.comp (forward_pr.comp (Primrec.fst.comp .fst) .snd)
      (Primrec.option_some.comp (Primrec.snd.comp .fst))).decide)

variable {N : ℕ} (M : Machine (Fin N))

theorem entry_code_eq (w : Frame N) (i : ℕ) :
    code (entry M w i) = candidate (matrix M) (headCode w) (name (label M w i)) := by
  simp only [code,entry,candidate,direction_eq]

/-- The step exactly tests the input record, including its arrival
direction. The statement holds for every choice of the uninspected bits. -/
theorem forward_iff (x : Cfg N) (d : ℤ) (a : ℕ) (z : Data) :
    forward (matrix M) (headCode (view x),d,a) = some z ↔
      ∃ i y j, (headCode (view x),d,a) = code (entry M (view x) i) ∧
        (ports M).step (x,i) = some (y,j) ∧ z = code (output M y j) := by
  constructor
  · intro h
    obtain ⟨w,i,hi,he⟩ := forward_valid M h
    have hw : view x = w := by
      have e : headCode (view x) = headCode w := congrArg Prod.fst he
      have h₁ := congrArg Prod.fst e
      have h₂ := congrArg Prod.snd e
      exact Prod.ext (Fin.ext h₁) h₂
    subst w
    rw [he,forward_entry _ _ _ hi] at h
    obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨y,j,hj,rfl⟩ := (depart_iff _ _ _ _).mp hr
    exact ⟨_,_,_,he,hj,rfl⟩
  rintro ⟨i,y,j,he,hj,rfl⟩
  rw [he]
  exact forward_step _ hj

/-- Exactly one update is needed per port step and vice versa. -/
theorem crossing_iff (x : Cfg N) (d : ℤ) (a : ℕ) (z : Data) :
    inverse (matrix M) z = some (headCode (view x),d,a) ↔
      ∃ i y j, (headCode (view x),d,a) = code (entry M (view x) i) ∧
        (ports M).step (x,i) = some (y,j) ∧ z = code (output M y j) :=
  (inverse_iff _ _ _).trans (forward_iff _ _ _ _ _)

theorem ordered_compiler :
    ∃ p : ℕ → ℕ → Table, Primrec₂ p ∧
      ∀ j n, ∃ N : ℕ, 0 < N ∧ ∃ M : Machine (Fin N), p j n = matrix M ∧
      ((∃ x, Infinite M.run x) ↔ ¬U j n) ∧
      ((∃ u, Infinite (ports M).step u) ↔ ¬U j n) ∧
      ((∃ u, TwoSided (ports M).step u) ↔ ¬U j n) := by
  obtain ⟨p,hp,h⟩ := numbered_compiler
  refine ⟨p,hp,fun j n => ?_⟩
  obtain ⟨N,hN,M,he,hi,_⟩ := h j n
  exact ⟨N,hN,M,he,hi,(infinite_iff M).symm.trans hi,(twoSided_iff M).symm.trans hi⟩

theorem ordered_padding :
    ∃ p : Padding.Printer, Primrec₂ p ∧ ∀ c : Padding.Cost, (∀ j i, (p j i).length ≤ c j i) →
    ∀ j n T r, Padding.recover j T (Padding.probes p c j T) = some (n,r) →
      j+n+10 < T ∧ r.length ≤ T ∧ Padding.charged c j T ≤ (T+1)*T ∧
      (candidates r).length ≤ 8*T*(T+1) ∧
      ∃ N : ℕ, 0 < N ∧ ∃ M : Machine (Fin N), r = matrix M ∧
        ((∃ x, Infinite M.run x) ↔ ¬U j n) ∧
        ((∃ u, Infinite (ports M).step u) ↔ ¬U j n) ∧
        ((∃ u, TwoSided (ports M).step u) ↔ ¬U j n) := by
  obtain ⟨p,hp,h⟩ := ordered_compiler
  refine ⟨p,hp,?_⟩
  intro c hc j n T r he
  obtain ⟨ht,hl⟩ := Padding.recovered_bounds hc he
  refine ⟨ht,hl,Padding.charged_le _ _ _,?_,?_⟩
  · rw [candidates_length]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hl) (by omega)
  obtain ⟨_,rfl⟩ := (Padding.recover_iff _ _ _ _ _ _).mp he
  exact h j n

end Stability.Counter.Print.Ordered
