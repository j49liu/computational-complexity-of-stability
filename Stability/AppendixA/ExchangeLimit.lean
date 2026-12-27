import Stability.AppendixA.Exchange

/-!
# Compactness for machines with an exchange instruction

The graph of each rule is the continuous image of the two untouched tails.
Taking finite intersections of its time translates handles varying starts.
Neither uniqueness of the next step nor length preservation is needed here.
-/

namespace Stability.Exchange

variable {X J Q : Type}

def Immortal (R : X → X → Prop) : Prop := ∃ x : ℕ → X, ∀ n, R (x n) (x (n+1))

theorem long_sequence {R : X → X → Prop} {x n} (h : Long R n x) :
    ∃ u : ℕ → X, u 0 = x ∧ ∀ i, i < n → R (u i) (u (i+1)) := by
  induction n generalizing x with
  | zero => exact ⟨fun _ => x,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨y,hxy,hy⟩ := h
    obtain ⟨u,rfl,hu⟩ := ih hy
    refine ⟨fun k => Nat.casesOn k x u,rfl,?_⟩
    rintro (_ | i) hi
    · exact hxy
    · exact hu i (by omega)

theorem arbitrarily_long {R : X → X → Prop} (h : Immortal R) (n : ℕ) :
    ∃ x, Long R n x := by
  obtain ⟨u,hu⟩ := h
  suffices ∀ i, Long R n (u i) from ⟨_,this 0⟩
  induction n with
  | zero => intro; trivial
  | succ n ih => exact fun i => ⟨_,hu i,ih (i+1)⟩

theorem compact_limit [TopologicalSpace X] [CompactSpace X] {R : X → X → Prop}
    (hc : IsClosed {p : X × X | R p.1 p.2}) (h : ∀ n, ∃ x, Long R n x) :
    Immortal R := by
  let S (n : ℕ) := {u : ℕ → X | ∀ i, i < n → R (u i) (u (i+1))}
  have hsub (n : ℕ) : S (n+1) ⊆ S n :=
    fun _ hu i hi => hu i (by omega)
  have hne (n : ℕ) : (S n).Nonempty := by
    obtain ⟨x,hx⟩ := h n
    obtain ⟨u,_,hu⟩ := long_sequence hx
    exact ⟨u,hu⟩
  have hcl (n : ℕ) : IsClosed (S n) := by
    unfold S
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun _ => ?_
    have ct : Continuous fun u : ℕ → X => (u i,u (i+1)) :=
      (continuous_apply i).prodMk (continuous_apply (i+1))
    exact hc.preimage ct
  obtain ⟨u,hu⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    hsub hne (hcl 0).isCompact hcl
  exact ⟨u,fun i => Set.mem_iInter.mp hu (i+1) i (by omega)⟩

local instance : TopologicalSpace Tape := inferInstanceAs (TopologicalSpace (ℕ → Bool))
local instance : CompactSpace Tape := inferInstanceAs (CompactSpace (ℕ → Bool))
local instance : T2Space Tape := inferInstanceAs (T2Space (ℕ → Bool))

private theorem cont_append (l : Bits) : Continuous (Stream'.appendStream' l (α := Bool)) := by
  change Continuous (fun x : ℕ → Bool => (Stream'.appendStream' l x : ℕ → Bool))
  induction l with
  | nil => exact continuous_id
  | cons b l ih =>
    refine continuous_pi ?_
    rintro (_ | n)
    · exact continuous_const
    · exact (continuous_apply n).comp ih

variable (M : Table J Q)

private def graph (j : J) (p : Tape × Tape) : Pair Q Tape × Pair Q Tape :=
  (before (M j) Stream'.appendStream' p.1 p.2,after (M j) Stream'.appendStream' p.1 p.2)

theorem closed [TopologicalSpace Q] [T2Space Q] [Fintype J] :
    IsClosed {p : Pair Q Tape × Pair Q Tape | InfStep M p.1 p.2} := by
  have e : {p : Pair Q Tape × Pair Q Tape | InfStep M p.1 p.2} =
      ⋃ j, Set.range (graph M j) := by
    ext p
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_range]
    constructor
    · rintro ⟨j,x,y,h,k⟩
      exact ⟨j,(x,y),Prod.ext h.symm k.symm⟩
    · rintro ⟨j,⟨x,y⟩,rfl⟩
      exact ⟨j,x,y,rfl,rfl⟩
  rw [e]
  refine isClosed_iUnion_of_finite fun j => (isCompact_range (f := graph M j) ?_).isClosed
  unfold graph before after
  cases h : (M j).swap <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
    refine (continuous_const.prodMk (((cont_append _).comp continuous_fst).prodMk
      ((cont_append _).comp continuous_snd))).prodMk
        (continuous_const.prodMk (Continuous.prodMk ((cont_append _).comp ?_)
          ((cont_append _).comp ?_)))
  all_goals first | exact continuous_fst | exact continuous_snd

theorem reads [Fintype J] : Reads M
    (Finset.univ.sup fun j => max (M j).a.length (M j).b.length) := by
  intro j
  exact max_le_iff.mp (Finset.le_sup
    (f := fun j => max (M j).a.length (M j).b.length) (Finset.mem_univ j))

/-- The unbounded finite-run criterion of Appendix A. -/
theorem immortal_iff [Fintype J] [Fintype Q] :
    Immortal (InfStep M) ↔ ∀ n, ∃ p, Long (FinStep M) n p := by
  let _ : TopologicalSpace Q := ⊥
  let _ : DiscreteTopology Q := ⟨rfl⟩
  constructor
  · intro h n
    obtain ⟨x,hx⟩ := arbitrarily_long h n
    obtain ⟨p,hp⟩ := approx_exists (n * Finset.univ.sup
      (fun j => max (M j).a.length (M j).b.length)) x
    exact ⟨p,truncate_run (reads M) hx hp⟩
  · intro h
    apply compact_limit (closed M)
    intro n
    obtain ⟨p,hp⟩ := h n
    exact ⟨_,extend_run hp (fun _ => false) (fun _ => false)⟩

end Stability.Exchange
