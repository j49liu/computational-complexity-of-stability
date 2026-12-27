import Stability.AppendixA.Tuples

/-!
# Lemma A.2 for algorithms on finitely many ordinary stacks

Both directions of the partial injection use the same ports and may use
arbitrarily many fixed work stacks. The reverse algorithm is required to
succeed only on the image. Space counts all occupied cells, including the
bottom markers and the history.
-/

namespace Stability.Logical

variable {Q R I A H : Type} [DecidableEq I]

def cells [Fintype I] (x : Mem I A H) : ℕ := (∑ i, (x.1 i).length) + x.2.length

private theorem put_size [Fintype I] (x : I → List A) (i : I) (a : A) :
    (∑ j, (put x i a j).length) = (∑ j, (x j).length) + 1 := by
  have h : (∑ j ∈ Finset.univ.erase i, (put x i a j).length) =
      ∑ j ∈ Finset.univ.erase i, (x j).length :=
    Finset.sum_congr rfl fun j hj => by rw [put_away _ (Finset.mem_erase.mp hj).1]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j => (x j).length) (Finset.mem_univ i),h,put_at]
  simp [add_assoc]

theorem Acts.space [Fintype I] {c : Cmd I A H} {x y : Mem I A H} (h : Acts c x y) :
    cells y ≤ cells x + 1 := by
  cases c <;> simp only [Acts] at h <;> rw [h] <;> simp [cells,put_size] <;> omega

theorem Run.space [Fintype I] {g : Graph Q I A H} {n p q x y}
    (h : Run g n p x q y) : cells y ≤ cells x + n := by
  induction h with
  | nil => simp
  | cons _ h _ ih => have := h.space; omega

theorem Run.prefix_le {g : Graph Q I A H} {n m p q r x y z} (hl : Local g)
    (ht : ∀ ⦃c s⦄, ¬g q c s)
    (h : Run g n p x q y) (a : Run g m p x r z) : m ≤ n := by
  induction h generalizing m with
  | nil =>
    cases a with
    | nil => exact le_rfl
    | cons e _ _ => exact (ht e).elim
  | cons e h _ ih =>
    cases a with
    | nil => exact Nat.zero_le _
    | cons f k u =>
      rcases hl e f with ⟨rfl,rfl⟩ | hn
      · obtain rfl := h.det k
        exact Nat.succ_le_succ (ih ht u)
      · exact (hn.excludes h k).elim

def initial (o : List I) (x : I → List A) : Mem (Slot I) (Option A) H :=
  (pack false (data o x) blank [],[])

def time (o : List I) (x y : I → List A) (n m : ℕ) : ℕ :=
  4 * (n + m) + cost o x + 3 * cost o y + 7

abbrev LogAlphabet (Q R I A : Type) :=
  Token Q I (Option A) ⊕ Token R I (Option A)

variable [Fintype I] [Fintype Q] [Fintype R] [Fintype A]
    (f : Algorithm Q I (Option A)) (g : Algorithm R I (Option A))

/-- The four stages compute, uncompute, erase the input using the inverse
algorithm, and transfer the output back to the designated ports. -/
theorem compiler (o : List I) (ho : o.Nodup) :
    ∃ (S : Type) (_ : Fintype S)
      (c : Block S (Slot I) (Option A) (LogAlphabet Q R I A)),
      (∀ x y n m, f.Computes o x y n → g.Computes o y x m →
        c.Executes (time o x y n m) (initial o x) (initial o y)) ∧
      (∀ x n z, c.Executes n (initial o x) z →
        ∃ k w, Run f.edge k f.start (data o x,[]) f.stop w) := by
  let L : Token Q I (Option A) ↪ LogAlphabet Q R I A := ⟨Sum.inl,Sum.inl_injective⟩
  let D : Token R I (Option A) ↪ LogAlphabet Q R I A := ⟨Sum.inr,Sum.inr_injective⟩
  obtain ⟨S,hS,a,ha,hs⟩ := f.clean false L o ho
  obtain ⟨T,hT,b,hb,_⟩ := g.clean true D o ho
  obtain ⟨U,hU,d,hd⟩ := transfer (A := A) (LogAlphabet Q R I A) o ho
  refine ⟨(S ⊕ T) ⊕ U,inferInstance,(a.seq b.reverse).seq d,?_,?_⟩
  · intro x y n m h k
    have h' := hb _ _ _ k
    rw [show true = !false from rfl,pack_flip,pack_flip] at h'
    rw [show time o x y n m =
        2 * cost o y + 1 + 1 + (4*m + cost o x + 2 + 1 + (4*n + cost o y + 2)) by
      unfold time; omega]
    exact ((ha x y n h).seq h'.reverse).seq (hd y)
  · intro x n z h
    obtain ⟨_,_,u⟩ := h.first
    obtain ⟨_,_,v⟩ := u.first
    exact hs _ _ _ v

/-- Domain equality, exact output, running time, and a bound on every
reachable intermediate store. No behavior off the image is required of g. -/
theorem words (o : List I) (ho : o.Nodup) (F : (I → List A) → (I → List A) → Prop)
    (success : ∀ x y, F x y → ∃ n m, f.Computes o x y n ∧ g.Computes o y x m)
    (domain : ∀ x k w, Run f.edge k f.start (data o x,[]) f.stop w → ∃ y, F x y) :
    ∃ (S : Type) (_ : Fintype S)
      (c : Block S (Slot I) (Option A) (LogAlphabet Q R I A)),
      (∀ x, (∃ k z, c.Executes k (initial o x) z) ↔ ∃ y, F x y) ∧
      ∀ x y, F x y → ∃ n m, f.Computes o x y n ∧ g.Computes o y x m ∧
        (∀ k z, c.Executes k (initial o x) z ↔ k = time o x y n m ∧ z = initial o y) ∧
        (∀ k q z, Run c.edge k c.start (initial o x) q z →
          cells z ≤ cells (initial (H := LogAlphabet Q R I A) o x) + time o x y n m) := by
  obtain ⟨S,hS,c,hc,hd⟩ := compiler f g o ho
  refine ⟨S,hS,c,?_,?_⟩
  · intro x
    constructor
    · rintro ⟨k,z,h⟩
      obtain ⟨_,_,hk⟩ := hd x k z h
      exact domain x _ _ hk
    · rintro ⟨y,hy⟩
      obtain ⟨n,m,h,k⟩ := success x y hy
      exact ⟨_,_,hc _ _ _ _ h k⟩
  · intro x y hy
    obtain ⟨n,m,h,k⟩ := success x y hy
    have hrun := hc _ _ _ _ h k
    refine ⟨n,m,h,k,?_,?_⟩
    · intro j z
      constructor
      · exact fun a => Run.unique_end c.branch c.last a hrun
      · rintro ⟨rfl,rfl⟩
        exact hrun
    · intro j q z a
      exact a.space.trans (Nat.add_le_add_left (Run.prefix_le c.branch c.last hrun a) _)

end Stability.Logical
