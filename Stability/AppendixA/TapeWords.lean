import Stability.AppendixA.TapeModel

/-! # Reversible word operations for tape algorithms

Only the original word ports participate in copying and transfer.
The additional stacks implement the work tapes and start blank.
A successful simulation costs three stack operations per tape step
and two more for entry and exit. -/
namespace Stability.Logical.TapeMachine
variable {I T Q R A : Type} [DecidableEq I] [DecidableEq T]

def Machine.Compiled (M : Machine Q I T A) (o : List I) :=
  ∃ (S : Type) (_ : Fintype S) (c : Algorithm S (J I T) (Option A)),
    (∀ x y n, M.Computes x y n →
      c.Computes (ports T o) (extend T x) (extend T y) (3*n+2)) ∧
    ∀ x k w, Run c.edge k c.start (data (ports T o) (extend T x),[]) c.stop w →
      ∃ y n, M.Computes x y n

private theorem data_restrict (o : List I) (hall : ∀ i, i ∈ o) (x : J I T → List A) :
    data (ports T o) (extend T (x ∘ Sum.inl)) = data (ports T o) x := by
  funext i
  cases i <;> simp [data,ports,extend,hall]

private theorem computes_restrict (o : List I) (hall : ∀ i, i ∈ o)
    {c : Algorithm Q (J I T) (Option A)} {x y : J I T → List A} {n : ℕ}
    (h : c.Computes (ports T o) (extend T (x ∘ Sum.inl)) (extend T (y ∘ Sum.inl)) n) :
    c.Computes (ports T o) x y n := by
  obtain ⟨z,hz,hy⟩ := h
  rw [data_restrict o hall] at hz
  refine ⟨z,hz,fun i hi => ?_⟩
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  exact hy _ (List.mem_map.mpr ⟨j,hj,rfl⟩)

omit [DecidableEq I] [DecidableEq T] in
private theorem size_extend (o : List I) (x : I → List A) :
    size (ports T o) (extend T x) = size o x := by
  rw [size,ports,List.map_map]
  rfl

private theorem computes_time {c : Algorithm Q (J I T) (Option A)} {o : List I}
    {x y : J I T → List A} {n m : ℕ}
    (h : c.Computes (ports T o) x y n) (h' : c.Computes (ports T o) x y m) : n = m := by
  obtain ⟨_,hn,_⟩ := h
  obtain ⟨_,hm,_⟩ := h'
  exact (Run.unique_end c.branch c.last hn hm).1

variable [Fintype I] [Fintype T] [Fintype A]

theorem words_of_compiled (f : Machine Q I T A) (g : Machine R I T A)
    (o : List I) (ho : o.Nodup) (hall : ∀ i, i ∈ o)
    (hf : f.Compiled o) (hg : g.Compiled o) (F : (I → List A) → (I → List A) → Prop)
    (success : ∀ x y, F x y → ∃ n m, f.Computes x y n ∧ g.Computes y x m)
    (domain : ∀ x z n, f.Computes x z n → ∃ y, F x y) :
    ∃ (S H : Type) (_ : Fintype S) (_ : Fintype H)
      (c : Block S (Slot (J I T)) (Option A) H),
      (∀ x, (∃ k z, c.Executes k (initial (ports T o) (extend T x)) z) ↔ ∃ y, F x y) ∧
      ∀ x y, F x y → ∃ n m, f.Computes x y n ∧ g.Computes y x m ∧
        (∀ k z, c.Executes k (initial (ports T o) (extend T x)) z ↔
          k = 12*(n+m) + 5*size o x + 15*size o y + 20*o.length + 23 ∧
          z = initial (ports T o) (extend T y)) ∧
        (∀ k q z, Run c.edge k c.start (initial (ports T o) (extend T x)) q z →
          cells z ≤ 12*(n+m) + 6*size o x + 15*size o y + 20*o.length +
            2*Fintype.card (J I T) + 23) := by
  obtain ⟨U,hU,a,ha,hd⟩ := hf
  obtain ⟨V,hV,b,hb,_⟩ := hg
  let F' (x y : J I T → List A) := F (x ∘ Sum.inl) (y ∘ Sum.inl)
  have hn : (ports T o).Nodup := ho.map Sum.inl_injective
  have hs (x y) (h : F' x y) : ∃ n m, a.Computes (ports T o) x y n ∧
      b.Computes (ports T o) y x m := by
    obtain ⟨n,m,hx,hy⟩ := success _ _ h
    exact ⟨_,_,computes_restrict o hall (ha _ _ n hx),computes_restrict o hall (hb _ _ m hy)⟩
  have hdom (x k w) (h : Run a.edge k a.start (data (ports T o) x,[]) a.stop w) :
      ∃ y, F' x y := by
    rw [← data_restrict o hall x] at h
    obtain ⟨z,n,hz⟩ := hd _ _ _ h
    obtain ⟨y,hy⟩ := domain _ z n hz
    exact ⟨extend T y,hy⟩
  obtain ⟨S,hS,c,hc,hr⟩ := words_bound a b (ports T o) hn F' hs hdom
  refine ⟨S,LogAlphabet U V (J I T) A,hS,inferInstance,c,?_,?_⟩
  · intro x
    rw [hc]
    exact ⟨fun ⟨y,hy⟩ => ⟨y ∘ Sum.inl,hy⟩,fun ⟨y,hy⟩ => ⟨extend T y,hy⟩⟩
  intro x y hxy
  obtain ⟨n,m,hx,hy⟩ := success x y hxy
  obtain ⟨i,j,hi,hj,he,hw⟩ := hr (extend T x) (extend T y) hxy
  have hlen : (ports T o).length = o.length := by simp [ports]
  rw [computes_time hi (ha x y n hx),computes_time hj (hb y x m hy),
    size_extend,size_extend,hlen] at he hw
  refine ⟨n,m,hx,hy,fun k z => ?_,fun k q z hz => ?_⟩
  · rw [he,show 4*((3*n+2)+(3*m+2)) + 5*size o x + 15*size o y + 20*o.length + 7 =
      12*(n+m) + 5*size o x + 15*size o y + 20*o.length + 23 by omega]
  have h := hw k q z hz
  omega

end Stability.Logical.TapeMachine
