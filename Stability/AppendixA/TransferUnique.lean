import Stability.AppendixA.TransferCompile

/-! # Determinism, endpoint uniqueness and the order of base states -/
namespace Stability.Transfer

variable {I A Q : Type}

private theorem cons_inj {a b : Letter I A} {l r : Word I A}
    (h : Stream'.cons a l = Stream'.cons b r) : a = b ∧ l = r :=
  ⟨congrFun h 0,funext fun i => congrFun h (i+1)⟩

theorem Acts.det {u : Move I A} {x y z} (h : Acts u x y) (k : Acts u x z) : y = z := by
  generalize hx : x = x' at k
  cases h <;> cases k
  · exact hx
  · obtain ⟨he,hf⟩ := Prod.mk.inj hx
    rw [he,(cons_inj hf).2]
  · obtain ⟨he,hf⟩ := Prod.mk.inj hx
    rw [hf,(cons_inj he).2]

theorem Separate.excludes {u v : Move I A} {x y z} (e : Separate u v)
    (h : Acts u x y) (k : Acts v x z) : False := by
  cases e with
  | read hne =>
    generalize hx : x = x' at k
    cases h <;> cases k <;> exact hne (cons_inj (by first | exact (Prod.mk.inj hx).1 |
      exact (Prod.mk.inj hx).2)).1

variable [DecidableEq I] {g : Graph Q I A} {q t s : State Q I} {x y z : Tape I A} {m n : ℕ}

theorem Run.unique (hg : Branch g) (ht : ∀ ⦃c w⦄, ¬ Edge g t c w)
    (h : Run g n q x t y) (k : Run g m q x t z) : n = m ∧ y = z := by
  induction h generalizing m with
  | nil =>
    cases k with
    | nil => exact ⟨rfl,rfl⟩
    | cons e _ _ => exact (ht e).elim
  | cons e h _ ih =>
    cases k with
    | nil => exact (ht e).elim
    | cons f a _ =>
      rcases branch hg e f with ⟨rfl,rfl⟩ | hn
      · obtain rfl := h.det a
        obtain ⟨rfl,rfl⟩ := ih ht (by assumption)
        exact ⟨rfl,rfl⟩
      exact (hn.excludes h a).elim

theorem Run.prefix_le (hg : Branch g) (ht : ∀ ⦃c w⦄, ¬ Edge g t c w)
    (h : Run g n q x t y) (k : Run g m q x s z) : m ≤ n := by
  induction h generalizing m with
  | nil =>
    cases k with
    | nil => exact le_rfl
    | cons e _ _ => exact (ht e).elim
  | cons e h _ ih =>
    cases k with
    | nil => exact Nat.zero_le _
    | cons f a k =>
      rcases branch hg e f with ⟨rfl,rfl⟩ | hn
      · obtain rfl := h.det a
        exact Nat.succ_le_succ (ih ht k)
      exact (hn.excludes h a).elim

/-- A completed simulation excludes any spurious exit, even allowing an
arbitrary tape and time at the exit state. -/
theorem simulation_unique [Fintype I] {H : Type} {b : Logical.Block Q I A H}
    {u v : Logical.Mem I A H} {k : ℕ} (h : b.Executes k u v)
    (hw : ∀ j p w, Logical.Run b.edge j b.start u p w → Logical.cells w < n)
    (l r : Tail I A H) :
    ∃ m, k ≤ m ∧ m ≤ k*(2*n+6) ∧
      (∀ j y, Run (compile b.edge) j (.base b.start) (store u n l r) (.base b.stop) y ↔
        j = m ∧ y = store v n l r) ∧
      ∀ i p w, Run (compile b.edge) i (.base b.start) (store u n l r) p w → i ≤ m := by
  obtain ⟨m,hk,hm,hr⟩ := simulation h hw l r
  refine ⟨m,hk,hm,fun j y => ⟨fun k => k.unique (compile_branch b.branch) (fun _ _ => terminal b) hr,?_⟩,
    fun _ _ _ k => hr.prefix_le (compile_branch b.branch) (fun _ _ => terminal b) k⟩
  rintro ⟨rfl,rfl⟩
  exact hr

def State.origin : State Q I → Q
  | .base q | .scan _ q _ _ | .bounce _ q _ | .top _ q _ => q

theorem Edge.projects {v} (h : Edge g q v t) :
    q.origin = t.origin ∨ ∃ c, g q.origin c t.origin := by
  cases h <;> first | exact .inl rfl | exact .inr ⟨_,by assumption⟩

theorem Run.monotone (f : Q → ℕ) (hf : ∀ ⦃a c b⦄, g a c b → f a ≤ f b)
    (h : Run g n q x t y) : f q.origin ≤ f t.origin := by
  induction h with
  | nil => exact le_rfl
  | cons e _ _ ih =>
    rcases e.projects with he | ⟨_,he⟩
    · rwa [he]
    exact (hf he).trans ih

theorem Run.unique_at (hg : Branch g) (f : Q → ℕ)
    (hf : ∀ ⦃a c b⦄, g a c b → f a ≤ f b)
    (ht : ∀ ⦃c w⦄, Edge g t c w → f t.origin < f w.origin)
    (h : Run g n q x t y) (k : Run g m q x t z) : n = m ∧ y = z := by
  induction h generalizing m with
  | nil =>
    cases k with
    | nil => exact ⟨rfl,rfl⟩
    | cons e _ a => exact ((ht e).not_ge (a.monotone f hf)).elim
  | cons e h p ih =>
    cases k with
    | nil => exact ((ht e).not_ge (p.monotone f hf)).elim
    | cons u a k =>
      rcases branch hg e u with ⟨rfl,rfl⟩ | hn
      · obtain rfl := h.det a
        obtain ⟨rfl,rfl⟩ := ih ht k
        exact ⟨rfl,rfl⟩
      exact (hn.excludes h a).elim

end Stability.Transfer
