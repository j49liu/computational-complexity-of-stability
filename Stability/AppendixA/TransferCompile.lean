import Stability.AppendixA.TransferColumns
import Stability.AppendixA.TransferLocal

/-! # Compilation of a finite logical stack program into two physical stacks

A finite marker-delimited window on the right stack stores every track,
including the history. Both outside tails are arbitrary. -/
namespace Stability.Transfer

variable {Q I A H : Type}

def encode : Logical.Cmd I A H → Op (Option I) (A ⊕ H)
  | .idle => .idle
  | .push i a => .use true (some i) (.inl a)
  | .pop i a => .use false (some i) (.inl a)
  | .record h => .use true none (.inr h)
  | .erase h => .use false none (.inr h)

@[simp] theorem encode_back (c : Logical.Cmd I A H) :
    encode (Logical.back c) = rev (encode c) := by cases c <;> rfl

def compile (g : Logical.Graph Q I A H) : Graph Q (Option I) (A ⊕ H) :=
  fun q c r => ∃ d, g q d r ∧ c = encode d

variable {g : Logical.Graph Q I A H} {q t : Q}

theorem compile_rev (g : Logical.Graph Q I A H) :
    compile (Logical.Rev g) = converse (compile g) := by
  funext q c r
  apply propext
  constructor
  · rintro ⟨d,hd,rfl⟩
    exact ⟨_,hd,(encode_back d).symm⟩
  rintro ⟨d,hd,he⟩
  exact ⟨Logical.back d,by simpa [Logical.Rev],by rw [encode_back,← he,rev_rev]⟩

theorem compile_branch (hg : Logical.Local g) : Branch (compile g) := by
  rintro q _ r _ t ⟨c,e,rfl⟩ ⟨d,f,rfl⟩
  rcases hg e f with ⟨rfl,rfl⟩ | h
  · exact .inl ⟨rfl,rfl⟩
  cases h with
  | data i h => exact .inr (.pop _ (fun e => h (Sum.inl.inj e)))
  | history h => exact .inr (.pop _ (fun e => h (Sum.inr.inj e)))

def tracks (x : Logical.Mem I A H) : Option I → List (A ⊕ H)
  | none => x.2.map .inr
  | some i => (x.1 i).map .inl

abbrev Tail (I A H : Type) := Word (Option I) (A ⊕ H)

def store (x : Logical.Mem I A H) (n : ℕ) (l r : Tail I A H) :=
  frame (columns (tracks x) n) l r

theorem track_le [Fintype I] (x : Logical.Mem I A H) (i : Option I) :
    (tracks x i).length ≤ Logical.cells x := by
  cases i with
  | none => simp [tracks,Logical.cells]
  | some i =>
    simp only [tracks,List.length_map,Logical.cells]
    exact (Finset.single_le_sum (f := fun j => (x.1 j).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_right ..)

variable [DecidableEq I] {x y : Logical.Mem I A H} {n : ℕ}

theorem tracks_put (x : Logical.Mem I A H) (i : I) (a : A) :
    tracks (Logical.put x.1 i a,x.2) = Logical.put (tracks x) (some i) (.inl a) := by
  funext j
  cases j with
  | none => simp [tracks,Logical.put]
  | some j =>
    by_cases hj : j = i
    · subst j; simp [tracks]
    simp [tracks,Logical.put,hj]

theorem tracks_rec (x : Logical.Mem I A H) (h : H) :
    tracks (x.1,h :: x.2) = Logical.put (tracks x) none (.inr h) := by
  funext j
  cases j <;> simp [tracks,Logical.put]

omit [DecidableEq I] in
theorem compile_merge (b : Logical.Block Q I A H) :
    Branch (converse (compile b.edge)) := by
  rw [← compile_rev]
  exact compile_branch b.merge

theorem terminal (b : Logical.Block Q I A H) {m r} :
    ¬Edge (compile b.edge) (.base b.stop) m r := by
  intro h
  cases h with
  | stay h | enter h => obtain ⟨c,hc,_⟩ := h; exact b.last hc

theorem initial (b : Logical.Block Q I A H) {m r} :
    ¬Edge (compile b.edge) r m (.base b.start) := by
  intro h
  cases h with
  | stay h | exit h => obtain ⟨c,hc,_⟩ := h; exact b.first hc

variable [Fintype I]

theorem step {c} (e : g q c t) (h : Logical.Acts c x y)
    (hx : Logical.cells x < n) (hy : Logical.cells y < n) (l r : Tail I A H) :
    ∃ k, 0 < k ∧ k ≤ 2*n+6 ∧
      Run (compile g) k (.base q) (store x n l r) (.base t) (store y n l r) := by
  have hp (v w : Logical.Mem I A H) (i : Option I) (a : A ⊕ H)
      (he : tracks w = Logical.put (tracks v) i a) (hw : Logical.cells w < n) :
      (tracks v i).length + 1 < n := by
    have hs := (track_le w i).trans_lt hw
    rwa [he,Logical.put_at,List.length_cons] at hs
  unfold store
  cases c <;> simp only [Logical.Acts] at h
  · subst y
    exact ⟨1,by omega,by omega,.cons (.stay ⟨_,e,rfl⟩) .idle .nil⟩
  · subst y
    rename_i i a
    have hn := hp _ _ _ _ (tracks_put x i a) hy
    rw [tracks_put]
    exact ⟨_,Nat.succ_pos _,by omega,push ⟨_,e,rfl⟩ _ hn l r⟩
  · subst x
    rename_i i a
    have hn := hp _ _ _ _ (tracks_put y i a) hx
    rw [tracks_put]
    exact ⟨_,Nat.succ_pos _,by omega,pop ⟨_,e,rfl⟩ _ hn l r⟩
  · subst y
    rename_i a
    have hn := hp _ _ _ _ (tracks_rec x a) hy
    rw [tracks_rec]
    exact ⟨_,Nat.succ_pos _,by omega,push ⟨_,e,rfl⟩ _ hn l r⟩
  · subst x
    rename_i a
    have hn := hp _ _ _ _ (tracks_rec y a) hx
    rw [tracks_rec]
    exact ⟨_,Nat.succ_pos _,by omega,pop ⟨_,e,rfl⟩ _ hn l r⟩

theorem simulation {k : ℕ} (h : Logical.Run g k q x t y)
    (hw : ∀ j p z, Logical.Run g j q x p z → Logical.cells z < n) (l r : Tail I A H) :
    ∃ m, k ≤ m ∧ m ≤ k*(2*n+6) ∧
      Run (compile g) m (.base q) (store x n l r) (.base t) (store y n l r) := by
  induction h with
  | nil => exact ⟨0,le_rfl,Nat.zero_le _,.nil⟩
  | cons e a _ ih =>
    obtain ⟨m,hm,hb,hp⟩ := step e a (hw _ _ _ .nil) (hw _ _ _ (.cons e a .nil)) l r
    obtain ⟨u,hu,hv,hr⟩ := ih (fun _ _ _ h => hw _ _ _ (.cons e a h))
    exact ⟨u+m,by omega,by rw [Nat.succ_mul]; omega,hp.append hr⟩

end Stability.Transfer
