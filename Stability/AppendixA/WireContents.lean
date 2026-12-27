import Stability.AppendixA.PanelReport

/-! Unmatched writes form a prefix of each physical stack. At a marked
inspection the two prefixes therefore occur on the actual tape, including
the two different sentinel digits. -/
namespace Stability.Wire
open Panel Transfer

theorem Path.divide {Q I A : Type} {g : Graph Q I A} {q r : Q} {u v : Tape I A}
    {a b : Trace I A} (h : Path g q u (a ++ b) r v) :
    ∃ s x, Path g q u a s x ∧ Path g s x b r v := by
  induction a generalizing q u with
  | nil => exact ⟨_,_,.nil,h⟩
  | cons c a ih =>
    cases h with
    | cons e g k =>
      obtain ⟨_,_,ha,hb⟩ := ih k
      exact ⟨_,_,.cons e g ha,hb⟩

variable {b m : ℕ} {H : Type}

private def Starts (x : Stack.Word b) (s : List ℕ) :=
  ∀ i, ∀ h : i < s.length, Stack.digit (x i) = s[i]

private theorem Starts.push {x : Stack.Word b} {s : List ℕ} (h : Starts x s)
    (d : Stack.Letter b) : Starts (Stack.cons d x) (Stack.digit d :: s) := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i => exact h i (Nat.lt_of_succ_lt_succ hi)

private theorem Starts.pop {x : Stack.Word b} {s : List ℕ} {d : Stack.Letter b}
    (h : Starts (Stack.cons d x) s) : Starts x s.tail := by
  intro i hi
  cases s with
  | nil => cases hi
  | cons a s => exact h (i+1) (Nat.succ_lt_succ hi)

private theorem Starts.get {x : Stack.Word b} {s t : List ℕ}
    (h : Starts x (s ++ t)) (i : Fin s.length) : Stack.digit (x i.val) = s.get i := by
  rw [h i.val (by simp; omega),List.getElem_append_left i.isLt]
  rfl

private theorem update {x y : Bool → Stack.Word b} {c : Stack.Move b} {s : Stack.Memory}
    (h : Stack.Matches c x y) (hs : ∀ i, Starts (x i) (s i)) :
    ∀ i, Starts (y i) (Stack.update s c i) := by
  cases c with
  | idle =>
    change y = x at h
    exact h.symm ▸ hs
  | cross i a d =>
    intro j
    by_cases e : j = i
    · subst j
      have h' := hs i
      rw [h.1] at h'
      simpa only [Stack.update,ite_true] using h'.pop
    have he : j = (!i) := by cases i <;> cases j <;> simp_all
    simp only [Stack.update,ite_eq_right e]
    rw [he,h.2]
    exact (hs _).push _

variable {p : Block (Track m) (Ink H)} {q r : p.Q} {u v : Sheet m H} {w : Log m H}

private theorem emit_prefix (h : Path p.edge q u w r v)
    (f : Symbol m H → Stack.Letter b) (s : Stack.Memory)
    (hs : ∀ i, Starts (tapeCode f u i) (s i)) :
    ∀ i, Starts (tapeCode f v i) (emit f s w i) := by
  induction h generalizing s with
  | nil => exact hs
  | cons e a h ih => exact ih _ (update (a.matches f) hs)

private theorem inspection {i : Bool} {a z : Log m H}
    (h : Path p.edge q u (a ++ pause (some i) :: z) r v) :
    ∃ (q' r' : p.Q) (t : Sheet m H), Path p.edge q u a q' t ∧
      p.edge q' (pause (some i)) r' ∧ Path p.edge r' t z r v := by
  obtain ⟨_,_,ha,hz⟩ := h.divide
  cases hz with
  | cons e g k =>
    cases g
    exact ⟨_,_,_,ha,e,k⟩

theorem contents {i : Bool} {j : ℕ} (h : Path p.edge q u w r v) (hs : Shown i j w)
    (f : Symbol m H ≃ Stack.Letter b) (hf : Numbered f) :
    ∃ a z, w = a ++ pause (some i) :: z ∧ Quiet a ∧ Quiet z ∧
      Stack.Sentinels (moves f a) j ∧
      ∃ (q' r' : p.Q) (t : Sheet m H), Path p.edge q u a q' t ∧
        p.edge q' (pause (some i)) r' ∧ Path p.edge r' t z r v ∧
        ∃ common : List ℕ, common.length = j ∧
          (∀ k : Fin (common ++ [1]).length,
            Stack.digit (tapeCode f t true k.val) = (common ++ [1]).get k) ∧
          (∀ k : Fin (common ++ [2]).length,
            Stack.digit (tapeCode f t false k.val) = (common ++ [2]).get k) := by
  obtain ⟨a,z,rfl,ha,hz,hs⟩ := hs
  obtain ⟨q',r',t,hp,he,hz'⟩ := inspection h
  have hw : Stack.Sentinels (moves f a) j := hs b f hf []
  refine ⟨a,z,rfl,ha,hz,hw,q',r',t,hp,he,hz',?_⟩
  have hprefix : ∀ side, Starts (tapeCode f t side) (Stack.written (moves f a) side) :=
    emit_prefix hp f (fun _ => []) (by intro _ _ hi; cases hi)
  obtain ⟨common,l,d,hlen,h₁,h₂⟩ := hw
  have ht := hprefix true
  have hf' := hprefix false
  rw [h₁] at ht
  rw [h₂] at hf'
  exact ⟨common,hlen,ht.get,hf'.get⟩

end Stability.Wire
