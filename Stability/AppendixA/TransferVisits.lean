import Stability.AppendixA.TransferUnique
import Stability.AppendixA.UnaryOnce

/-! # The two inspections in the compiled interpreter

The unique times below refer to arbitrary physical prefixes from the
given store. The assertion about each inspection covers the entire tape. -/
namespace Stability.Unary
open Transfer

abbrev Exterior (m : ℕ) (H : Type) :=
  Tail (Logical.Slot (Fin (m+1))) (Option Unit) H

variable {m : ℕ} {A B C H : Type}
  {a : Device m A H} {b : Device m B H} {d : Device m C H}

abbrev physical (a : Device m A H) (b : Device m B H) (d : Device m C H) :=
  compile (program a b d).edge

theorem exit_inspection {p v f} (hp : p = first ∨ p = second)
    (he : Edge (physical a b d) (.base p) f v) :
    f = .idle ∧ phase p < phase v.origin := by
  have hi : IsInspection (program a b d) p := by
    rcases hp with rfl|rfl
    · exact first_idle _ _ _
    exact second_idle _ _ _
  obtain ⟨s,hs⟩ := hi.2
  cases he with
  | stay h =>
    obtain ⟨_,hf,_⟩ := h
    exact ⟨rfl,(phase_step hf).2 hp⟩
  | enter h =>
    obtain ⟨c,hf,he⟩ := h
    have hc := ((hs _ _).mp hf).2
    rw [hc] at he
    cases he

theorem enter_inspection {p v f} (hp : p = first ∨ p = second)
    (he : Edge (physical a b d) v f (.base p)) : f = .idle := by
  have hi : IsInspection (program a b d) p := by
    rcases hp with rfl|rfl
    · exact first_idle _ _ _
    exact second_idle _ _ _
  obtain ⟨s,hs⟩ := hi.1
  cases he with
  | stay => rfl
  | exit h =>
    obtain ⟨c,hf,he⟩ := h
    have hc := ((hs _ _).mp hf).2
    rw [hc] at he
    cases he

theorem physical_once {p q s n r x y} (hp : p = first ∨ p = second)
    (h : Run (physical a b d) n q s (.base p) x)
    (k : Run (physical a b d) r q s (.base p) y) : n = r ∧ x = y := by
  refine Run.unique_at (compile_branch (program a b d).branch) phase ?_
    (fun _ _ he => (exit_inspection hp he).2) h k
  rintro _ _ _ ⟨_,he,_⟩
  exact (phase_step he).1

private theorem nonempty_segment {q p x y n} (h : Run (physical a b d) n
    (.base q) x (.base p) y) (hne : phase q ≠ phase p) : 0 < n := by
  cases h with
  | nil => exact (hne rfl).elim
  | cons => exact Nat.succ_pos _

def Transferred (a : Device m A H) (b : Device m B H) (d : Device m C H)
    (x y j T n k : ℕ) (l r : Exterior m H) : Prop :=
  let u := program a b d
  let R := fun i => Run (physical a b d) i (.base u.start) (Transfer.store (start m H x) n l r)
  (∀ i z, R i (.base u.stop) z ↔ i = k ∧ z = Transfer.store (start m H y) n l r) ∧
  (∀ i q z, R i q z → i ≤ k) ∧
  ∃ i s, 0 < i ∧ i < s ∧ s < k ∧
    (∀ e z, R e (.base first) z ↔ e = i ∧ z = Transfer.store (visible m H x j) n l r) ∧
    (∀ e z, R e (.base second) z ↔ e = s ∧ z = Transfer.store (visible m H x (j+T)) n l r)

theorem Visits.transferred {x y j T t n : ℕ} (h : Visits a b d x y j T t)
    (hw : ∀ i q z, Logical.Run (program a b d).edge i (program a b d).start
      (start m H x) q z → Logical.cells z < n) (l r : Exterior m H) :
    ∃ k, t ≤ k ∧ k ≤ t*(2*n+6) ∧ Transferred a b d x y j T n k l r := by
  obtain ⟨i,s,u,rfl,h₁,h₂,h₃⟩ := h
  obtain ⟨i',hi,hi',r₁⟩ := simulation h₁ hw l r
  obtain ⟨s',hs,hs',r₂⟩ := simulation h₂ (fun _ _ _ hp => hw _ _ _ (h₁.append hp)) l r
  obtain ⟨u',hu,hu',r₃⟩ := simulation h₃
    (fun _ _ _ hp => hw _ _ _ ((h₁.append h₂).append hp)) l r
  have h₄ := r₁.append r₂
  have h₅ := h₄.append r₃
  have hb := compile_branch (program a b d).branch
  have h₆ := nonempty_segment r₁ (by change (0:ℕ) ≠ 1; decide)
  have h₇ := nonempty_segment r₂ (by change (1:ℕ) ≠ 4; decide)
  have h₈ := nonempty_segment r₃ (by change (4:ℕ) ≠ 6; decide)
  refine ⟨u'+(s'+i'),by omega,by rw [add_mul,add_mul]; omega,?_,
    fun _ _ _ hp => h₅.prefix_le hb (fun _ _ => terminal (program a b d)) hp,i',s'+i',h₆,
    by omega,by omega,?_,?_⟩
  · intro i z
    refine ⟨fun hp => hp.unique hb (fun _ _ => terminal (program a b d)) h₅,?_⟩
    rintro ⟨rfl,rfl⟩
    exact h₅
  · intro i z
    refine ⟨fun hp => physical_once (.inl rfl) hp r₁,?_⟩
    rintro ⟨rfl,rfl⟩
    exact r₁
  intro i z
  refine ⟨fun hp => physical_once (.inr rfl) hp h₄,?_⟩
  rintro ⟨rfl,rfl⟩
  exact h₄

end Stability.Unary
