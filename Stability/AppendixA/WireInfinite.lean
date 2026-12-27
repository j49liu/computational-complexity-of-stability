import Stability.AppendixA.WireSuccess

/-! An infinite run may start inside a block. Cutting it just after each
success gives complete epochs. Each trace records the original labels
strictly between consecutive successes. -/
namespace Stability.Wire
open Transfer

variable {I A : Type}

structure InfiniteRun (p : Block I A) where
  q : ℕ → p.Q
  x : ℕ → Tape I A
  c : ℕ → Label I A
  b : ℕ → Bool
  edge : ∀ k, Edge p (q k) (c k) (b k) (q (k+1))
  acts : ∀ k, Acts (c k).1 (x k) (x (k+1))
  often : ∀ k, ∃ i ≥ k, b i = true

namespace InfiniteRun

variable {p : Block I A} (h : InfiniteRun p)

private theorem successes : (Set.ofPred fun i => h.b i = true).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨k,hk⟩
  obtain ⟨i,hi,he⟩ := h.often (k+1)
  exact (Nat.not_lt_of_ge (hk he)) hi

private theorem segment (i n : ℕ) (hs : ∀ j, i ≤ j → j < i+n → h.b j = false) :
    Path (Ordinary p) (h.q i) (h.x i) (List.ofFn fun j : Fin n => h.c (i+j.val))
      (h.q (i+n)) (h.x (i+n)) := by
  induction n generalizing i with
  | zero => exact .nil
  | succ n ih =>
    have e := h.edge i
    rw [hs i le_rfl (by omega)] at e
    have a := ih (i+1) (fun j hj hj' => hs j (by omega) (by omega))
    rw [List.ofFn_succ]
    refine .cons e (h.acts i) ?_
    simpa only [Fin.val_succ,Nat.add_right_comm i 1,Nat.add_assoc] using a

private theorem between {i j : ℕ} (hi : h.b i = true) (hj : h.b j = true) (hlt : i < j)
    (hs : ∀ a, i < a → a < j → h.b a = false) :
    Epoch p (h.x (i+1)) (List.ofFn fun d : Fin (j-(i+1)) => h.c (i+1+d.val)) (h.x (j+1)) := by
  have ei := h.edge i
  have ej := h.edge j
  rw [hi] at ei
  rw [hj] at ej
  have a := h.segment (i+1) (j-(i+1)) (fun k hk hk' => hs k hk (by omega))
  rw [ei.endpoints.2.2,Nat.add_sub_of_le hlt] at a
  rw [ej.endpoints.2.2] at ej
  exact ⟨_,_,_,a,ej,h.acts j⟩

theorem epochs :
    ∃ cut : ℕ → ℕ, ∃ w : ℕ → Trace I A,
      (StrictMono cut ∧ ∀ i, h.b i = true ↔ ∃ k, cut k = i+1) ∧
      ∀ k, Epoch p (h.x (cut k)) (w k) (h.x (cut (k+1))) ∧
        (w k).length+1 = cut (k+1) - cut k ∧
        ∀ i : Fin (w k).length, (w k).get i = h.c (cut k + i.val) := by
  let f := Nat.nth (fun i => h.b i = true)
  have mono : StrictMono f := Nat.nth_strictMono h.successes
  have mem : ∀ k, h.b (f k) = true := Nat.nth_mem_of_infinite h.successes
  have enum (i : ℕ) : h.b i = true ↔ ∃ k, f k = i := by
    change i ∈ Set.ofPred (fun j => h.b j = true) ↔ i ∈ Set.range f
    rw [← Nat.range_nth_of_infinite h.successes]
  refine ⟨fun k => f k+1,
    fun k => List.ofFn fun i : Fin (f (k+1) - (f k+1)) => h.c (f k+1+i.val),
    ⟨fun i j hij => Nat.succ_lt_succ (mono hij),?_⟩,?_⟩
  · intro i
    simpa using enum i
  intro k
  have lt : f k < f (k+1) := mono (Nat.lt_succ_self k)
  refine ⟨h.between (mem k) (mem (k+1)) lt ?_,?_,?_⟩
  · intro a lo hi
    by_contra! hn
    obtain ⟨j,rfl⟩ := (enum a).mp (by simpa using hn)
    have := mono.lt_iff_lt.mp lo
    have := mono.lt_iff_lt.mp hi
    omega
  · simp only [List.length_ofFn]
    omega
  · intro i
    rw [List.get_ofFn]
    rfl

end InfiniteRun

end Stability.Wire
