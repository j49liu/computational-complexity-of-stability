import Stability.AppendixA.UnaryGraph

/-! # Compositional time bounds for the unary algorithms

A budget is a strictly increasing natural function obtained from successor
by composition and bounded iteration. It bounds the final registers
and charges every edge, including exits and sequencing edges. -/
namespace Stability.Unary
open Logical Logical.Algorithm Counter

inductive Budget
  | tick
  | cat (a b : Budget)
  | iter (a : Budget)

namespace Budget

def val : Budget → ℕ → ℕ
  | tick,n => n+1
  | cat a b,n => b.val (a.val n)
  | iter a,n => a.val^[n+1] n

theorem progress (a : Budget) (n : ℕ) : n+1 ≤ a.val n := by
  induction a generalizing n with
  | tick => exact le_rfl
  | cat a b ha hb => exact (ha n).trans (Nat.le_of_succ_le (hb (a.val n)))
  | iter a ha =>
    have hi : id ≤ a.val := fun k => Nat.le_of_succ_le (ha k)
    exact (ha n).trans (Function.monotone_iterate_of_id_le hi (Nat.succ_le_succ (Nat.zero_le n)) n)

theorem strict (a : Budget) : StrictMono a.val := by
  induction a with
  | tick => exact fun _ _ h => Nat.succ_lt_succ h
  | cat a b ha hb => exact hb.comp ha
  | iter a ha =>
    have hi : id ≤ a.val := fun k => Nat.le_of_succ_le (a.progress k)
    intro n k h
    exact lt_of_lt_of_le (ha.iterate (n+1) h) (Function.monotone_iterate_of_id_le hi
      (Nat.succ_le_succ h.le) k)

def plus3 (a : Budget) := a.cat (.cat .tick (.cat .tick .tick))

theorem plus3_val (a : Budget) (n : ℕ) : a.plus3.val n = a.val n + 3 := rfl

end Budget

def Capped (s : Bank) (n : ℕ) := ∀ i, s i ≤ n

theorem Capped.mono {s : Bank} {n k : ℕ} (h : Capped s n) (he : n ≤ k) :
    Capped s k := fun i => (h i).trans he

def Bounded (f : Bank → Bank) :=
  ∃ (B : ℕ) (a : Budget), ∀ m ≥ B, ∃ (Q : Type) (_ : Fintype Q) (b : Algo Q m),
    ∀ s n, Capped s n → Capped (f s) (a.val n) ∧
      ∃ k, n + k ≤ a.val n ∧ b.Runs k (store m s) (store m (f s))

theorem bounded_id : Bounded id :=
  ⟨0,.tick,fun _ _ => ⟨_,inferInstanceAs (Fintype Unit),skip _ _,fun _ n h =>
    ⟨h.mono (Nat.le_succ n),0,Nat.le_succ n,Run.nil⟩⟩⟩

theorem bounded_inc (i : ℕ) : Bounded (bump i) := by
  refine ⟨i+1,.tick,fun m hm => ⟨Bool,inferInstance,
    single (.push ⟨i,hm⟩ (some ())),fun s n h => ⟨?_,1,le_rfl,Runs.single (push_eq s hm)⟩⟩⟩
  intro j
  by_cases hj : j = i
  · subst j; rw [bump_same]; exact Nat.succ_le_succ (h i)
  rw [bump_other hj]
  exact Nat.le_succ_of_le (h j)

variable {f g : Bank → Bank}

theorem Bounded.seq (h : Bounded f) (h' : Bounded g) : Bounded (fun s => g (f s)) := by
  obtain ⟨B,a,h⟩ := h
  obtain ⟨C,b,h'⟩ := h'
  refine ⟨max B C,(a.cat b).cat .tick,fun m hm => ?_⟩
  obtain ⟨Q,hQ,u,hu⟩ := h m (max_le_iff.mp hm).1
  obtain ⟨R,hR,v,hv⟩ := h' m (max_le_iff.mp hm).2
  refine ⟨Q ⊕ R,inferInstance,u.seq v,fun s n hs => ?_⟩
  obtain ⟨hc,k,hk,hr⟩ := hu s n hs
  obtain ⟨hc',l,hl,hr'⟩ := hv _ _ hc
  exact ⟨hc'.mono (Nat.le_succ _),_,by change n + (l+1+k) ≤ b.val (a.val n)+1;omega,
    hr.seq hr'⟩

theorem bounded_times {i : ℕ} (h : Bounded f) (hi : ∀ s, f s i = s i) :
    Bounded (times i f) := by
  obtain ⟨B,a,h⟩ := h
  refine ⟨max B (i+1),a.plus3.iter,fun m hm => ?_⟩
  obtain ⟨hm',hi'⟩ := max_le_iff.mp hm
  obtain ⟨Q,hQ,b,hb⟩ := h m hm'
  let j : Fin m := ⟨i,hi'⟩
  let u := a.plus3.val
  have hl (s : Bank) (n : ℕ) (hs : Capped s n) :
      Capped (times i f s) (u^[s i+1] n) ∧
        ∃ t, n+t+1 ≤ u^[s i+1] n ∧ Through b j t s (times i f s) := by
    generalize e : s i = k
    induction k generalizing s n with
    | zero =>
      rw [times_zero e,Function.iterate_one]
      have hnn : n+3 ≤ u n := by
        change _ ≤ a.val n + 3
        have := a.progress n
        omega
      exact ⟨hs.mono (by omega),2,hnn,Through.finish b hi' e⟩
    | succ k ih =>
      have hp : 0 < s i := by omega
      have hd : Capped (down i s) n := by
        intro l
        by_cases he : l = i
        · subst l; rw [down_same]; exact (Nat.sub_le _ _).trans (hs _)
        rw [down_other he]; exact hs l
      obtain ⟨hc,t,ht,hr⟩ := hb _ _ hd
      obtain ⟨hc',t',ht',hr'⟩ := ih _ (u n)
        (hc.mono (Nat.le_add_right _ 3)) (by rw [hi,down_same,e,Nat.add_sub_cancel])
      rw [Function.iterate_succ_apply,times_succ hi hp]
      refine ⟨hc',t'+1+t+1,?_,Through.more hp hr hr'⟩
      have heu : u n = a.val n + 3 := rfl
      omega
  refine ⟨LoopState Q,inferInstance,loop j b,fun s n hs => ?_⟩
  obtain ⟨hc,t,ht,hr⟩ := hl s n hs
  have hu : id ≤ u := fun k => Nat.le_of_succ_le (a.plus3.progress k)
  have he := Function.monotone_iterate_of_id_le hu (Nat.succ_le_succ (hs i)) n
  exact ⟨hc.mono he,t+1,(by rw [← add_assoc]; exact ht.trans he),hr.enter⟩

end Stability.Unary
