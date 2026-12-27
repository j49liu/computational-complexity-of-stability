import Stability.AppendixA.UnaryPartial

/-! # A fixed reversible stack block for a partial injection

Both the forward algorithm and its inverse take the length of a single
unary word as input. Their clocks give one bound on the length and on
every intermediate store along each successful run. -/
namespace Stability.Unary
open Logical

abbrev Device (m : ℕ) (S H : Type) :=
  Block S (Slot (Fin (m+1))) (Option Unit) H

def Realizes {m : ℕ} {S H : Type} (d : Device m S H) (f : ℕ → Option ℕ)
    (φ : Budget) : Prop :=
  (∀ x k z, d.Executes k (start m H x) z → ∃ y, f x = some y) ∧
  ∀ x y, f x = some y → ∀ n, x ≤ n → y ≤ n →
    ∃ t ≤ 40*(φ.val n+1), d.Executes t (start m H x) (start m H y)

variable {m : ℕ} {S H : Type} {d : Device m S H} {f : ℕ → Option ℕ} {φ : Budget}

theorem Realizes.iff (h : Realizes d f φ) (x k : ℕ) (z : Mem (Slot (Fin (m+1))) (Option Unit) H)
    (hr : d.Executes k (start m H x) z) :
    ∃ y, f x = some y ∧ z = start m H y := by
  obtain ⟨y,hy⟩ := h.1 x k z hr
  obtain ⟨_,_,hb⟩ := h.2 x y hy (max x y) (le_max_left ..) (le_max_right ..)
  exact ⟨y,hy,(Run.unique_end d.branch d.last hr hb).2⟩

theorem Realizes.prefix (h : Realizes d f φ) {x y : ℕ} (hxy : f x = some y)
    {n : ℕ} (hx : x ≤ n) (hy : y ≤ n) {t q z}
    (hr : Run d.edge t d.start (start m H x) q z) :
    t ≤ 40*(φ.val n+1) ∧ cells z ≤
      (Fintype.card (Slot (Fin (m+1))) + 40)*(φ.val n+1) := by
  obtain ⟨k,hk,hb⟩ := h.2 x y hxy n hx hy
  have ht := (Run.prefix_le d.branch d.last hb hr).trans hk
  have hs := (start_cells m H x).trans
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ (hx.trans (Nat.le_of_succ_le (φ.progress n)))))
  exact ⟨ht,hr.space.trans (by rw [add_mul]; exact Nat.add_le_add hs ht)⟩

theorem reversible {g : ℕ → Option ℕ} (hf : Primrec f) (hg : Primrec g)
    (hi : ∀ x y, f x = some y → g y = some x) :
    ∃ m : ℕ, ∃ (S H : Type) (_ : Fintype S) (_ : Fintype H) (d : Device m S H)
      (φ : Budget), Realizes d f φ := by
  obtain ⟨B,a,ha⟩ := partial_algorithm hf
  obtain ⟨C,b,hb⟩ := partial_algorithm hg
  let m := max B C
  obtain ⟨Q,hQ,u,hu⟩ := ha m (le_max_left ..)
  obtain ⟨R,hR,v,hv⟩ := hb m (le_max_right ..)
  obtain ⟨S,hS,d,hd,he⟩ := Logical.compiler u v (ports m) (by simp [ports])
  refine ⟨m,S,_,hS,inferInstanceAs (Fintype (LogAlphabet Q R (Fin (m+1)) Unit)),
    d,a.cat b,?_,?_⟩
  · intro x k z hk
    obtain ⟨t,w,hw⟩ := he (input m x) k z hk
    rw [input_store] at hw
    exact hu.1 x t w hw
  intro x y hy n hx hn
  obtain ⟨i,hix,hi'⟩ := hu.2 x y hy
  obtain ⟨j,hjy,hj'⟩ := hv.2 y x (hi x y hy)
  refine ⟨_,?_,hd _ _ _ _ hi' hj'⟩
  have hx' := hix.trans (a.strict.monotone hx)
  have hy' := hjy.trans (b.strict.monotone (hn.trans (Nat.le_of_succ_le (a.progress n))))
  have := a.progress n
  have := b.progress (a.val n)
  rw [time,cost_input,cost_input,Budget.val]
  omega

end Stability.Unary
