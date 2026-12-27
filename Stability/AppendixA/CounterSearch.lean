import Stability.AppendixA.CounterPrimitive

/-! # Unbounded search from a fixed one-counter program

For any fixed primitive recursive checker a single program works for
every input, which is loaded into register zero. Search starts at
register one and uses register two for the Boolean test.
-/
namespace Stability.Counter

variable {p : Source} {x y : ℕ × ℕ} {r : ℕ → ℕ → Bool}

theorem Stops.iff_iter (p : Source) (x : ℕ × ℕ) (m : ℕ) :
    Stops p x ↔ Stops p ((step p)^[m] x) := by
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n,?_⟩
    rw [← Function.iterate_add_apply,add_comm,Function.iterate_add_apply,
      Function.iterate_fixed (halted _ hn)]
    exact hn
  · rintro ⟨n,hn⟩
    exact ⟨n+m,by rwa [Function.iterate_add_apply]⟩

theorem Leads.stops (h : Leads p x y) : Stops p x ↔ Stops p y := by
  obtain ⟨n,_,rfl⟩ := h
  exact Stops.iff_iter _ _ _

theorem Leads.less (h : Leads p x y) (hy : y.1 < p.length) {n : ℕ}
    (hx : p.length ≤ ((step p)^[n] x).1) :
    ∃ m, m < n ∧ p.length ≤ ((step p)^[m] y).1 := by
  obtain ⟨k,hk,rfl⟩ := h
  by_cases e : n ≤ k
  · rw [← Nat.sub_add_cancel e,Function.iterate_add_apply,
      Function.iterate_fixed (halted _ hx)] at hy
    exact (hy.not_ge hx).elim
  exact ⟨n-k,by omega,by rwa [← Function.iterate_add_apply,Nat.sub_add_cancel (by omega)]⟩

def Search (r : ℕ → ℕ → Bool) (p : Source) :=
  0 < p.length ∧ ∀ (s : Bank) c, registers s c → ∃ (t : Bank) (d : ℕ), registers t d ∧
    t 0 = s 0 ∧ t 1 = s 1 + 1 ∧
    Leads p (0,c) (if r (s 0) (s 1) then p.length else 0,d)

theorem emit_search (hr : Primrec₂ r) : ∃ p, Search r p := by
  let f : Vec 2 → ℕ := fun v => bif r v.head v.tail.head then 1 else 0
  have hf : Primrec f :=
    Primrec.cond (hr.comp .vector_head (Primrec.vector_head.comp .vector_tail))
      (.const 1) (.const 0)
  obtain ⟨F,hF,hFj,hFk⟩ := computes_prim hf 3 2 Fin.val (by decide) (fun i => by omega)
  have hv (s : Bank) : F s 2 = (bif r (s 0) (s 1) then 1 else 0) := by
    rw [hFj]
    simp only [f,inputs,List.Vector.head_ofFn,List.Vector.tail_ofFn]
    rfl
  obtain ⟨w,hw,H⟩ := hF.next ((reg_inc 1).next (reg_dec 2))
  obtain ⟨l,hl,L⟩ := H 0 w 0
  refine ⟨l,by rw [hl];exact hw,fun s c hc => ?_⟩
  obtain ⟨d,hd,hd'⟩ := L l (fun j v h => by rwa [zero_add]) s c hc
  refine ⟨_,d,hd,?_,?_,?_⟩
  · exact (down_other (by decide : 0 ≠ 2) _).trans
      ((bump_other (by decide : 0 ≠ 1) _).trans (hFk s 0 (by decide) (by decide)))
  · exact (down_other (by decide : 1 ≠ 2) _).trans
      ((bump_same 1 _).trans (congrArg (·+1) (hFk s 1 (by decide) (by decide))))
  simp only [dec,bump_other (by decide : 2 ≠ 1),hv] at hd'
  cases h : r (s 0) (s 1) <;> simpa [h,hl] using hd'

theorem Search.complete (hp : Search r p) {s : Bank} {c k : ℕ} (hc : registers s c)
    (h : r (s 0) (s 1 + k) = true) : Stops p (0,c) := by
  induction k generalizing s c with
  | zero =>
    obtain ⟨t,d,_,_,_,ht⟩ := hp.2 s c hc
    rw [add_zero] at h
    rw [ite_eq_left h] at ht
    exact ht.stops.mpr ⟨0,le_rfl⟩
  | succ k ih =>
    obtain ⟨t,d,hd,h0,h1,ht⟩ := hp.2 s c hc
    by_cases e : r (s 0) (s 1) = true
    · rw [ite_eq_left e] at ht
      exact ht.stops.mpr ⟨0,le_rfl⟩
    rw [ite_eq_right e] at ht
    exact ht.stops.mpr (ih hd (by rw [h0,h1,show s 1 + 1 + k = s 1 + k.succ by omega];exact h))

theorem Search.sound (hp : Search r p) {s : Bank} {c : ℕ} (hc : registers s c)
    (h : Stops p (0,c)) : ∃ k, r (s 0) k = true := by
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strong_induction_on generalizing s c with
  | h n ih =>
    by_cases e : r (s 0) (s 1) = true
    · exact ⟨_,e⟩
    obtain ⟨t,d,hd,h0,_,ht⟩ := hp.2 s c hc
    rw [ite_eq_right e] at ht
    obtain ⟨m,hm,hm'⟩ := ht.less hp.1 hn
    rw [← h0]
    exact ih m hm hd hm'

theorem Search.iff (hp : Search r p) (x : ℕ) :
    Stops p (0,2^(2^x)) ↔ ∃ k, r x k = true := by
  refine ⟨fun h => hp.sound (loaded_ok x) h,?_⟩
  rintro ⟨k,hk⟩
  exact hp.complete (k := k) (loaded_ok x) (by simpa [loaded] using hk)

end Stability.Counter
