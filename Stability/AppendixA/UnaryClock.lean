import Stability.AppendixA.UnaryClockCopy

/-! # Computing the time bound in linear time

The loop counter and its scratch register are cleared on exit. Charging
in proportion to the increase of the displayed value makes the inner
bounds telescope even under nested iteration. -/
namespace Stability.Unary
open Logical Logical.Algorithm Counter Function

namespace Budget

def Clear (B : ℕ) (s : Bank) := ∀ i ≥ B, s i = 0

def Prints {Q : Type} {m : ℕ} (a : Budget) (B K : ℕ) (u : Algo Q m) :=
  ∀ s, Clear B s → ∀ x, ∃ t, t + K*x ≤ K*a.val x ∧
    u.Runs t (store m (update s 0 x)) (store m (update s 0 (a.val x)))

variable {Q : Type} {m B K : ℕ} {a : Budget} {u : Algo Q m}

theorem grows (a : Budget) (n x : ℕ) : x+n ≤ a.val^[n] x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    exact (Nat.succ_le_succ ih).trans (a.progress _)

theorem Prints.through (h : Prints a (B+1) K u) (hB : 0 < B) (hm : B < m)
    {s : Bank} (hs : Clear B s) (n x : ℕ) :
    ∃ t, t + K*x ≤ K*(a.val^[n] x)+2*n+2 ∧
      Through u ⟨B,hm⟩ t (update (update s B n) 0 x) (update s 0 (a.val^[n] x)) := by
  induction n generalizing x with
  | zero =>
    have e : update s B 0 = s := by rw [← hs B le_rfl,update_eq_self]
    rw [e,iterate_zero_apply]
    exact ⟨2,by omega,Through.finish u hm (by simp [hB.ne',hs B le_rfl])⟩
  | succ n ih =>
    have ht : Clear (B+1) (update s B n) := by
      intro j hj
      rw [update_of_ne (by omega),hs j (by omega)]
    obtain ⟨t,hk,hr⟩ := h _ ht x
    obtain ⟨v,hv,hr'⟩ := ih (a.val x)
    have e : down B (update (update s B (n+1)) 0 x) = update (update s B n) 0 x := by
      funext j
      by_cases hj : j = B
      · subst j; simp [down_same,hB.ne']
      rw [down_other hj]
      by_cases h0 : j = 0 <;> simp [h0,hj]
    rw [← e] at hr
    rw [iterate_succ_apply]
    exact ⟨v+1+t+1,by omega,Through.more (by simp [hB.ne']) hr hr'⟩

theorem Prints.iter [Fintype Q] (h : Prints a (B+1) K u) (hB : 0 < B) (hm : B+1 < m) :
    ∃ (R : Type) (_ : Fintype R) (v : Algo R m), Prints a.iter B (K+20) v := by
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨B,by omega⟩
  let k : Fin m := ⟨B+1,hm⟩
  let v := ((clone i j k).seq (addOne j)).seq (loop j u)
  refine ⟨_,?_,v,?_⟩
  · infer_instance
  intro s hs x
  have ht : update s 0 x B = 0 := by simp [hB.ne',hs B le_rfl]
  have ht' : update s 0 x (B+1) = 0 := by simp [hs (B+1) (by omega)]
  have hc := clone_run i.isLt j.isLt k.isLt hB.ne (by simp [i,k]) (by simp [j,k])
    (update s 0 x) ht ht'
  have hc' := hc.seq (addOne_run j.isLt _)
  have he : bump B (update (update s 0 x) B x) = update (update s B (x+1)) 0 x := by
    funext z
    by_cases hz : z = B
    · subst z; simp [bump_same,hB.ne']
    rw [bump_other hz,update_of_ne hz]
    by_cases h0 : z = 0 <;> simp [h0,hz]
  change ((clone i j k).seq (addOne j)).Runs (1+1+(8*(update s 0 x 0)+7))
    (store m (update s 0 x))
    (store m (bump B (update (update s 0 x) B (update s 0 x 0)))) at hc'
  rw [update_self,he] at hc'
  obtain ⟨t,hk,hr⟩ := h.through hB j.isLt hs (x+1) x
  refine ⟨_,?_,hc'.seq hr.enter⟩
  rw [val,add_mul,add_mul]
  have := a.grows (x+1) x
  omega

theorem printable (a : Budget) (B : ℕ) (hB : 0 < B) :
    ∃ L K : ℕ, ∀ m ≥ L, ∃ (Q : Type) (_ : Fintype Q) (u : Algo Q m), Prints a B K u := by
  induction a generalizing B with
  | tick =>
    refine ⟨1,1,fun m hm => ⟨Bool,inferInstance,addOne ⟨0,hm⟩,fun s _ x =>
      ⟨1,by rw [val];omega,?_⟩⟩⟩
    have he : bump 0 (update s 0 x) = update s 0 (x+1) := by simp [bump]
    simpa only [he,val] using addOne_run (show 0 < m from hm) (update s 0 x)
  | cat a b ha hb =>
    obtain ⟨L,K,hu⟩ := ha B hB
    obtain ⟨L',K',hv⟩ := hb B hB
    refine ⟨max L L',K+K'+1,fun m hm => ?_⟩
    obtain ⟨Q,hQ,u,h⟩ := hu m (max_le_iff.mp hm).1
    obtain ⟨R,hR,v,h'⟩ := hv m (max_le_iff.mp hm).2
    refine ⟨Q ⊕ R,inferInstance,u.seq v,fun s hs x => ?_⟩
    obtain ⟨t,ht,hr⟩ := h s hs x
    obtain ⟨t',ht',hr'⟩ := h' s hs (a.val x)
    refine ⟨_,?_,hr.seq hr'⟩
    have h₁ := a.progress x
    have h₂ := b.progress (a.val x)
    simp only [val,add_mul,one_mul]
    have := Nat.mul_le_mul_left K' (Nat.le_of_succ_le h₁)
    have := Nat.mul_le_mul_left K (Nat.le_of_succ_le h₂)
    omega
  | iter a ih =>
    obtain ⟨L,K,hu⟩ := ih (B+1) (by omega)
    refine ⟨max L (B+2),K+20,fun m hm => ?_⟩
    obtain ⟨Q,hQ,u,h⟩ := hu m (max_le_iff.mp hm).1
    exact h.iter hB (max_le_iff.mp hm).2

theorem primrec (a : Budget) : Primrec a.val := by
  induction a with
  | tick => exact Primrec.succ
  | cat a b ha hb => exact hb.comp ha
  | iter a ha =>
    exact Primrec.nat_iterate (h := fun _ : ℕ => a.val)
      Primrec.succ .id (ha.comp .snd)

end Budget
end Stability.Unary
