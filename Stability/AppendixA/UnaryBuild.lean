import Stability.AppendixA.UnaryPhases

/-! # A fixed set of reversible phases for the entire family

Only the finite algorithms, hence the fixed choices of registers and
control states, enter the leading constants of the time bound. -/
namespace Stability.Unary
open Logical Counter.Print

theorem Budget.le_left (a b : Budget) (n : ℕ) :
    a.val n ≤ (a.cat b).val n := Nat.le_of_succ_le (b.progress _)

theorem Budget.le_right (a b : Budget) (n : ℕ) :
    b.val n ≤ (a.cat b).val n := b.strict.monotone (Nat.le_of_succ_le (a.progress n))

theorem cover (a b c d : Budget) :
    ∃ v : Budget, ∀ n, a.val n ≤ v.val n ∧ b.val n ≤ v.val n ∧
      c.val n ≤ v.val n ∧ d.val n ≤ v.val n := by
  refine ⟨(a.cat b).cat (c.cat d),fun n => ?_⟩
  have h := (a.cat b).le_left (c.cat d) n
  have h' := (a.cat b).le_right (c.cat d) n
  exact ⟨(a.le_left _ _).trans h,(a.le_right _ _).trans h,
    (c.le_left _ _).trans h',(c.le_right _ _).trans h'⟩

theorem envelope {p : Printer} (hp : Primrec₂ p) (a b c d : Budget) :
    ∃ w : Budget, (∀ j n, (p j n).length ≤ w.cost j n) ∧
      ∀ j n x, x ≤ capacity p j n →
        x ≤ Padding.clock w.cost j n ∧
        a.val x ≤ Padding.clock w.cost j n ∧ b.val x ≤ Padding.clock w.cost j n ∧
        c.val x ≤ Padding.clock w.cost j n ∧ d.val x ≤ Padding.clock w.cost j n := by
  obtain ⟨u,hu⟩ := majorant (capacity_pr hp)
  obtain ⟨v,hv⟩ := cover a b c d
  let w := u.cat v
  have hw (j n : ℕ) := (u.le_left v (j+n)).trans (w.cost_ge j n)
  refine ⟨w,fun j n => ?_,fun j n x hx => ?_⟩
  · exact (Nat.le_add_right _ _).trans ((hu j n).trans (hw j n))
  have h := (v.strict.monotone (hx.trans (hu j n))).trans
    ((w.cost_ge j n).trans (Padding.cost_le w.cost j n n le_rfl))
  obtain ⟨ha,hb,hc,hd⟩ := hv x
  exact ⟨(Nat.le_of_succ_le (v.progress x)).trans h,ha.trans h,hb.trans h,hc.trans h,hd.trans h⟩

theorem build {p : Printer} (hp : Primrec₂ p) (hmatrix : Aligned p) :
    ∃ (m K : ℕ) (c : Padding.Cost), Primrec₂ c ∧ (∀ j n, (p j n).length ≤ c j n) ∧
      ∃ (A B C H : Type) (_ : Fintype A) (_ : Fintype B) (_ : Fintype C) (_ : Fintype H)
        (a : Device m A H) (b : Device m B H) (d : Device m C H), Ready a b d K p c := by
  obtain ⟨L₁,α,h₁⟩ := partial_algorithm (mark_pr hp)
  obtain ⟨L₂,β,h₂⟩ := read_pair
  obtain ⟨L₃,γ,h₃⟩ := partial_algorithm (dispatch_pr hp Ordered.forward_pr)
  obtain ⟨L₄,δ,h₄⟩ := partial_algorithm (dispatch_pr hp Ordered.inverse_pr)
  obtain ⟨w,hw,hbound⟩ := envelope hp α β γ δ
  obtain ⟨L,K,h⟩ := w.padded.printable 2 (by decide)
  let m := L₁+L₂+L₃+L₄+L+1
  obtain ⟨P,hP,z,hz⟩ := h (m+1) (by omega)
  obtain ⟨Q₁,hQ₁,u,hu⟩ := h₁ m (by omega)
  obtain ⟨Q,hQ,r,hr⟩ := h₂ (m+1) (by omega)
  obtain ⟨Q₂,hQ₂,v,hv⟩ := second_display (m := m) (by omega) (a := β) (u := r) hr w hz
  obtain ⟨Q₃,hQ₃,t,ht⟩ := h₃ m (by omega)
  obtain ⟨Q₄,hQ₄,s,hs⟩ := h₄ m (by omega)
  let H := (Tag m Q₁ ⊕ Tag m Q₂) ⊕ (Tag m Q₃ ⊕ Tag m Q₄)
  let l₁ : Tag m Q₁ ↪ H := ⟨fun x => .inl (.inl x),by intro x y h; cases h; rfl⟩
  let l₂ : Tag m Q₂ ↪ H := ⟨fun x => .inl (.inr x),by intro x y h; cases h; rfl⟩
  let l₃ : Tag m Q₃ ↪ H := ⟨fun x => .inr (.inl x),by intro x y h; cases h; rfl⟩
  let l₄ : Tag m Q₄ ↪ H := ⟨fun x => .inr (.inr x),by intro x y h; cases h; rfl⟩
  obtain ⟨A,hA,a,ha,ha'⟩ := clean u l₁
  obtain ⟨B,hB,b,hb,_⟩ := clean v l₂
  obtain ⟨C,hC,d,hd⟩ := replace t s l₃ l₄
  let D := 6*(m+2)+K+8
  refine ⟨m,4*D+80,w.cost,w.cost_pr,hw,A,B,C,H,hA,hB,hC,inferInstance,a,b,d,?_,?_⟩
  · intro x k z h
    obtain ⟨i,l,he⟩ := ha' x k z h
    obtain ⟨y,hy⟩ := hu.1 x i l he
    obtain ⟨q,hq,_⟩ := Option.map_eq_some_iff.mp hy
    exact ⟨q,hq⟩
  intro j n x y hxy
  obtain ⟨hx,hy,hi⟩ := labels_bound hmatrix hxy
  obtain ⟨hx',hα,hβ,hγ,_⟩ := hbound _ _ _ hx
  obtain ⟨hy',_,_,_,hδ⟩ := hbound _ _ _ hy
  have hf := (dispatch_at _ _ j n x y).mpr hxy
  have hmark : mark p (label j n x) = some j := by rw [mark,hf,Option.map_some,index_label]
  obtain ⟨i,hix,ei⟩ := hu.2 _ _ hmark
  obtain ⟨k,hkx,ek⟩ := hv _ j n x rfl hβ
  obtain ⟨l,hlx,el⟩ := ht.2 _ _ hf
  obtain ⟨q,hqy,eq⟩ := hs.2 _ _ hi
  refine ⟨hx',hy',_,_,_,?_,ha _ _ _ ei,hb _ _ _ ek,hd _ _ _ _ el eq⟩
  have := Padding.clock_large w.cost j n
  change k ≤ D*(Padding.clock w.cost j n+1) at hkx
  rw [add_mul,mul_assoc]
  omega

end Stability.Unary
