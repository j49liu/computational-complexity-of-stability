import Stability.AppendixA.WindowPR
import Stability.AppendixA.UnaryInterpreter

/-! # A common interpreter and clock for packed windows and logical records

The window converter and the three logical phases share the register count,
the history alphabet and the clock. The clock covers conversion of every
packed word obtained from a label below the table's capacity. -/

noncomputable section
namespace Stability.WindowCode
open Unary Counter.Print PortWalk PortWalk.Tape Rates.Universal

structure System where
  m : ℕ
  K : ℕ
  p : Printer
  hp : Primrec₂ p
  ordered : ∀ j n, ∃ N : ℕ, 0 < N ∧ ∃ M : Machine (Fin N), p j n = matrix M ∧
    ((∃ x, Infinite M.run x) ↔ ¬U j n) ∧
    ((∃ u, Infinite (Ordered.ports M).step u) ↔ ¬U j n) ∧
    ((∃ u, TwoSided (Ordered.ports M).step u) ↔ ¬U j n)
  c : Padding.Cost
  hc : Primrec₂ c
  printed : ∀ j n, (p j n).length ≤ c j n
  A : Type
  B : Type
  C : Type
  D : Type
  H : Type
  [finiteA : Fintype A]
  [finiteB : Fintype B]
  [finiteC : Fintype C]
  [finiteD : Fintype D]
  [finiteH : Fintype H]
  a : Device m A H
  b : Device m B H
  d : Device m C H
  e : Device m D H
  ready : Ready a b d K p c
  convert : ∀ x, ∃ t, e.Executes t (start m H x) (start m H (expand x))
  bounded : ∀ j n y, y ≤ capacity p j n →
    compress y ≤ Padding.clock c j n ∧
      ∃ t ≤ K*(Padding.clock c j n+1),
        e.Executes t (start m H (compress y)) (start m H (expand (compress y)))

attribute [instance] System.finiteA System.finiteB System.finiteC System.finiteD System.finiteH

theorem System.convert_label (s : System) {j n : ℕ} {z : Ordered.Data}
    (hd : -1 ≤ z.2.1 ∧ z.2.1 ≤ 1) (h : label j n z ≤ capacity s.p j n) :
    packed j n z ≤ Padding.clock s.c j n ∧
      ∃ t ≤ s.K*(Padding.clock s.c j n+1),
        s.e.Executes t (start s.m s.H (packed j n z)) (start s.m s.H (label j n z)) := by
  simpa only [compress_label,expand_packed hd] using s.bounded j n _ h

theorem System.aligned (s : System) : Aligned s.p := by
  intro j n
  obtain ⟨N,_,M,hm,_⟩ := s.ordered j n
  exact ⟨N,M,hm⟩

theorem System.interpreter (s : System) :
    Interpreter s.a s.b s.d (space s.m s.K) s.c := by
  refine ⟨first_idle _ _ _,second_idle _ _ _,Padding.clock_strict _,Padding.clock_large _,?_,?_,?_⟩
  · intro x t z hx
    obtain ⟨j,n,u,v,rfl,rfl,hf,hv,hb⟩ := s.ready.complete hx
    refine ⟨j,n,u,v,rfl,rfl,hv,hb.trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..)),?_⟩
    exact fun _ _ _ hw => (s.ready.prefix hf hw).2
  · intro X hX
    obtain ⟨N,_,M,hm,_,hi,_⟩ := s.ordered (X 0).1 (X 0).2.1
    obtain ⟨hk,hrun⟩ := s.ready.forward hm X rfl rfl hX
    exact ⟨hk,hi.mp hrun⟩
  · intro j n hn
    obtain ⟨N,_,M,hm,_,_,hi⟩ := s.ordered j n
    obtain ⟨_,X,_,hX⟩ := hi.mpr hn
    refine ⟨fun r => boundary j n M (X r),fun r => ⟨rfl,rfl,?_⟩⟩
    obtain ⟨t,hb,hs⟩ := s.ready.replay hm (hX r)
    exact ⟨t,hb.trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..)),hs⟩

/-- Charge both algorithms and the cost of moving their unary words. -/
private def ticks (u v : Budget) (x : ℕ) : ℕ :=
  4*(u.val x+v.val (expand x))+5*(x+1)+15*(expand x+1)+7

private theorem converter_budget (u v : Budget) :
    ∃ w : Budget, ∀ y, ticks u v (compress y) ≤ w.val y := by
  have ht : Primrec (ticks u v) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (.const 4) (Primrec.nat_add.comp u.primrec (v.primrec.comp expand_pr)))
      (Primrec.nat_mul.comp (.const 5) Primrec.succ))
      (Primrec.nat_mul.comp (.const 15) (Primrec.succ.comp expand_pr))) (.const 7)
  obtain ⟨w,hw⟩ := majorant (f := fun y _ => ticks u v (compress y))
    ((ht.comp compress_pr).comp .fst)
  exact ⟨w,fun y => hw y 0⟩

private theorem converter {m : ℕ} {Q R H : Type} [Fintype Q] [Fintype R]
    {u v : Budget} {f : Algo Q (m+1)} {g : Algo R (m+1)}
    (hf : Accepts (fun x => some (expand x)) u f)
    (hg : Accepts (fun y => some (compress y)) v g)
    (i : Tag m Q ↪ H) (j : Tag m R ↪ H) :
    ∃ (D : Type) (_ : Fintype D) (e : Device m D H),
      ∀ x, ∃ t ≤ ticks u v x, e.Executes t (start m H x) (start m H (expand x)) := by
  obtain ⟨D,hD,e,he⟩ := Unary.replace f g i j
  refine ⟨D,hD,e,fun x => ?_⟩
  obtain ⟨k,hk,ek⟩ := hf.2 x (expand x) rfl
  obtain ⟨l,hl,el⟩ := hg.2 (expand x) x (congrArg some (compress_expand x))
  refine ⟨_,?_,he _ _ _ _ ek el⟩
  unfold ticks
  omega

theorem system : Nonempty System := by
  obtain ⟨p,hp,htab⟩ := Ordered.ordered_compiler
  have hmatrix : Aligned p := by
    intro j n
    obtain ⟨N,_,M,hm,_⟩ := htab j n
    exact ⟨N,M,hm⟩
  obtain ⟨L₁,α,h₁⟩ := partial_algorithm (mark_pr hp)
  obtain ⟨L₂,β,h₂⟩ := read_pair
  obtain ⟨L₃,γ,h₃⟩ := partial_algorithm (dispatch_pr hp Ordered.forward_pr)
  obtain ⟨L₄,δ,h₄⟩ := partial_algorithm (dispatch_pr hp Ordered.inverse_pr)
  obtain ⟨L₅,φ,h₅⟩ := partial_algorithm (Primrec.option_some.comp expand_pr)
  obtain ⟨L₆,ψ,h₆⟩ := partial_algorithm (Primrec.option_some.comp compress_pr)
  obtain ⟨r₀,hcost⟩ := converter_budget φ ψ
  obtain ⟨w,hw,hbound⟩ := envelope hp (α.cat r₀) β γ δ
  obtain ⟨L,K,h⟩ := w.padded.printable 2 (by decide)
  let m := L₁+L₂+L₃+L₄+L₅+L₆+L+1
  obtain ⟨P,hP,z,hz⟩ := h (m+1) (by omega)
  obtain ⟨Q₁,hQ₁,u,hu⟩ := h₁ m (by omega)
  obtain ⟨Q,hQ,r,hr⟩ := h₂ (m+1) (by omega)
  obtain ⟨Q₂,hQ₂,v,hv⟩ := second_display (m := m) (by omega) (a := β) (u := r) hr w hz
  obtain ⟨Q₃,hQ₃,t,ht⟩ := h₃ m (by omega)
  obtain ⟨Q₄,hQ₄,s,hs⟩ := h₄ m (by omega)
  obtain ⟨Q₅,hQ₅,f,hf⟩ := h₅ m (by omega)
  obtain ⟨Q₆,hQ₆,g,hg⟩ := h₆ m (by omega)
  let H := ((Tag m Q₁ ⊕ Tag m Q₂) ⊕ (Tag m Q₃ ⊕ Tag m Q₄)) ⊕ (Tag m Q₅ ⊕ Tag m Q₆)
  let l₁ : Tag m Q₁ ↪ H := ⟨fun x => .inl (.inl (.inl x)),by intro x y h; cases h; rfl⟩
  let l₂ : Tag m Q₂ ↪ H := ⟨fun x => .inl (.inl (.inr x)),by intro x y h; cases h; rfl⟩
  let l₃ : Tag m Q₃ ↪ H := ⟨fun x => .inl (.inr (.inl x)),by intro x y h; cases h; rfl⟩
  let l₄ : Tag m Q₄ ↪ H := ⟨fun x => .inl (.inr (.inr x)),by intro x y h; cases h; rfl⟩
  let l₅ : Tag m Q₅ ↪ H := ⟨fun x => .inr (.inl x),by intro x y h; cases h; rfl⟩
  let l₆ : Tag m Q₆ ↪ H := ⟨fun x => .inr (.inr x),by intro x y h; cases h; rfl⟩
  obtain ⟨A,hA,a,ha,ha'⟩ := clean u l₁
  obtain ⟨B,hB,b,hb,_⟩ := clean v l₂
  obtain ⟨C,hC,d,hd⟩ := replace t s l₃ l₄
  obtain ⟨D,hD,e,he⟩ := converter hf hg l₅ l₆
  let F := 6*(m+2)+K+8
  refine ⟨⟨m,4*F+80,p,hp,htab,w.cost,w.cost_pr,hw,A,B,C,D,H,
    a,b,d,e,?_,?_,?_⟩⟩
  · constructor
    · intro x k z h
      obtain ⟨i,l,he⟩ := ha' x k z h
      obtain ⟨y,hy⟩ := hu.1 x i l he
      obtain ⟨q,hq,_⟩ := Option.map_eq_some_iff.mp hy
      exact ⟨q,hq⟩
    intro j n x y hxy
    obtain ⟨hx,hy,hi⟩ := labels_bound hmatrix hxy
    obtain ⟨hx',hα',hβ,hγ,_⟩ := hbound _ _ _ hx
    obtain ⟨hy',_,_,_,hδ⟩ := hbound _ _ _ hy
    have hα := (α.le_left r₀ _).trans hα'
    have hf := (dispatch_at _ _ j n x y).mpr hxy
    have hmark : Unary.mark p (label j n x) = some j := by rw [Unary.mark,hf,Option.map_some,index_label]
    obtain ⟨i,hix,ei⟩ := hu.2 _ _ hmark
    obtain ⟨k,hkx,ek⟩ := hv _ j n x rfl hβ
    obtain ⟨l,hlx,el⟩ := ht.2 _ _ hf
    obtain ⟨q,hqy,eq⟩ := hs.2 _ _ hi
    refine ⟨hx',hy',_,_,_,?_,ha _ _ _ ei,hb _ _ _ ek,hd _ _ _ _ el eq⟩
    have := Padding.clock_large w.cost j n
    change k ≤ F*(Padding.clock w.cost j n+1) at hkx
    rw [add_mul,mul_assoc]
    omega
  · intro x
    obtain ⟨t,_,ht⟩ := he x
    exact ⟨t,ht⟩
  · intro j n y hy
    obtain ⟨_,hb,_⟩ := hbound j n y hy
    have hc := (hcost y).trans ((α.le_right r₀ y).trans hb)
    obtain ⟨t,ht,et⟩ := he (compress y)
    refine ⟨?_,t,(ht.trans hc).trans ?_,et⟩
    · unfold ticks at hc
      omega
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega))

end Stability.WindowCode
