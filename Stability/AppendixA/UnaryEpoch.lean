import Stability.AppendixA.UnaryWindow
import Stability.AppendixA.UnaryProgram

/-! # Repeated packed updates with an external moving tape

An epoch here runs the finite logical program between sampling and
patching its three exterior bits. The next input can have arbitrary
indices. The program itself forces equality of the indices. -/
namespace Stability.Unary
open Logical Counter.Print PortWalk PortWalk.Tape

variable {m K : ℕ} {p : Printer} {c : Padding.Cost} {A B C H : Type}
    {a : Device m A H} {b : Device m B H} {d : Device m C H}

abbrev Boundary := ℕ × ℕ × External

def enter (x : Boundary) := label x.1 x.2.1 (sample x.2.2)

def Epoch {Q : Type} (g : Device m Q H) (x y : Boundary) (t : ℕ) :=
  ∃ z : Ordered.Data, g.Executes t (start m H (enter x))
    (start m H (label y.1 y.2.1 z)) ∧ y.2.2 = patch x.2.2 z

theorem start_inj (m : ℕ) (H : Type) : Function.Injective (start m H) := by
  intro x y h
  have he := congrArg (fun s : Memory m H => (s.1 (.bank false 0)).length) h
  simpa [start,initial,pack,data,ports,input,word,unary] using he

theorem Ready.epoch (h : Ready a b d K p c) {x y : Boundary} {t : ℕ}
    (hr : Epoch (program a b d) x y t) :
    x.1 = y.1 ∧ x.2.1 = y.2.1 ∧
    ∃ z, Ordered.forward (p x.1 x.2.1) (sample x.2.2) = some z ∧
      y.2.2 = patch x.2.2 z ∧
      Visits a b d (enter x) (label y.1 y.2.1 z) x.1 (Padding.clock c x.1 x.2.1) t ∧
      t ≤ (2*K+6)*(Padding.clock c x.1 x.2.1+1) := by
  rcases x with ⟨j,n,x⟩
  rcases y with ⟨l,r,y⟩
  obtain ⟨z,he,hy⟩ := hr
  obtain ⟨i,k,u,v,hx,hw,hf,hv,ht⟩ := h.complete he
  have e : ((j,n,sample x) : Job) = (i,k,u) := write_inj hx
  have e' : ((l,r,z) : Job) = (i,k,v) := write_inj (start_inj m H hw)
  obtain ⟨rfl,rfl,rfl⟩ := (Prod.mk.inj e).imp_right Prod.mk.inj
  obtain ⟨rfl,rfl,rfl⟩ := (Prod.mk.inj e').imp_right Prod.mk.inj
  exact ⟨rfl,rfl,_,hf,hy,hv,ht⟩

variable {j n N : ℕ} {M : Machine (Fin N)}

def boundary (j n : ℕ) (M : Machine (Fin N)) (x : Ordered.Cfg N × ℕ) : Boundary :=
  (j,n,external M x)

theorem Ready.replay (h : Ready a b d K p c) (hp : p j n = matrix M)
    {x y : Ordered.Cfg N × ℕ} (hs : (Ordered.ports M).step x = some y) :
    ∃ t ≤ (2*K+6)*(Padding.clock c j n+1),
      Epoch (program a b d) (boundary j n M x) (boundary j n M y) t := by
  rcases x with ⟨x,i⟩
  rcases y with ⟨y,k⟩
  have hf := Ordered.forward_step M hs
  rw [← hp] at hf
  obtain ⟨t,ht,hv⟩ := (h.2 j n _ _ hf).visits
  exact ⟨t,ht,Ordered.code (Ordered.output M y k),hv.executes,(patch_step M hs).symm⟩

theorem Ready.forward (h : Ready a b d K p c) (hp : p j n = matrix M)
    (X : ℕ → Boundary) (h₀ : (X 0).1 = j) (h₁ : (X 0).2.1 = n)
    (hr : ∀ r, ∃ t, Epoch (program a b d) (X r) (X (r+1)) t) :
    (∀ r, (X r).1 = j ∧ (X r).2.1 = n) ∧
      ∃ u, Infinite (Ordered.ports M).step u := by
  have hind (r : ℕ) : (X r).1 = j ∧ (X r).2.1 = n := by
    induction r with
    | zero => exact ⟨h₀,h₁⟩
    | succ r ih =>
      obtain ⟨_,ht⟩ := hr r
      obtain ⟨h₁,h₂,_⟩ := h.epoch ht
      exact ⟨h₁.symm.trans ih.1,h₂.symm.trans ih.2⟩
  have hh (r : ℕ) : ∃ x i y k, (X r).2.2 = external M (x,i) ∧
      (Ordered.ports M).step (x,i) = some (y,k) ∧ (X (r+1)).2.2 = external M (y,k) := by
    obtain ⟨_,ht⟩ := hr r
    obtain ⟨_,_,z,hf,hy,_⟩ := h.epoch ht
    rw [(hind r).1,(hind r).2,hp] at hf
    obtain ⟨x,i,y,k,hx,hs,he⟩ := local_step M hf
    exact ⟨x,i,y,k,hx,hs,hy.trans he⟩
  choose x i y k hx hs hy using hh
  refine ⟨hind,(x 0,i 0),fun r => (x r,i r),rfl,fun r => ?_⟩
  have he := external_inj M (Ordered.valid_arrival M (hs r))
    (Ordered.valid_step M (hs (r+1))) ((hy r).symm.trans (hx (r+1)))
  exact (hs r).trans (congrArg some he)

end Stability.Unary
