import Stability.AppendixA.History

/-!
# Reversible copying

The first loop reverses one word onto a marked scratch stack. The second
loop restores the source and builds the destination. The bottom symbol and
the marker have the same code and occur on different stacks.
-/

namespace Stability.Logical

open Slot Cmd

def word {A : Type} (l : List A) : List (Option A) := l.map some ++ [none]

namespace Copy

variable {I A H : Type}

inductive State (A : Type)
  | start | scan | hold (a : A) | bottom | write | send (a : A) | restore (a : A) | done
  deriving Fintype

open State

variable (b : Bool) (i : I)

inductive Edge : Graph (State A) (Slot I) (Option A) H
  | mark : Edge start (push temp none) scan
  | take (a : A) : Edge scan (pop (bank b i) (some a)) (hold a)
  | stash (a : A) : Edge (hold a) (push temp (some a)) scan
  | turn : Edge scan (pop (bank b i) none) bottom
  | base : Edge bottom (push (bank b i) none) write
  | read (a : A) : Edge write (pop temp (some a)) (send a)
  | copy (a : A) : Edge (send a) (push (bank (!b) i) (some a)) (restore a)
  | putBack (a : A) : Edge (restore a) (push (bank b i) (some a)) write
  | leave : Edge write (pop temp none) done

private theorem branch : Local (Edge (A := A) (H := H) b i) := by
  intro q c r d s h k
  cases h <;> cases k <;> try exact .inl ⟨rfl,rfl⟩
  all_goals try (right; apply Split.data; simp; done)
  all_goals
    rename_i a a'
    by_cases he : a = a'
    · subst a'; exact .inl ⟨rfl,rfl⟩
    · exact .inr (.data _ (by simp [he]))

private theorem merge : Local (Rev (Edge (A := A) (H := H) b i)) := by
  intro q c r d s h k
  unfold Rev at h k
  generalize hc : back c = c' at h
  generalize hd : back d = d' at k
  replace hc := congrArg back hc
  replace hd := congrArg back hd
  simp only [back_back] at hc hd
  subst c; subst d
  cases h <;> cases k <;> try exact .inl ⟨rfl,rfl⟩
  all_goals try (right; apply Split.data; simp; done)
  all_goals
    rename_i a a'
    by_cases he : a = a'
    · subst a'; exact .inl ⟨rfl,rfl⟩
    · exact .inr (.data _ (by simp [he]))

def block : Block (State A) (Slot I) (Option A) H where
  edge := Edge b i
  start := start
  stop := done
  first := by intro q c h; cases h
  last := by intro c q h; cases h
  branch := branch b i
  merge := merge b i

variable [DecidableEq I] (x y : I → List (Option A)) (t : List (Option A)) (l : List H)

private def view (u v s : List (Option A)) : Mem (Slot I) (Option A) H :=
  (pack b (Function.update x i u) (Function.update y i v) s,l)

private theorem source (a : Option A) (u v s : List (Option A)) :
    Acts (push (bank b i) a) (view b i x y l u v s) (view b i x y l (a::u) v s) := by
  simp only [view, Acts, Prod.mk.injEq, and_true, ← Algorithm.pack_put]
  simp [put]

private theorem target (a : Option A) (u v s : List (Option A)) :
    Acts (push (bank (!b) i) a) (view b i x y l u v s) (view b i x y l u (a::v) s) := by
  simpa only [view,pack_flip] using source (!b) i y x l a v u s

private theorem scratch (a : Option A) (u v s : List (Option A)) :
    Acts (push temp a) (view b i x y l u v s) (view b i x y l u v (a::s)) := by
  simp only [Acts,view,Prod.mk.injEq,and_true]
  funext j
  cases j <;> simp [put,pack]

private theorem write_run (r : List A) (u v : List (Option A)) :
    Run (Edge b i) (3*r.length+1) write (view b i x y l u v (word r ++ t))
      done (view b i x y l (r.reverse.map some ++ u) (r.reverse.map some ++ v) t) := by
  induction r generalizing u v with
  | nil => exact .single .leave (scratch b i x y l none u v t)
  | cons a r ih =>
    rw [List.length_cons, show 3*(r.length+1)+1 = 3*r.length+1+1+1+1 by omega]
    simp only [List.reverse_cons,List.map_append,List.map_singleton,List.append_assoc,
      List.singleton_append]
    exact .cons (.read a) (scratch b i x y l (some a) u v (word r ++ t))
      (.cons (.copy a) (target b i x y l (some a) u v (word r ++ t))
        (.cons (.putBack a) (source b i x y l (some a) u (some a::v) (word r ++ t)) (ih _ _)))

private theorem scan_run (r s : List A) (v : List (Option A)) :
    Run (Edge b i) (2*r.length+2) scan (view b i x y l (word r) v (word s ++ t))
      write (view b i x y l [none] v (word (r.reverse ++ s) ++ t)) := by
  induction r generalizing s with
  | nil =>
    exact .cons .turn (source b i x y l none [] v (word s ++ t))
      (.single .base (source b i x y l none [] v (word s ++ t)))
  | cons a r ih =>
    rw [List.length_cons,show 2*(r.length+1)+2 = 2*r.length+2+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons (.take a) (source b i x y l (some a) (word r) v (word s ++ t))
      (.cons (.stash a) (scratch b i x y l (some a) (word r) v (word s ++ t)) (ih (a::s)))

theorem execute {r : List A} (src : x i = word r) (dst : y i = [none]) :
    (block b i).Executes (5*r.length+4) (pack b x y t,l)
      (pack b x (Function.update y i (word r)) t,l) := by
  have h := (Run.cons Edge.mark (scratch b i x y l none (word r) [none] t)
    (scan_run b i x y t l r [] [none])).append
      (write_run b i x y t l (r.reverse ++ []) [none] [none])
  rw [show 5*r.length+4 = 3*r.length+1+(2*r.length+2+1) by omega]
  have hx : Function.update x i (word r) = x := by rw [← src,Function.update_eq_self]
  have hy : Function.update y i [none] = y := by rw [← dst,Function.update_eq_self]
  simpa only [Block.Executes,block,List.append_nil,List.length_reverse,List.reverse_reverse,
    view,show r.map some ++ [none] = word r from rfl,hx,hy] using h

end Copy
end Stability.Logical
