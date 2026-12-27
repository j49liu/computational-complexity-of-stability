import Stability.AppendixA.WireSuccess

/-! A finite reversible routine with one entry and several exits.
The exit records finite data that subsequent routines may use. -/
namespace Stability.Wire
open Transfer


structure Fan (I A S : Type) where
  Q : Type
  finite : Fintype Q
  edge : Graph Q I A
  start : Q
  stop : S ↪ Q
  first : ∀ ⦃q c⦄, ¬edge q c start
  last : ∀ s, ∀ ⦃c q⦄, ¬edge (stop s) c q
  split : Split edge
  join : Join edge
  silent : ∀ ⦃q c r⦄, edge q c r → c.2 = none

attribute [instance] Fan.finite

variable {I A S T : Type} {x y z : Tape I A} {s t : S} {w a : Trace I A}
  {p : Fan I A S}

def Fan.Exec (p : Fan I A S) (x : Tape I A) (w : Trace I A) (s : S) (y : Tape I A) :=
  Path p.edge p.start x w (p.stop s) y

theorem Fan.Exec.unique (h : p.Exec x w s y) (k : p.Exec x a t z) :
    s = t ∧ w = a ∧ y = z := by
  unfold Exec at h k
  generalize p.start = u at h k
  induction w generalizing x u a with
  | nil =>
    cases h
    generalize he : p.stop t = f at k
    cases k with
    | nil => exact ⟨p.stop.injective he.symm,rfl,rfl⟩
    | cons e _ _ => exact (p.last _ e).elim
  | cons c w ih =>
    cases h with
    | cons e b g =>
      cases k with
      | nil => exact (p.last _ e).elim
      | cons f d k =>
        rcases p.split e f with ⟨rfl,rfl⟩|h
        · obtain rfl := b.det d
          obtain ⟨rfl,rfl,rfl⟩ := ih _ g k
          exact ⟨rfl,rfl,rfl⟩
        exact (h.excludes b d).elim

def Fan.ofBlock (b : Block I A) (h : Silent b) : Fan I A Unit where
  Q := b.Q
  finite := b.finite
  edge := b.edge
  start := b.start
  stop := ⟨fun _ => b.stop,fun _ _ _ => Subsingleton.elim ..⟩
  first := b.first
  last := fun _ => b.last
  split := b.split
  join := b.join
  silent := h

def Fan.reindex (p : Fan I A S) (e : T ≃ S) : Fan I A T where
  Q := p.Q
  finite := p.finite
  edge := p.edge
  start := p.start
  stop := e.toEmbedding.trans p.stop
  first := p.first
  last := fun t => p.last (e t)
  split := p.split
  join := p.join
  silent := p.silent


end Stability.Wire
