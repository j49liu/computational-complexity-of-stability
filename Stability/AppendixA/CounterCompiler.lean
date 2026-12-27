import Stability.AppendixA.CounterGrowth

/-! # The finite exchange compiler of Appendix A.1

The prefix argument and the ceiling theorem imply uniform termination
by compactness. The construction is a function of the given program.
It uses the same table on both sides of the halting equivalence.
-/

namespace Stability.Counter
open Exchange

private theorem bounded_time {X : Type} {R : X → X → Prop} {k : ℕ} {x : X}
    (h : ¬Long R k x) : ∃ z, Within R k x z ∧ ∀ y, ¬R z y := by
  induction k generalizing x with
  | zero => exact (h trivial).elim
  | succ k ih =>
    by_cases hx : ∃ y, R x y
    · obtain ⟨y,hy⟩ := hx
      obtain ⟨z,hz,ht⟩ := ih (x := y) fun h' => h ⟨y,hy,h'⟩
      exact ⟨z,.step hy hz,ht⟩
    · exact ⟨x,.refl,fun y hy => hx ⟨y,hy⟩⟩

variable {N : ℕ}

theorem uniform (P : Program N) (hp : Halts P) : Uniform (FinStep (table P)) := by
  have hh := mt (immortal_iff (table P)).mpr (no_immortal P hp)
  push Not at hh
  obtain ⟨k,hk⟩ := hh
  exact ⟨k,fun x => bounded_time (hk x)⟩

theorem halts_iff_uniform (P : Program N) : Halts P ↔ Uniform (FinStep (table P)) := by
  refine ⟨uniform P,?_⟩
  rintro ⟨k,hk⟩
  apply bounded_halts P
  refine ⟨k+1,fun x => ?_⟩
  obtain ⟨z,hz,ht⟩ := hk x
  exact list_bound (deterministic P) (terminal_bound (deterministic P) hz ht)

theorem halts_iff_bounded (P : Program N) : Halts P ↔ Exchange.Bounded (FinStep (table P)) := by
  refine ⟨fun h => ?_,bounded_halts P⟩
  obtain ⟨k,hk⟩ := uniform P h
  refine ⟨k+1,fun x => ?_⟩
  obtain ⟨z,hz,ht⟩ := hk x
  exact list_bound (deterministic P) (terminal_bound (deterministic P) hz ht)

def tags (N : ℕ) : List (Tag N) :=
  [.bad,.exit] ++ (List.finRange N).flatMap (fun i => [.test i,.back i,.more i,.ok i])

theorem tags_all (t : Tag N) : t ∈ tags N := by
  cases t <;> simp [tags]

def instructions (N : ℕ) : List (Inst N) :=
  [.failure,.empty,.singleton,.search] ++
    (List.finRange N).flatMap (fun i =>
      [.enter i,.jump i,.group i,.grow i false,.grow i true,.success i]) ++
    (tags N).flatMap (fun t =>
      .save t :: .restore t :: (List.finRange (width N)).map (.short t))

theorem all (j : Inst N) : j ∈ instructions N := by
  cases j <;> simp [instructions,tags_all]
  next b => cases b <;> simp

def binary (P : Program N) := Exchange.program (table P) (instructions N)

def machine (P : Program N) := Binary.machine (binary P)

theorem infinite_iff (P : Program N) :
    (∃ u, PortWalk.Infinite (machine P).run u) ↔ ¬Halts P :=
  reduction (table P) all (balanced P) (deterministic P) (uniform P) (bounded_halts P)

theorem two_sided_iff (P : Program N) :
    let _ : Fintype (Binary.State (binary P)) := (Binary.finite _).fintype
    (∃ p, PortWalk.TwoSided (machine P).ports.step p) ↔ ¬Halts P :=
  walk (table P) all (balanced P) (deterministic P) (uniform P) (bounded_halts P)

end Stability.Counter

