import Stability.AppendixA.Table

/-!
# The two finite-run hypotheses in Lemma A.1

Uniform termination bounds the time to a terminal configuration from
every start. The converse input only bounds the number of distinct
reachable configurations. It is used by contraposition. A bound on
the number of configurations by itself does not rule out cycles.
-/

namespace Stability.Exchange

variable {X : Type}

inductive Within (R : X → X → Prop) : ℕ → X → X → Prop
  | refl {x k} : Within R k x x
  | step {x y z k} : R x y → Within R k y z → Within R (k+1) x z

def Uniform (R : X → X → Prop) :=
  ∃ k, ∀ x, ∃ z, Within R k x z ∧ ∀ u, ¬R z u

def Bounded (R : X → X → Prop) :=
  ∃ n, ∀ x, ∃ l : List X, l.length ≤ n ∧ ∀ y, Relation.ReflTransGen R x y → y ∈ l

variable {R : X → X → Prop}

theorem terminal_bound (hd : Deterministic R) {k x z} (h : Within R k x z)
    (ht : ∀ u, ¬R z u) : ¬Long R (k+1) x := by
  induction h with
  | refl =>
    rintro ⟨u,hu,_⟩
    exact ht u hu
  | step e _ ih =>
    rintro ⟨u,hu,hl⟩
    obtain rfl := hd e hu
    exact ih ht hl

theorem list_bound (hd : Deterministic R) {k x} (h : ¬Long R k x) :
    ∃ l : List X, l.length ≤ k ∧ ∀ y, Relation.ReflTransGen R x y → y ∈ l := by
  induction k generalizing x with
  | zero => exact (h trivial).elim
  | succ k ih =>
    by_cases he : ∃ y, R x y
    · obtain ⟨u,hu⟩ := he
      obtain ⟨l,hl,hc⟩ := ih (x := u) (fun h' => h ⟨u,hu,h'⟩)
      refine ⟨x::l,Nat.succ_le_succ hl,fun y hy => ?_⟩
      rcases Relation.ReflTransGen.cases_head hy with rfl | ⟨w,hw,ht⟩
      · simp
      obtain rfl := hd hu hw
      exact List.mem_cons_of_mem _ (hc y ht)
    · refine ⟨[x],by simp,fun y hy => ?_⟩
      rcases Relation.ReflTransGen.cases_head hy with rfl | ⟨w,hw,_⟩
      · simp
      exact (he ⟨_,hw⟩).elim

theorem long_iff (hd : Deterministic R) {P : Prop}
    (hu : P → Uniform R) (hb : Bounded R → P) :
    (∀ k, ∃ x, Long R k x) ↔ ¬P := by
  constructor
  · intro ha hp
    obtain ⟨k,hk⟩ := hu hp
    obtain ⟨x,hx⟩ := ha (k+1)
    obtain ⟨z,hz,ht⟩ := hk x
    exact terminal_bound hd hz ht hx
  · intro hp k
    by_contra! hn
    exact hp (hb ⟨k,fun x => list_bound hd (hn x)⟩)

variable {Q J : Type} [Fintype Q] [Fintype J] [DecidableEq Q]
    (M : Table J Q) {js : List J} (all : ∀ j, j ∈ js)
    (len : ∀ j, Balanced (M j)) (det : Deterministic (FinStep M))

include all len det in
theorem reduction {P : Prop} (hu : P → Uniform (FinStep M)) (hb : Bounded (FinStep M) → P) :
    (∃ u, PortWalk.Infinite (Binary.machine (program M js)).run u) ↔ ¬P :=
  (binary_iff M all len det).trans (long_iff det hu hb)

include all len det in
theorem walk {P : Prop} (hu : P → Uniform (FinStep M)) (hb : Bounded (FinStep M) → P) :
    let _ : Fintype (Binary.State (program M js)) := (Binary.finite _).fintype
    (∃ p, PortWalk.TwoSided (Binary.machine (program M js)).ports.step p) ↔ ¬P := by
  intro h
  exact (PortWalk.Tape.Machine.immortal_iff_twoSided _).symm.trans (reduction M all len det hu hb)

end Stability.Exchange
