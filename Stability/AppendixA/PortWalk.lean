import Mathlib

/-!
# A reversible walk on the ports of a partial function

The outgoing port at each vertex has number zero, even if it is a dummy.
The incoming ports have numbers `1,...,d` in any prescribed order. The
walk turns to the next port, then crosses that edge. It halts on a dummy exit.

If every machine configuration halts, compactness gives a uniform bound.
A direct induction using this bound shows that a walk reaching a vertex
must either stop or finish all the remaining child visits. This replaces
the finite-tree tour argument and works without constructing components.
-/

namespace Stability.PortWalk
variable {V : Type} {f : V → Option V}

/-- A run from a specified start, with no restriction on the initial tape. -/
def Infinite (f : V → Option V) (v : V) : Prop :=
  ∃ x : ℕ → V, x 0 = v ∧ ∀ i, f (x i) = some (x (i+1))

def TwoSided (f : V → Option V) (v : V) : Prop :=
  ∃ x : ℤ → V, x 0 = v ∧ ∀ i, f (x i) = some (x (i+1))

theorem TwoSided.forward {v : V} (h : TwoSided f v) : Infinite f v := by
  obtain ⟨x,hx,h⟩ := h
  exact ⟨fun i => x i,hx,fun i => by simpa using h i⟩

theorem Infinite.next {v : V} (h : Infinite f v) : ∃ w, f v = some w ∧ Infinite f w := by
  obtain ⟨x,rfl,hx⟩ := h
  exact ⟨x 1,hx 0,fun i => x (i+1),rfl,fun i => hx (i+1)⟩

theorem infinite_iff {v w : V} (h : f v = some w) : Infinite f v ↔ Infinite f w := by
  constructor
  · intro hv
    obtain ⟨u,hu,hi⟩ := hv.next
    rwa [Option.some.inj (h.symm.trans hu)]
  · rintro ⟨x,rfl,hx⟩
    refine ⟨fun i => Nat.casesOn i v x,rfl,?_⟩
    rintro (_|i)
    · exact h
    · exact hx i

theorem infinite_of_invariant {P : V → Prop} (step : ∀ v, P v → ∃ w, f v = some w ∧ P w)
    {v : V} (h : P v) : Infinite f v := by
  choose g hg using show ∀ x : Subtype P, ∃ y : Subtype P, f x.val = some y.val from by
    intro x
    obtain ⟨y,hy,hy'⟩ := step x x.property
    exact ⟨⟨y,hy'⟩,hy⟩
  let x (i : ℕ) := g^[i] ⟨v,h⟩
  refine ⟨fun i => (x i).val,rfl,fun i => ?_⟩
  simpa [x,Function.iterate_succ_apply'] using hg (x i)

/-- A run of at least `k` steps. -/
def Admits (f : V → Option V) : ℕ → V → Prop
  | 0, _ => True
  | k+1, v => ∃ w, f v = some w ∧ Admits f k w

theorem infinite_of_admits {v : V} (h : ∀ k, Admits f k v) : Infinite f v := by
  refine infinite_of_invariant (P := fun u => ∀ k, Admits f k u) ?_ h
  intro u hu
  obtain ⟨w,hw,_⟩ := hu 1
  refine ⟨w,hw,fun k => ?_⟩
  obtain ⟨y,hy,hy'⟩ := hu (k+1)
  rwa [Option.some.inj (hw.symm.trans hy)]

section Compact
variable [TopologicalSpace V] [CompactSpace V] [T2Space V]

/-- The set of configurations admitting `k` steps is closed. -/
theorem admits_closed (hf : IsClosed {p : V × V | f p.1 = some p.2}) (k : ℕ) :
    IsClosed {v | Admits f k v} := by
  induction k with
  | zero => simp [Admits]
  | succ k ih =>
    have hc := (hf.inter (ih.preimage continuous_snd)).isCompact.image continuous_fst
    convert hc.isClosed using 1
    ext v
    simp [Admits,Set.mem_image,Prod.exists]

theorem uniform_halt (hf : IsClosed {p : V × V | f p.1 = some p.2})
    (halts : ¬ ∃ v, Infinite f v) : ∃ K, ∀ v, ¬ Admits f K v := by
  let S (k : ℕ) := {v | Admits f k v}
  have hsub (k : ℕ) : S (k+1) ⊆ S k := by
    induction k with
    | zero => exact fun _ _ => trivial
    | succ k ih =>
      rintro v ⟨w,h,h'⟩
      exact ⟨w,h,ih h'⟩
  by_contra! hn
  obtain ⟨v,hv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hsub
    hn (admits_closed hf 0).isCompact (admits_closed hf)
  exact halts ⟨v,infinite_of_admits (Set.mem_iInter.mp hv)⟩

omit [T2Space V] in
/-- A forward run gives a two-sided run, possibly through a different
configuration. Shift the start farther into the past and use compactness
of the configuration space raised to the integer power. -/
theorem twoSided_of_closed_graph (hf : IsClosed {p : V × V | f p.1 = some p.2})
    {v : V} (h : Infinite f v) : ∃ u, TwoSided f u := by
  obtain ⟨x,_,hx⟩ := h
  let S (k : ℕ) : Set (ℤ → V) := {y | ∀ i : ℤ, -(k:ℤ) ≤ i → f (y i) = some (y (i+1))}
  have hsub (k : ℕ) : S (k+1) ⊆ S k :=
    fun _ hk i hi => hk i (by omega)
  have hne (k : ℕ) : (S k).Nonempty := by
    refine ⟨fun i => x (i+k).toNat,fun i hi => ?_⟩
    dsimp only
    rw [show (i+1+(k:ℤ)).toNat = (i+k).toNat + 1 by omega]
    exact hx _
  have hc (k : ℕ) : IsClosed (S k) := by
    have he : S k = ⋂ i : ℤ, ⋂ _ : -(k:ℤ) ≤ i, {y : ℤ → V | f (y i) = some (y (i+1))} := by
      ext y
      simp only [S,Set.mem_ofPred_eq,Set.mem_iInter]
    rw [he]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      hf.preimage ((continuous_apply (A := fun _ : ℤ => V) i).prodMk (continuous_apply (i+1)))
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hsub hne (hc 0).isCompact hc
  exact ⟨_,y,rfl,fun i => (Set.mem_iInter.mp hy (-i).toNat) i (by omega)⟩
end Compact

/-- An ordering of the finitely many incoming edges of each vertex.
`index v` is the position (counting from zero) of `v` among its siblings. -/
structure Ports (f : V → Option V) where
  degree : V → ℕ
  child : V → ℕ → V
  index : V → ℕ
  down : ∀ v i, i < degree v → f (child v i) = some v ∧ index (child v i) = i
  up : ∀ v w, f v = some w → index v < degree w ∧ child w (index v) = v

namespace Ports
variable (P : Ports f)

/-- At the last port, wrap to the outgoing edge. Invalid ports halt. -/
def step (p : V × ℕ) : Option (V × ℕ) :=
  if p.2 < P.degree p.1 then some (P.child p.1 p.2,0)
  else if p.2 = P.degree p.1 then (f p.1).map fun w => (w,P.index p.1 + 1)
  else none

/-- Cross the arrival edge, then turn to the preceding port. -/
def back (p : V × ℕ) : Option (V × ℕ) :=
  if p.2 = 0 then (f p.1).map fun w => (w,P.index p.1)
  else if p.2 ≤ P.degree p.1 then
    let u := P.child p.1 (p.2 - 1)
    some (u,P.degree u)
  else none

theorem step_down (v : V) (i : ℕ) (h : i < P.degree v) :
    P.step (v,i) = some (P.child v i,0) := by simp [step,h]

theorem step_up (v w : V) (h : f v = some w) :
    P.step (v,P.degree v) = some (w,P.index v + 1) := by simp [step,h]

theorem reversible (p q : V × ℕ) : P.step p = some q ↔ P.back q = some p := by
  constructor
  · obtain ⟨v,i⟩ := p
    rcases lt_trichotomy i (P.degree v) with h|rfl|h
    · rw [P.step_down v i h]
      rintro ⟨⟩
      simp [back,(P.down v i h).1,(P.down v i h).2]
    · cases e : f v with
      | none => simp [step,e]
      | some w =>
        rw [P.step_up v w e]
        rintro ⟨⟩
        have ⟨h,k⟩ := P.up v w e
        simp [back,h,k]
    · simp [step,h.not_gt,h.ne']
  · obtain ⟨w,_|i⟩ := q
    · cases e : f w with
      | none => simp [back,e]
      | some v =>
        simp only [back,ite_true,e,Option.map_some,Option.some.injEq]
        rintro rfl
        have ⟨h,k⟩ := P.up w v e
        rw [P.step_down v _ h,k]
    · by_cases h : i+1 ≤ P.degree w
      · simp only [back,Nat.succ_ne_zero,ite_false,h,ite_true,Nat.add_sub_cancel,Option.some.injEq]
        rintro rfl
        have ⟨k,l⟩ := P.down w i h
        rw [P.step_up _ _ k,l]
      · simp [back,h]

theorem left_unique {p q r : V × ℕ} (hp : P.step p = some r) (hq : P.step q = some r) :
    p = q := Option.some.inj (((P.reversible p r).mp hp).symm.trans ((P.reversible q r).mp hq))


private def Good (p : V × ℕ) := Infinite f p.1 ∧ p.2 ≤ P.degree p.1

private theorem good_next (p : V × ℕ) (hp : P.Good p) :
    ∃ q, P.step p = some q ∧ P.Good q := by
  obtain ⟨v,i⟩ := p
  obtain ⟨h,h'⟩ := hp
  rcases lt_or_eq_of_le (show i ≤ P.degree v from h') with k|rfl
  · exact ⟨_,P.step_down _ _ k,(infinite_iff (P.down v i k).1).mpr h,Nat.zero_le _⟩
  · obtain ⟨w,e,hw⟩ := h.next
    exact ⟨_,P.step_up _ _ e,hw,(P.up v w e).1⟩

private theorem good_previous (p : V × ℕ) (hp : P.Good p) :
    ∃ q, P.back p = some q ∧ P.Good q := by
  obtain ⟨v,_|i⟩ := p
  · obtain ⟨w,e,hw⟩ := hp.1.next
    exact ⟨(w,P.index v),by simp [back,e],hw,(P.up v w e).1.le⟩
  · have k : i+1 ≤ P.degree v := hp.2
    exact ⟨(P.child v i,P.degree (P.child v i)),by simp [back,k],
      (infinite_iff (P.down v i k).1).mpr hp.1,le_rfl⟩

/-- Every valid port at an immortal vertex lies on a doubly infinite walk. -/
theorem twoSided_of_infinite {v : V} (h : Infinite f v) (i : ℕ) (hi : i ≤ P.degree v) :
    TwoSided P.step (v,i) := by
  have hg : P.Good (v,i) := ⟨h,hi⟩
  obtain ⟨x,hx,hs⟩ := infinite_of_invariant P.good_next hg
  obtain ⟨y,hy,ht⟩ := infinite_of_invariant P.good_previous hg
  let z : ℤ → V × ℕ := fun t => if 0 ≤ t then x t.toNat else y (-t).toNat
  refine ⟨z,by simp [z,hx],fun t => ?_⟩
  by_cases h₀ : 0 ≤ t
  · have h₁ : 0 ≤ t + 1 := by omega
    simpa [z,h₀,h₁,show (t+1).toNat = t.toNat + 1 by omega] using hs t.toNat
  · have h₁ : z (t+1) = y (-(t+1)).toNat := by
      rcases lt_or_eq_of_le (show t+1 ≤ 0 by omega) with he|he
      · simp [z,he.not_ge]
      · simp [he,z,hx,hy]
    rw [P.reversible,h₁,show z t = y ((-(t+1)).toNat + 1) by
      simp [z,h₀,show (-t).toNat = (-(t+1)).toNat + 1 by omega]]
    exact ht _

/-- If no machine run lasts `K` steps then an infinite walk must finish
all the child visits at the current vertex. The outer induction descends
through the tree. The inner induction advances around one vertex. -/
private theorem finish_visits {K : ℕ} (hK : ∀ v, ¬ Admits f K v) :
    ∀ v i, Infinite P.step (v,i) → Infinite P.step (v,P.degree v) := by
  suffices h : ∀ k ≤ K, ∀ v, Admits f k v →
      ∀ i, Infinite P.step (v,i) → Infinite P.step (v,P.degree v) from
    fun v => h 0 (Nat.zero_le _) v trivial
  intro k hk
  induction hk using Nat.decreasingInduction with
  | self => exact fun v hv => (hK v hv).elim
  | of_succ k _ ih =>
    intro v hv i hi
    have hle : i ≤ P.degree v := by
      obtain ⟨w,hw,_⟩ := hi.next
      by_contra! h
      simp [step,h.not_gt,h.ne'] at hw
    induction hle using Nat.decreasingInduction with
    | self => exact hi
    | of_succ i h next =>
      let u := P.child v i
      have ⟨hu,he⟩ := P.down v i h
      have hu' : Infinite P.step (u,0) := (infinite_iff (P.step_down v i h)).mp hi
      have hlast := ih u ⟨v,hu,hv⟩ 0 hu'
      have hret := (infinite_iff (P.step_up u v hu)).mp hlast
      exact next (by simpa only [u,he] using hret)

/-- Uniform termination of the machine excludes every infinite walk,
including walks started at a dummy port or mid-tour. -/
theorem no_walk_of_bound {K : ℕ} (hK : ∀ v, ¬ Admits f K v) :
    ¬ ∃ p, Infinite P.step p := by
  rintro ⟨⟨v,i⟩,h⟩
  have hr : Infinite f v := by
    refine infinite_of_invariant (P := fun v => ∃ i, Infinite P.step (v,i)) ?_ ⟨i,h⟩
    rintro u ⟨j,hj⟩
    have hu := P.finish_visits hK u j hj
    cases e : f u with
    | none =>
      obtain ⟨w,hw,_⟩ := hu.next
      simp [step,e] at hw
    | some w => exact ⟨w,rfl,_,(infinite_iff (P.step_up u w e)).mp hu⟩
  have hlen (k : ℕ) : ∀ u, Infinite f u → Admits f k u := by
    induction k with
    | zero => exact fun _ _ => trivial
    | succ k ih =>
      intro u hu
      obtain ⟨w,hw,hw'⟩ := hu.next
      exact ⟨w,hw,ih w hw'⟩
  exact hK v (hlen K v hr)

/-- On a compact configuration space with closed transition graph the
reversible walk has exactly the original immortality answer. -/
theorem infinite_iff_walk [TopologicalSpace V] [CompactSpace V] [T2Space V]
    (hf : IsClosed {p : V × V | f p.1 = some p.2}) :
    (∃ v, Infinite f v) ↔ ∃ p, Infinite P.step p := by
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨_,(P.twoSided_of_infinite hv 0 (Nat.zero_le _)).forward⟩
  · contrapose
    intro h
    obtain ⟨K,hK⟩ := uniform_halt hf h
    exact P.no_walk_of_bound hK

theorem twoSided_iff_walk [TopologicalSpace V] [CompactSpace V] [T2Space V]
    (hf : IsClosed {p : V × V | f p.1 = some p.2}) :
    (∃ v, Infinite f v) ↔ ∃ p, TwoSided P.step p := by
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨_,P.twoSided_of_infinite hv 0 (Nat.zero_le _)⟩
  · rintro ⟨p,hp⟩
    exact (P.infinite_iff_walk hf).mpr ⟨p,hp.forward⟩

end Ports
end Stability.PortWalk
