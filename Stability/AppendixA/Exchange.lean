import Stability.AppendixA.PortWalk

/-!
# From finite stacks to streams

The convention for exchange is the one in Dudenhefner's SMX.v. The rule replaces both prefixes and then exchanges the stacks if
requested. Each finite fragment on streams can be run on finite truncations.
The truncations on the two sides need not have equal lengths.
-/

namespace Stability.Exchange

open Stream'

abbrev Bits := List Bool
abbrev Tape := Stream' Bool
abbrev Pair (Q X : Type) := Q × X × X

structure Rule (Q : Type) where
  src : Q
  dst : Q
  a : Bits
  b : Bits
  c : Bits
  d : Bits
  swap : Bool

variable {Q J X : Type}

def before (r : Rule Q) (join : Bits → X → X) (x y : X) : Pair Q X :=
  (r.src,join r.a x,join r.b y)

def after (r : Rule Q) (join : Bits → X → X) (x y : X) : Pair Q X :=
  if r.swap then (r.dst,join r.d y,join r.c x) else (r.dst,join r.c x,join r.d y)

abbrev Table (J Q : Type) := J → Rule Q

variable (M : Table J Q)

def Step (join : Bits → X → X) (p q : Pair Q X) : Prop :=
  ∃ j x y, p = before (M j) join x y ∧ q = after (M j) join x y

abbrev FinStep := Step M (X := Bits) (· ++ ·)
abbrev InfStep := Step M (X := Tape) appendStream'

def Long (R : X → X → Prop) : ℕ → X → Prop
  | 0, _ => True
  | k+1, x => ∃ y, R x y ∧ Long R k y

def extend (p : Pair Q Bits) (x y : Tape) : Pair Q Tape :=
  (p.1,appendStream' p.2.1 x,appendStream' p.2.2 y)

variable {M}

theorem extend_step {p q} (h : FinStep M p q) (u v : Tape) :
    ∃ s t, InfStep M (extend p u v) (extend q s t) := by
  obtain ⟨j,x,y,rfl,rfl⟩ := h
  refine ⟨if (M j).swap then v else u,if (M j).swap then u else v,
    j,appendStream' x u,appendStream' y v,?_,?_⟩
  · simp [before,extend]
  · cases he : (M j).swap <;> simp [after,extend,he]

theorem extend_run {n p} (h : Long (FinStep M) n p) (u v : Tape) :
    Long (InfStep M) n (extend p u v) := by
  induction n generalizing p u v with
  | zero => trivial
  | succ n ih =>
    obtain ⟨q,hq,ht⟩ := h
    obtain ⟨s,t,hs⟩ := extend_step hq u v
    exact ⟨_,hs,ih ht s t⟩

def Near (k : ℕ) (l : Bits) (s : Tape) : Prop :=
  ∃ n, k ≤ n ∧ l = Stream'.take n s

def Approx (k : ℕ) (p : Pair Q Bits) (x : Pair Q Tape) : Prop :=
  p.1 = x.1 ∧ Near k p.2.1 x.2.1 ∧ Near k p.2.2 x.2.2

theorem approx_exists (k : ℕ) (x : Pair Q Tape) : ∃ p, Approx k p x :=
  ⟨(x.1,Stream'.take k x.2.1,Stream'.take k x.2.2),rfl,⟨k,le_rfl,rfl⟩,⟨k,le_rfl,rfl⟩⟩

theorem Near.tail {k w : ℕ} {l a : Bits} {x : Tape}
    (h : Near (k+w) l (appendStream' a x)) (ha : a.length ≤ w) :
    ∃ u, l = a ++ u ∧ Near k u x := by
  obtain ⟨n,hn,rfl⟩ := h
  refine ⟨Stream'.take (n-a.length) x,?_,_,by omega,rfl⟩
  rw [Stream'.append_take,show a.length+(n-a.length) = n by omega]

theorem Near.prepend {k : ℕ} {l : Bits} {x : Tape}
    (h : Near k l x) (c : Bits) : Near k (c ++ l) (appendStream' c x) := by
  obtain ⟨n,hn,rfl⟩ := h
  exact ⟨c.length+n,by omega,Stream'.append_take _ _ _⟩

def Reads (M : Table J Q) (w : ℕ) := ∀ j, (M j).a.length ≤ w ∧ (M j).b.length ≤ w

theorem truncate_step {k w p x y} (hw : Reads M w) (h : InfStep M x y)
    (hp : Approx (k+w) p x) : ∃ q, FinStep M p q ∧ Approx k q y := by
  obtain ⟨j,s,t,rfl,rfl⟩ := h
  obtain ⟨hq,hs,ht⟩ := hp
  obtain ⟨u,hu,hu'⟩ := hs.tail (hw j).1
  obtain ⟨v,hv,hv'⟩ := ht.tail (hw j).2
  refine ⟨_,⟨j,u,v,Prod.ext hq (Prod.ext hu hv),rfl⟩,?_⟩
  unfold after
  split
  · exact ⟨rfl,hv'.prepend _,hu'.prepend _⟩
  · exact ⟨rfl,hu'.prepend _,hv'.prepend _⟩

theorem truncate_run {n w p x} (hw : Reads M w) (h : Long (InfStep M) n x)
    (hp : Approx (n*w) p x) : Long (FinStep M) n p := by
  induction n generalizing p x with
  | zero => trivial
  | succ n ih =>
    obtain ⟨y,hy,ht⟩ := h
    rw [Nat.succ_mul] at hp
    obtain ⟨q,hq,ha⟩ := truncate_step hw hy hp
    exact ⟨_,hq,ih ht ha⟩

theorem Near.take_eq {k l x y} (h : Near k l x) (g : Near k l y) :
    Stream'.take k x = Stream'.take k y := by
  obtain ⟨n,hn,rfl⟩ := h
  obtain ⟨m,hm,he⟩ := g
  simpa [Stream'.take_take,min_eq_right hn,min_eq_right hm] using congrArg (List.take k) he

def Deterministic (R : X → X → Prop) := ∀ ⦃p q r⦄, R p q → R p r → q = r

theorem deterministic {w} (hw : Reads M w) (h : Deterministic (FinStep M)) :
    Deterministic (InfStep M) := by
  intro x y z hy hz
  have H (k : ℕ) : ∃ q, Approx k q y ∧ Approx k q z := by
    obtain ⟨p,hp⟩ := approx_exists (k+w) x
    obtain ⟨q,hq,hy'⟩ := truncate_step hw hy hp
    obtain ⟨r,hr,hz'⟩ := truncate_step hw hz hp
    rw [← h hq hr] at hz'
    exact ⟨_,hy',hz'⟩
  obtain ⟨_,h₁,h₂⟩ := H 0
  refine Prod.ext (h₁.1.symm.trans h₂.1) (Prod.ext (Stream'.take_theorem _ _ ?_)
    (Stream'.take_theorem _ _ ?_))
  · intro k
    obtain ⟨_,a,b⟩ := H k
    exact a.2.1.take_eq b.2.1
  · intro k
    obtain ⟨_,a,b⟩ := H k
    exact a.2.2.take_eq b.2.2

end Stability.Exchange
