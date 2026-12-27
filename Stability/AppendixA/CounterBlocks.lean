import Stability.AppendixA.CounterSource

/-! # Linking finite blocks in one-counter code

A compiled test has two continuations. Each use takes a positive
number of steps, so an unbounded loop gives an infinite computation.
-/

namespace Stability.Counter

def Fits (p : Source) (i : ℕ) (l : Source) :=
  ∀ j, ∀ v, l[j]? = some v → p[i+j]? = some v

variable {p l r : Source} {i j k : ℕ}

theorem Fits.left (h : Fits p i (l ++ r)) : Fits p i l := by
  intro j v hv
  have hj := (List.getElem?_eq_some_iff.mp hv).choose
  exact h j v ((List.getElem?_append_left hj).trans hv)

theorem Fits.right (h : Fits p i (l ++ r)) : Fits p (i+l.length) r := by
  intro j v hv
  rw [Nat.add_assoc]
  apply h
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,hv]

def Leads (p : Source) (x y : ℕ × ℕ) :=
  ∃ n : ℕ, 0 < n ∧ (step p)^[n] x = y

theorem Leads.trans {x y z : ℕ × ℕ} (h : Leads p x y) (h' : Leads p y z) :
    Leads p x z := by
  obtain ⟨m,hm,em⟩ := h
  obtain ⟨n,hn,en⟩ := h'
  exact ⟨n+m,by omega,by rw [Function.iterate_add_apply,em,en]⟩

theorem Leads.one {x y : ℕ × ℕ} (e : step p x = y) : Leads p x y := ⟨1,by decide,e⟩

variable {S : Type} {E : S → ℕ → Prop}

/-- Emission of a test with a width independent of all three labels. -/
def Can (E : S → ℕ → Prop) (f : S → Bool × S) : Prop :=
  ∃ w, 0 < w ∧ ∀ i j k : ℕ, ∃ l : Source, l.length = w ∧
    ∀ p, Fits p i l → ∀ s c, E s c → ∃ d, E (f s).2 d ∧
      Leads p (i,c) (if (f s).1 then j else k,d)

def Action (E : S → ℕ → Prop) (f : S → S) := Can E (fun s => (true,f s))

variable {f g h : S → Bool × S} {a b : S → S}

theorem Can.flip (hf : Can E f) : Can E (fun s => (!(f s).1,(f s).2)) := by
  obtain ⟨w,hw,H⟩ := hf
  refine ⟨w,hw,fun i j k => ?_⟩
  obtain ⟨l,hl,L⟩ := H i k j
  refine ⟨l,hl,?_⟩
  intro p hp s c hc
  cases h : (f s).1 <;> simpa [h] using L p hp s c hc

theorem Can.branch (hf : Can E f) (hg : Can E g) (hh : Can E h) :
    Can E (fun s => if (f s).1 then g (f s).2 else h (f s).2) := by
  obtain ⟨u,hu,F⟩ := hf
  obtain ⟨v,hv,G⟩ := hg
  obtain ⟨w,hw,H⟩ := hh
  refine ⟨u+v+w,by omega,fun i j k => ?_⟩
  obtain ⟨l,hl,L⟩ := F i (i+u) (i+u+v)
  obtain ⟨m,hm,M⟩ := G (i+u) j k
  obtain ⟨r,hr,R⟩ := H (i+u+v) j k
  refine ⟨l++m++r,by simp [hl,hm,hr,Nat.add_assoc],?_⟩
  intro p hp s c hc
  obtain ⟨d,hd,hd'⟩ := L p hp.left.left s c hc
  by_cases e : (f s).1 = true
  · simp only [e,ite_true]
    obtain ⟨z,hz,hz'⟩ := M p (by simpa [hl] using hp.left.right) _ _ hd
    simp only [e,ite_true] at hd'
    exact ⟨z,hz,hd'.trans hz'⟩
  · simp only [e]
    obtain ⟨z,hz,hz'⟩ := R p (by simpa [hl,hm,Nat.add_assoc] using hp.right) _ _ hd
    simp only [e] at hd'
    exact ⟨z,hz,hd'.trans hz'⟩

theorem Action.next (ha : Action E a) (hg : Can E g) : Can E (fun s => g (a s)) :=
  Can.branch ha hg hg

theorem Action.seq (ha : Action E a) (hb : Action E b) : Action E (fun s => b (a s)) :=
  ha.next hb

theorem Can.discard (hf : Can E f) : Action E (fun s => (f s).2) := by
  obtain ⟨u,hu,F⟩ := hf
  refine ⟨u,hu,fun i j _ => ?_⟩
  obtain ⟨l,hl,L⟩ := F i j j
  exact ⟨l,hl,by simpa using L⟩

inductive Loop (f : S → Bool × S) (a : S → S) : S → S → Prop
  | stop {s t} : f s = (false,t) → Loop f a s t
  | more {s u t} : f s = (true,u) → Loop f a (a u) t → Loop f a s t

theorem Can.loop (hf : Can E f) (ha : Action E a) (loops : ∀ s, Loop f a s (b s)) :
    Action E b := by
  obtain ⟨u,hu,F⟩ := hf
  obtain ⟨v,hv,G⟩ := ha
  refine ⟨u+v,by omega,fun i j _ => ?_⟩
  obtain ⟨l,hl,L⟩ := F i (i+u) j
  obtain ⟨m,hm,M⟩ := G (i+u) i i
  refine ⟨l++m,by simp [hl,hm],?_⟩
  intro p hp s c hc
  change ∃ d, E (b s) d ∧ Leads p (i,c) (j,d)
  have ht := loops s
  generalize b s = t at ht ⊢
  induction ht generalizing c with
  | @stop s t e =>
    simpa only [e,Bool.false_eq_true,ite_false] using L p hp.left s c hc
  | @more s x t e _ ih =>
    obtain ⟨d,hd,hd'⟩ := L p hp.left s c hc
    simp only [e,ite_true] at hd hd'
    obtain ⟨z,hz,hz'⟩ := M p (by simpa [hl] using hp.right) _ _ hd
    obtain ⟨y,hy,hy'⟩ := ih z hz
    exact ⟨y,hy,hd'.trans (hz'.trans hy')⟩

/-- Simulations compose without exposing representatives to tests. -/
theorem Can.lift {T : Type} {F : T → Bool × T} (hf : Can E f) (R : T → S → Prop)
    (sim : ∀ t s, R t s → (f s).1 = (F t).1 ∧ R (F t).2 (f s).2) :
    Can (fun t c => ∃ s, R t s ∧ E s c) F := by
  obtain ⟨w,hw,H⟩ := hf
  refine ⟨w,hw,fun i j k => ?_⟩
  obtain ⟨l,hl,L⟩ := H i j k
  refine ⟨l,hl,?_⟩
  rintro p hp t c ⟨s,hs,hc⟩
  obtain ⟨d,hd,hd'⟩ := L p hp s c hc
  obtain ⟨e,he⟩ := sim t s hs
  rw [e] at hd'
  exact ⟨d,⟨_,he,hd⟩,hd'⟩

end Stability.Counter
