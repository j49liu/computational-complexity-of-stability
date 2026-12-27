import Stability.AppendixA.WireCompose

/-! Ordinary transfer graphs can be used as unmarked blocks. -/
namespace Stability.Wire
open Transfer


variable {I A Q : Type}

abbrev Bare (Q I A : Type) := Q → Move I A → Q → Prop

def Silent (p : Block I A) := ∀ ⦃q c r⦄, p.edge q c r → c.2 = none
def Quiet (w : Trace I A) := ∀ c ∈ w, c.2 = none

theorem quiet_append (w v : Trace I A) : Quiet (w ++ v) ↔ Quiet w ∧ Quiet v := by
  simp only [Quiet,List.mem_append]
  grind

theorem quiet_cons (c : Label I A) (w : Trace I A) :
    Quiet (c :: w) ↔ c.2 = none ∧ Quiet w := by simp only [Quiet,List.forall_mem_cons]

theorem Quiet.undo {w : Trace I A} (h : Quiet w) : Quiet (Wire.undo w) := by
  intro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  exact h d (List.mem_reverse.mp hd)

theorem Silent.seq {p q : Block I A} (hp : Silent p) (hq : Silent q) :
    Silent (p.seq q none) := by
  intro s c t h
  cases h with
  | left e => exact hp e
  | right e => exact hq e
  | bridge => rfl

theorem Silent.back {p : Block I A} (hp : Silent p) : Silent p.back :=
  fun s c t h => @hp t (rev c) s h

theorem Silent.quiet {p : Block I A} (hp : Silent p) {x y : Tape I A} {w : Trace I A}
    (h : p.Exec x w y) : Quiet w := by
  unfold Block.Exec at h
  generalize p.start = s, p.stop = t at h
  induction h with
  | nil => simp [Quiet]
  | cons e _ _ ih => exact (quiet_cons _ _).mpr ⟨hp e,ih⟩

structure Plain (Q I A : Type) where
  edge : Bare Q I A
  start : Q
  stop : Q
  first : ∀ ⦃q c⦄, ¬edge q c start
  last : ∀ ⦃c q⦄, ¬edge stop c q
  split : ∀ ⦃p c q d r⦄, edge p c q → edge p d r → (c = d ∧ q = r) ∨ Separate c d
  join : ∀ ⦃p c q d r⦄, edge q c p → edge r d p → (c = d ∧ q = r) ∨ Separate (reverse c) (reverse d)

inductive Erased (g : Bare Q I A) : Graph Q I A
  | mk {p c q} : g p c q → Erased g p (step c) q

variable [Fintype Q]

def Plain.graph (u : Plain Q I A) : Block I A where
  Q := Q
  finite := inferInstance
  edge := Erased u.edge
  start := u.start
  stop := u.stop
  first := by intro _ _ h; cases h with | mk e => exact u.first e
  last := by intro _ _ h; cases h with | mk e => exact u.last e
  split := by
    rintro _ _ _ _ _ ⟨e⟩ ⟨g⟩
    rcases u.split e g with ⟨rfl,rfl⟩|h
    · exact .inl ⟨rfl,rfl⟩
    exact .inr h
  join := by
    rintro _ _ _ _ _ ⟨e⟩ ⟨g⟩
    rcases u.join e g with ⟨rfl,rfl⟩|h
    · exact .inl ⟨rfl,rfl⟩
    exact .inr h

theorem Plain.silent (u : Plain Q I A) : Silent u.graph := by
  intro s c t h
  cases h
  rfl


end Stability.Wire
