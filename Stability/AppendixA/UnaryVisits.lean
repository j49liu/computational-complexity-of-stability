import Stability.AppendixA.UnaryBuild

/-! # Inspection states inside the fixed reversible program

Each display has an idle edge into an isolated inspection state and an
idle edge out to the reversed routine. The two displays restore their
inputs before the update runs. -/
namespace Stability.Unary
open Logical Counter.Print

abbrev Probe (S : Type) := (S ⊕ Unit) ⊕ S
abbrev States (A B C : Type) := Probe A ⊕ Probe B ⊕ C

def empty (m : ℕ) (H : Type) : Device m Unit H :=
  ⟨fun _ _ _ => False,(),(),by simp,by simp,by simp [Local],by simp [Local,Rev]⟩

variable {A B C H : Type} {m : ℕ}

def showPart (a : Device m A H) : Device m (Probe A) H :=
  (a.seq (empty m H)).seq a.reverse

def program (a : Device m A H) (b : Device m B H) (d : Device m C H) :
    Device m (States A B C) H :=
  (showPart a).seq ((showPart b).seq d)

def first : States A B C := .inl (.inl (.inr ()))
def second : States A B C := .inr (.inl (.inl (.inr ())))

variable {a : Device m A H} {b : Device m B H} {d : Device m C H}
    {i l t : ℕ} {x y z : Memory m H}

theorem left (b : Device m B H) {p q : A} (h : Run a.edge i p x q y) :
    Run (a.seq b).edge i (.inl p) x (.inl q) y := by
  induction h with
  | nil => exact .nil
  | cons e c _ ih => exact .cons (.left e) c ih

theorem right (a : Device m A H) {p q : B} (h : Run b.edge i p x q y) :
    Run (a.seq b).edge i (.inr p) x (.inr q) y := by
  induction h with
  | nil => exact .nil
  | cons e c _ ih => exact .cons (.right e) c ih

theorem incoming (h : a.Executes i x y) :
    Run (showPart a).edge (i+1) (showPart a).start x (.inl (.inr ())) y := by
  have he : (empty m H).Executes 0 y y := Run.nil
  rw [Nat.add_comm i 1]
  exact left a.reverse (a := a.seq (empty m H)) (h.seq he)

theorem outgoing (h : a.Executes i x y) :
    Run (showPart a).edge (i+1) (.inl (.inr ())) y (showPart a).stop x :=
  .cons .bridge rfl (right (a.seq (empty m H)) (b := a.reverse) h.reverse)

def IsInspection {P : Type} (u : Device m P H) (p : P) :=
  (∃ s, ∀ q c, u.edge q c p ↔ q = s ∧ c = .idle) ∧
  (∃ s, ∀ q c, u.edge p c q ↔ q = s ∧ c = .idle)

theorem first_idle (a : Device m A H) (b : Device m B H) (d : Device m C H) :
    IsInspection (program a b d) first := by
  constructor
  · refine ⟨.inl (.inl (.inl a.stop)),fun q c => ?_⟩
    constructor
    · intro h
      unfold program first at h
      cases h with
      | left h =>
        cases h with
        | left h =>
          cases h with
          | right h => exact False.elim h
          | bridge => exact ⟨rfl,rfl⟩
    rintro ⟨rfl,rfl⟩
    exact .left (.left .bridge)
  refine ⟨.inl (.inr a.stop),fun q c => ?_⟩
  constructor
  · intro h
    unfold program first at h
    cases h with
    | left h =>
      cases h with
      | left h =>
        cases h with
        | right h => exact False.elim h
      | bridge => exact ⟨rfl,rfl⟩
  rintro ⟨rfl,rfl⟩
  exact .left .bridge

theorem second_idle (a : Device m A H) (b : Device m B H) (d : Device m C H) :
    IsInspection (program a b d) second := by
  constructor
  · refine ⟨.inr (.inl (.inl (.inl b.stop))),fun q c => ?_⟩
    constructor
    · intro h
      unfold program second at h
      cases h with
      | right h =>
        cases h with
        | left h =>
          cases h with
          | left h =>
            cases h with
            | right h => exact False.elim h
            | bridge => exact ⟨rfl,rfl⟩
    rintro ⟨rfl,rfl⟩
    exact .right (.left (.left .bridge))
  refine ⟨.inr (.inl (.inr b.stop)),fun q c => ?_⟩
  constructor
  · intro h
    unfold program second at h
    cases h with
    | right h =>
      cases h with
      | left h =>
        cases h with
        | left h =>
          cases h with
          | right h => exact False.elim h
        | bridge => exact ⟨rfl,rfl⟩
  rintro ⟨rfl,rfl⟩
  exact .right (.left .bridge)

def Visits (a : Device m A H) (b : Device m B H) (d : Device m C H)
    (x y j T r : ℕ) :=
  let u := program a b d
  ∃ i l t, r = t+(l+i) ∧
    Run u.edge i u.start (start m H x) first (visible m H x j) ∧
    Run u.edge l first (visible m H x j) second (visible m H x (j+T)) ∧
    Run u.edge t second (visible m H x (j+T)) u.stop (start m H y)

theorem Visits.executes {x y j T r : ℕ} (h : Visits a b d x y j T r) :
    (program a b d).Executes r (start m H x) (start m H y) := by
  obtain ⟨i,l,t,rfl,h₁,h₂,h₃⟩ := h
  exact (h₁.append h₂).append h₃

theorem Stages.visits {K T j x y : ℕ} (h : Stages a b d K T j x y) :
    ∃ r ≤ (2*K+6)*(T+1), Visits a b d x y j T r := by
  obtain ⟨_,_,i,l,t,hk,ha,hb,hd⟩ := h
  let v := (showPart b).seq d
  have hi := left v (a := showPart a) (incoming ha)
  have hl := left v (a := showPart a) (outgoing ha)
  have hm := left d (a := showPart b) (incoming hb)
  have hn := left d (a := showPart b) (outgoing hb)
  have hp := right (showPart b) (b := d) hd
  have h₁ : Run (program a b d).edge (l+1+1+(i+1)) first (visible m H x j)
      second (visible m H x (j+T)) :=
    hl.append (.cons .bridge rfl (right (showPart a) (b := v) hm))
  have h₂ := right (showPart a) (b := v) (hn.append (.cons .bridge rfl hp))
  refine ⟨_,?_,i+1,_,_,rfl,hi,h₁,h₂⟩
  rw [add_mul,mul_assoc]
  omega

end Stability.Unary
