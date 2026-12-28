import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Finset.Card

/-!
# A parity calculation for signed labels

A cochain takes an ordered list of vertices to a parity. We include the
empty face. Prepending a vertex gives a cone, and summing over single
deletions gives the coboundary. The prism identity compares two labelings.
-/

namespace Stability.EvenLS
noncomputable section

abbrev Bit := ZMod 2
abbrev Co (A : Type) := List A → Bit

variable {A B C : Type}

def cone (x : A) (f : Co A) : Co A := fun l => f (x :: l)

def bd : Co A → Co A
  | _, [] => 0
  | f, x::l => f l + bd (cone x f) l

@[simp] theorem bd_nil (f : Co A) : bd f [] = 0 := rfl
theorem bd_cons (f : Co A) (x : A) (l : List A) :
    bd f (x::l) = f l + bd (cone x f) l := rfl

theorem bd_add (f g : Co A) : bd (f + g) = bd f + bd g := by
  ext l
  induction l generalizing f g with
  | nil => simp
  | cons x l ih =>
    rw [bd_cons, show cone x (f + g) = cone x f + cone x g from rfl, ih]
    simp only [Pi.add_apply, bd_cons]
    ac_rfl

@[simp] theorem bd_zero : bd (0 : Co A) = 0 := by
  ext l
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [bd_cons, show cone x (0 : Co A) = 0 from rfl, ih]
    simp

theorem cone_bd (x : A) (f : Co A) : cone x (bd f) = f + bd (cone x f) := rfl

@[simp] theorem bd_bd (f : Co A) : bd (bd f) = 0 := by
  ext l
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [bd_cons, cone_bd, bd_add, Pi.add_apply, ih]
    simp [CharTwo.add_self_eq_zero]

theorem bd_congr {f g : Co A} {l : List A}
    (h : ∀ m : List A, m.Sublist l → m.length + 1 = l.length → f m = g m) :
    bd f l = bd g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons x l ih =>
    rw [bd_cons, bd_cons, h l ((List.Sublist.refl l).cons x) rfl]
    congr 1
    apply ih
    intro m hm hlen
    exact h _ (hm.cons_cons x) (congrArg Nat.succ hlen)

def pull (a : A → B) (f : Co B) : Co A := fun l => f (l.map a)

theorem pull_bd (a : A → B) (f : Co B) : pull a (bd f) = bd (pull a f) := by
  ext l
  change bd f (l.map a) = bd (pull a f) l
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, bd_cons, bd_cons, ih]
    rfl

def prism (a b : A → B) : Co B → Co A
  | _, [] => 0
  | f, x::l => f (a x :: b x :: l.map b) + prism a b (cone (a x) f) l

theorem prism_cons (a b : A → B) (f : Co B) (x : A) (l : List A) :
    prism a b f (x::l) = f (a x :: b x :: l.map b) + prism a b (cone (a x) f) l := rfl

theorem prism_add (a b : A → B) (f g : Co B) :
    prism a b (f+g) = prism a b f + prism a b g := by
  ext l
  induction l generalizing f g with
  | nil => change 0 = (0 : Bit) + 0; simp
  | cons x l ih =>
    rw [prism_cons, show cone (a x) (f+g) = cone (a x) f + cone (a x) g from rfl, ih]
    simp only [Pi.add_apply, prism_cons]
    ac_rfl

theorem prism_identity (a b : A → B) (f : Co B) :
    bd (prism a b f) + prism a b (bd f) = pull a f + pull b f := by
  ext l
  simp only [Pi.add_apply]
  induction l generalizing f with
  | nil => change (0:Bit)+0=f [] + f []; simp [CharTwo.add_self_eq_zero]
  | cons x l ih =>
    rw [bd_cons, prism_cons a b (bd f), cone_bd, prism_add, Pi.add_apply]
    have hcone : cone x (prism a b f) =
        pull b (cone (b x) (cone (a x) f)) + prism a b (cone (a x) f) := rfl
    rw [hcone, bd_add, Pi.add_apply, ← pull_bd, bd_cons f, bd_cons (cone (a x) f)]
    change _ + (bd (cone (b x) (cone (a x) f)) (l.map b) + _) +
      (f (b x :: l.map b) + (f (a x :: l.map b) + _) + _) =
      f (a x :: l.map a) + f (b x :: l.map b)
    have h := ih (cone (a x) f)
    change _ + _ = f (a x :: l.map a) + f (a x :: l.map b) at h
    generalize prism a b f l = u
    generalize bd (cone (b x) (cone (a x) f)) (l.map b) = v
    have h' : f (a x :: l.map a) = bd (prism a b (cone (a x) f)) l +
        prism a b (bd (cone (a x) f)) l + f (a x :: l.map b) := by
      rw [h, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rw [h']
    linear_combination CharTwo.add_self_eq_zero u + CharTwo.add_self_eq_zero v

theorem prism_zero {a b : A → B} {f : Co B} {l : List A}
    (h : ∀ m : List B, (∀ y ∈ m, ∃ x ∈ l, y = a x ∨ y = b x) → f m = 0) :
    prism a b f l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [prism_cons]
    have he : f (a x :: b x :: l.map b) = 0 := by
      apply h
      intro y hy
      simp only [List.mem_cons, List.mem_map] at hy
      rcases hy with rfl | rfl | ⟨z,hz,rfl⟩
      · exact ⟨x,by simp,.inl rfl⟩
      · exact ⟨x,by simp,.inr rfl⟩
      · exact ⟨z,by simp [hz],.inr rfl⟩
    rw [he, zero_add]
    apply ih
    intro m hm
    apply h (a x :: m)
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨x,by simp,.inl rfl⟩
    obtain ⟨z,hz,hz'⟩ := hm y hy
    exact ⟨z,by simp [hz],hz'⟩

end
end Stability.EvenLS
