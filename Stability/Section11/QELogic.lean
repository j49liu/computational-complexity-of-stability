import Stability.Section11.QEScalar

/-! Boolean operations on unions of sign conditions. -/
noncomputable section
namespace Stability.QE
open Scalar.Numeric PlanarHgas.Sturm

def atom (p : Row) (s : ℤ) : DNF := [[(p,s)]]

def meet (u v : DNF) : DNF :=
  u.flatMap fun a => v.map fun b => a ++ b

def allOf (l : List DNF) : DNF := l.foldr meet [[]]

def different (a : Atom) : DNF :=
  [(-1:ℤ),0,1].flatMap fun s => if s = a.2 then [] else atom a.1 s

def opposite (u : DNF) : DNF := allOf (u.map (fun g => g.flatMap different))

variable {α : Type} (ρ : Env)

theorem holds_flatMap (l : List α) (f : α → DNF) :
    holds ρ (l.flatMap f) ↔ ∃ a ∈ l, holds ρ (f a) := by
  constructor
  · rintro ⟨g,hg,h⟩
    obtain ⟨a,ha,hg⟩ := List.mem_flatMap.mp hg
    exact ⟨a,ha,g,hg,h⟩
  rintro ⟨a,ha,g,hg,h⟩
  exact ⟨g,List.mem_flatMap.mpr ⟨a,ha,hg⟩,h⟩

@[simp] theorem holds_nil : ¬holds ρ [] := by simp [holds]
@[simp] theorem holds_atom (p : Row) (s : ℤ) : holds ρ (atom p s) ↔ sgn (read ρ p) = s := by
  simp [holds,atom]
@[simp] theorem holds_union (u v : DNF) : holds ρ (u ++ v) ↔ holds ρ u ∨ holds ρ v := by
  simp only [holds,List.mem_append]
  grind
@[simp] theorem holds_meet (u v : DNF) : holds ρ (meet u v) ↔ holds ρ u ∧ holds ρ v := by
  rw [meet,holds_flatMap]
  constructor
  · rintro ⟨a,ha,g,hg,hs⟩
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hg
    rw [sat_append] at hs
    exact ⟨⟨a,ha,hs.1⟩,b,hb,hs.2⟩
  rintro ⟨⟨a,ha,h⟩,b,hb,k⟩
  exact ⟨a,ha,a ++ b,List.mem_map.mpr ⟨b,hb,rfl⟩,(sat_append _ _ _).mpr ⟨h,k⟩⟩

@[simp] theorem holds_allOf (l : List DNF) :
    holds ρ (allOf l) ↔ ∀ u ∈ l, holds ρ u := by
  induction l with
  | nil => simp [allOf,holds]
  | cons u l ih =>
    change holds ρ (meet u (allOf l)) ↔ _
    simp [ih]

theorem holds_different (a : Atom) : holds ρ (different a) ↔ sgn (read ρ a.1) ≠ a.2 := by
  rw [different,holds_flatMap]
  constructor
  · rintro ⟨s,_,hs⟩
    split at hs
    · exact (holds_nil ρ hs).elim
    · exact (holds_atom ρ _ _).mp hs ▸ (by assumption)
  intro h
  exact ⟨sgn (read ρ a.1),by simpa using signs (read ρ a.1),by simp [h]⟩

@[simp] theorem holds_opposite (u : DNF) : holds ρ (opposite u) ↔ ¬holds ρ u := by
  simp only [opposite,holds_allOf,List.forall_mem_map,holds_flatMap,holds_different]
  unfold holds sat
  push Not
  rfl

theorem atom_pr : Primrec₂ atom :=
  (Primrec.list_cons.comp (Primrec.list_cons.comp .id (.const [])) (.const [])).to₂

theorem meet_pr : Primrec₂ meet :=
  Primrec.list_flatMap (g := fun (z : DNF × DNF) a => z.2.map fun b => a ++ b) .fst
    (Primrec.list_map (g := fun z b => z.2 ++ b) (Primrec.snd.comp .fst)
      (Primrec.list_append.comp (Primrec.snd.comp .fst) .snd).to₂).to₂

theorem allOf_pr : Primrec allOf :=
  Primrec.list_foldr (h := fun (_ : List DNF) (z : DNF × DNF) => meet z.1 z.2)
    .id (.const _) (meet_pr.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂

theorem different_pr : Primrec different :=
  Primrec.list_flatMap (g := fun a : Atom => fun s => if s = a.2 then [] else atom a.1 s)
    (.const _) (Primrec.ite (Primrec.eq.comp .snd (Primrec.snd.comp .fst))
      (.const []) (atom_pr.comp (Primrec.fst.comp .fst) .snd)).to₂

theorem opposite_pr : Primrec opposite :=
  allOf_pr.comp (Primrec.list_map (g := fun (_ : DNF) (g : Clause) => g.flatMap different)
    .id (Primrec.list_flatMap (g := fun _ => different) .snd (different_pr.comp .snd).to₂).to₂)

end Stability.QE
