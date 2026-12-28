import Stability.Section07.IsolatedEven.Cochain

/-! # The all-positive face of the cross-polytope

A face cochain counts a list once if it uses each of the prescribed
labels exactly once. Its coboundary on a simplex in a face is computed
without any orientation conventions.
-/
namespace Stability.EvenLS
noncomputable section

variable {A : Type} [DecidableEq A]

def hit : Finset A → Co A
  | s, [] => if s = ∅ then 1 else 0
  | s, x :: l => if x ∈ s then hit (s.erase x) l else 0

@[simp] theorem hit_cons {x : A} {s : Finset A} (h : x ∈ s) :
    cone x (hit s) = hit (s.erase x) := by
  ext l
  simp [cone, hit, h]

@[simp] theorem hit_absent {x : A} {s : Finset A} (h : x ∉ s) :
    cone x (hit s) = 0 := by
  ext l
  simp [cone, hit, h]

theorem hit_missing {x : A} {s : Finset A} {l : List A} (hx : x ∈ s) (hl : x ∉ l) :
    hit s l = 0 := by
  induction l generalizing s with
  | nil => simp [hit, Finset.ne_empty_of_mem hx]
  | cons y l ih =>
    simp only [List.mem_cons, not_or] at hl
    rw [hit]
    split
    · exact ih (Finset.mem_erase.mpr ⟨hl.1,hx⟩) hl.2
    · rfl

theorem hit_bd_missing {x : A} {s : Finset A} {l : List A} (hx : x ∈ s) (hl : x ∉ l) :
    bd (hit s) l = 0 := by
  rw [← Pi.zero_apply (M := fun _ : List A => Bit) l, ← bd_zero]
  apply bd_congr
  exact fun _ hm _ => hit_missing hx (fun h => hl (hm.subset h))


/-- The coboundary adds one new label. If the list repeats a label in a
prescribed face then the two possible contributions cancel modulo two. -/
theorem bd_hit {l : List A} {w : Finset A} (s : Finset A)
    (hl : ∀ y ∈ l, y ∈ w) :
    bd (hit s) l = ∑ y ∈ w, if y ∈ s then 0 else hit (insert y s) l := by
  induction l generalizing s with
  | nil => simp [hit]
  | cons x l ih =>
    have hx : x ∈ w := hl _ (by simp)
    have hrest : ∀ y ∈ l, y ∈ w := fun y hy => hl _ (List.mem_cons_of_mem _ hy)
    rw [bd_cons, ← Finset.add_sum_erase _ _ hx]
    by_cases h : x ∈ s
    · rw [hit_cons h, ih _ hrest, ← Finset.add_sum_erase _ _ hx,
        ite_eq_right (Finset.notMem_erase _ _), Finset.insert_erase h, ite_eq_left h, zero_add,
        ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hyx := (Finset.mem_erase.mp hy).1
      rw [hit, ite_eq_left (Finset.mem_insert_of_mem h),
        Finset.erase_insert_of_ne hyx]
      simp [hyx]
    · rw [hit_absent h, bd_zero, Pi.zero_apply, add_zero, ite_eq_right h,
          hit, ite_eq_left (Finset.mem_insert_self _ _), Finset.erase_insert h]
      symm
      refine (congrArg (hit s l + ·) (Finset.sum_eq_zero fun y hy => ?_)).trans (add_zero _)
      have hne := (Finset.mem_erase.mp hy).1.symm
      simp [hit, hne, h]

theorem bd_erase {x : A} {s : Finset A} {l : List A}
    (hx : x ∈ s) (hl : ∀ y ∈ l, y ∈ s) :
    bd (hit (s.erase x)) l = hit s l := by
  rw [bd_hit _ hl, Finset.sum_eq_single_of_mem _ hx,
      ite_eq_right (Finset.notMem_erase _ _), Finset.insert_erase hx]
  intro y hy hyx
  exact ite_eq_left (Finset.mem_erase.mpr ⟨hyx,hy⟩)

abbrev Label (ι : Type) := ι × Bool

def flip {ι : Type} (v : Label ι) : Label ι := (v.1,!v.2)

def plus (i : A) : Label A := (i,true)

def target (I : List A) : Finset (Label A) := (I.map plus).toFinset

theorem bd_target {I : List A} (hI : ∀ i, i ∈ I) {l : List (Label A)}
    (hl : ∀ a ∈ l, flip a ∉ l) :
    bd (hit (target I)) l = 0 := by
  by_cases h : ∀ a ∈ l, a ∈ target I
  · rw [bd_hit _ h]
    exact Finset.sum_eq_zero fun _ hy => ite_eq_left hy
  push Not at h
  obtain ⟨⟨i,b⟩,hi,hb⟩ := h
  have hm : plus i ∈ target I := by
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (hI i))
  cases b with
  | false => exact hit_bd_missing hm (hl _ hi)
  | true => exact (hb hm).elim

end
end Stability.EvenLS
