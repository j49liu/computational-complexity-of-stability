import Stability.Section10.ExactQuadratic
import Stability.Section10.GlobalLift

/-! # Inverting the centered moment coordinates

The new space contains the first moments and precisely one error for
each multi-index of order at least two. All transformations are
finite sums and products of scalar coordinates. -/
noncomputable section
namespace Stability.Moments
open Plane Set

abbrev Higher (ι : Type) (D : ℕ) := {m : Coord ι D // 2 ≤ m.val.index.card}
abbrev Space (ι : Type) (D : ℕ) := (ι → ℝ) × (Higher ι D → ℝ)

variable {ι : Type} [DecidableEq ι] {D : ℕ}

def pack (Y : State ι D) : Space ι D := (base Y,fun m => error Y m.val)

def tailData (E : Higher ι D → ℝ) (m : Multiset ι) :=
  if h : 2 ≤ m.card ∧ m.card ≤ D then
    E ⟨coord m h.2 (Multiset.card_pos.mp (by omega)),h.1⟩ else 0

def datum (E : Higher ι D → ℝ) : Data ι := origin + words (tailData E)

def unpack (p : Space ι D) : State ι D := fun m =>
  shift p.1 (datum p.2) m.val.index.toList

omit [DecidableEq ι] in
theorem datum_nil (E : Higher ι D → ℝ) : datum E [] = 1 := by
  change 1 + tailData E 0 = 1
  simp [tailData]

omit [DecidableEq ι] in
theorem datum_first (E : Higher ι D → ℝ) (i : ι) : datum E [i] = 0 := by
  change 0 + tailData E {i} = 0
  simp [tailData]

omit [DecidableEq ι] in
theorem datum_higher (E : Higher ι D → ℝ) (m : Higher ι D) :
    datum E m.val.val.index.toList = E m := by
  have hn : origin m.val.val.index.toList = 0 := by
    have h := m.property
    rw [← Multiset.length_toList] at h
    cases he : m.val.val.index.toList with
    | nil => rw [he] at h; simp at h
    | cons => rfl
  simp [datum,hn,words,tailData,m.property,m.val.val.bound,coord]

theorem expand_unpack (p : Space ι D) (w : List ι) (hw : w.length ≤ D) :
    expand (unpack p) w = shift p.1 (datum p.2) w := by
  cases w with
  | nil => rw [expand_nil,shift,datum_nil]
  | cons i w =>
    let m := coord ((i :: w : List ι) : Multiset ι) (D := D) hw
      (Multiset.card_pos.mp (show 0 < (i :: w).length by simp))
    have he : expand (unpack p) (i::w) = unpack p m := extend_coord _ m
    have hm : m.val.index.toList.Perm (i::w) :=
      Multiset.coe_eq_coe.mp (Multiset.coe_toList _)
    rw [he,unpack,datum,shift_add,shift_add,zero_center,zero_center,shift_perm _ _ hm]
    exact congrArg (· + _) ((hm.map _).prod_eq)

theorem base_unpack (hD : 1 ≤ D) (p : Space ι D) : base (unpack p) = p.1 := by
  funext i
  have he := expand_unpack p [i] hD
  rw [expand_singleton,shift,shift,front,datum_first,shift,datum_nil] at he
  simpa using he

theorem pack_unpack (hD : 1 ≤ D) (p : Space ι D) : pack (unpack p) = p := by
  apply Prod.ext (base_unpack hD p)
  funext m
  change shift (-base (unpack p)) (expand (unpack p)) m.val.val.index.toList = _
  have ht : m.val.val.index.toList.length ≤ D := by
    rw [Multiset.length_toList]
    exact m.val.val.bound
  rw [base_unpack hD,shift_agree _ (expand_unpack p) _ ht,compose,neg_add_cancel,shift_zero]
  exact datum_higher p.2 m

theorem datum_pack (Y : State ι D) (w : List ι) (hw : w.length ≤ D) :
    datum (pack Y).2 w = shift (-base Y) (expand Y) w := by
  cases w with
  | nil => rw [datum_nil,shift,expand_nil]
  | cons i w =>
    cases w with
    | nil =>
      rw [datum_first,shift,shift,front,expand_singleton,shift,expand_nil]
      simp
    | cons j w =>
      let m : Higher ι D :=
        ⟨coord ((i::j::w : List ι) : Multiset ι) hw
          (Multiset.card_pos.mp (show 0 < (i::j::w).length by simp)),
          show 2 ≤ (i::j::w).length by simp⟩
      change 0 + tailData (pack Y).2 m.val.val.index = _
      rw [zero_add,expand,← words_translate,words]
      have he : tailData (pack Y).2 m.val.val.index = (pack Y).2 m := by
        simp [tailData,m.property,m.val.val.bound,coord]
      exact he

theorem unpack_pack (Y : State ι D) : unpack (pack Y) = Y := by
  funext m
  have ht : m.val.index.toList.length ≤ D := by rw [Multiset.length_toList]; exact m.val.bound
  change shift (base Y) (datum (pack Y).2) m.val.index.toList = _
  rw [shift_agree _ (datum_pack Y) _ ht,inverse,expand,words,Multiset.coe_toList,extend_coord]

variable [Fintype ι]

omit [DecidableEq ι] [Fintype ι] in
theorem shift_continuous {X : Type} [TopologicalSpace X]
    {x : X → ι → ℝ} {Y : X → Data ι} (hx : ∀ i, Continuous (fun z => x z i))
    (hY : ∀ w, Continuous (fun z => Y z w)) (w : List ι) :
    Continuous (fun z => shift (x z) (Y z) w) := by
  induction w generalizing Y with
  | nil => exact hY []
  | cons i w ih =>
    simp only [shift]
    exact (ih (Y := fun z => front (Y z) i) (fun v => hY (i::v))).add ((hx i).mul (ih hY))

omit [Fintype ι] in
theorem continuous_extend (m : Multiset ι) :
    Continuous (fun Y : State ι D => extend Y m) := by
  unfold extend
  split_ifs <;> first | exact continuous_const | exact continuous_apply _

omit [Fintype ι] in
theorem continuous_pack : Continuous (pack (ι := ι) (D := D)) := by
  exact (continuous_pi (fun i => continuous_extend {i})).prodMk
    (continuous_pi (fun m => shift_continuous (x := fun Y => -base Y)
      (Y := fun Y => expand Y) (fun i => (continuous_extend {i}).neg)
      (fun w => continuous_extend (w : Multiset ι)) m.val.val.index.toList))

omit [DecidableEq ι] [Fintype ι] in
theorem continuous_unpack : Continuous (unpack (ι := ι) (D := D)) := by
  refine continuous_pi fun m => shift_continuous (x := Prod.fst)
    (Y := fun p => datum p.2) (fun i => (continuous_apply i).comp continuous_fst) ?_ _
  intro w
  simp only [datum,Pi.add_apply,words,tailData]
  split_ifs
  · exact continuous_const.add ((continuous_apply _).comp continuous_snd)
  exact continuous_const

def change (hD : 1 ≤ D) : State ι D ≃ₜ Space ι D where
  toFun := pack
  invFun := unpack
  left_inv := unpack_pack
  right_inv := pack_unpack hD
  continuous_toFun := continuous_pack
  continuous_invFun := continuous_unpack

end Stability.Moments
