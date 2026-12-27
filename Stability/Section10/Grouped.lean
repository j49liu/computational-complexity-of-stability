import Stability.Section10.MultiIndex

/-! # Symmetry and multiplicities

An adjacent swap preserves the translated moments. The contribution
of all positions carrying letter i is its multiplicity times the
moment indexed by deletion of one i. -/
noncomputable section
namespace Stability.Moments

variable {ι : Type}

def words (Y : Multiset ι → ℝ) : Data ι := fun w => Y w

theorem front_words (Y : Multiset ι → ℝ) (i : ι) :
    front (words Y) i = words (fun m => Y (i ::ₘ m)) := rfl

theorem shift_perm (z : ι → ℝ) (Y : Multiset ι → ℝ) {w v : List ι} (h : w.Perm v) :
    shift z (words Y) w = shift z (words Y) v := by
  induction h generalizing Y with
  | nil => rfl
  | cons i _ ih => rw [shift,shift,front_words,ih,ih]
  | swap i j w =>
    have he : front (front (words Y) i) j = front (front (words Y) j) i := by
      funext w
      exact congrArg Y (Multiset.cons_swap i j (w : Multiset ι))
    simp only [shift,he]
    ring
  | trans _ _ ih ik => exact (ih Y).trans (ik Y)

def translate (z : ι → ℝ) (Y : Multiset ι → ℝ) (m : Multiset ι) :=
  shift z (words Y) m.toList

theorem words_translate (z : ι → ℝ) (Y : Multiset ι → ℝ) :
    words (translate z Y) = shift z (words Y) := by
  funext w
  exact shift_perm z Y (Multiset.coe_eq_coe.mp (Multiset.coe_toList (w : Multiset ι)))

theorem translate_inverse (z : ι → ℝ) (Y : Multiset ι → ℝ) :
    translate z (translate (-z) Y) = Y := by
  funext m
  rw [translate,words_translate,inverse,words,Multiset.coe_toList]

variable [Fintype ι] [DecidableEq ι]

def terms (u : ι → ℝ) (Y : Multiset ι → ℝ) (m : Multiset ι) :=
  ∑ i, (m.count i : ℝ) * u i * Y (m.erase i)

def momentRhs (u : ι → ℝ) (Y : Multiset ι → ℝ) (m : Multiset ι) :=
  terms u Y m - (m.card : ℝ) * Y m

theorem terms_cons (u : ι → ℝ) (Y : Multiset ι → ℝ) (m : Multiset ι) (a : ι) :
    terms u Y (a ::ₘ m) = terms u (fun n => Y (a ::ₘ n)) m + u a * Y m := by
  have he (i : ι) : (((a ::ₘ m).count i : ℕ) : ℝ) * u i * Y ((a ::ₘ m).erase i) =
      (m.count i : ℝ) * u i * Y (a ::ₘ m.erase i) + if a = i then u a * Y m else 0 := by
    by_cases h : a = i
    · subst i
      by_cases hm : a ∈ m
      · simp [Multiset.cons_erase hm]
        ring
      simp [Multiset.count_eq_zero.mpr hm]
    simp [h,Ne.symm h,Multiset.erase_cons_tail m h]
  unfold terms
  simp_rw [he,Finset.sum_add_distrib]
  simp

theorem grouped (u : ι → ℝ) (Y : Multiset ι → ℝ) :
    rhs u (words Y) = words (momentRhs u Y) := by
  funext w
  induction w generalizing Y with
  | nil => simp [rhs,words,momentRhs,terms]
  | cons i w ih =>
    rw [rhs,front_words,ih]
    simp only [words,momentRhs,show ((i::w) : Multiset ι) = i ::ₘ (w : Multiset ι) from rfl,terms_cons,Multiset.card_cons,Nat.cast_add,
      Nat.cast_one]
    ring

theorem rhs_perm (u : ι → ℝ) (Y : Multiset ι → ℝ) {w v : List ι} (h : w.Perm v) :
    rhs u (words Y) w = rhs u (words Y) v := by
  rw [grouped,words,Multiset.coe_eq_coe.mpr h]
  rfl

end Stability.Moments
