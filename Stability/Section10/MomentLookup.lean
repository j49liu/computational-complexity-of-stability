import Stability.Section10.MomentSubstitute
import Stability.Section10.MomentEnum
import Stability.Section10.MomentNumber

/-! Sorting gives a canonical name for each new coordinate.
The empty word gives one. An unsuccessful lookup has index equal to
the table length, whose polynomial interpretation is zero. -/
noncomputable section
namespace Stability.Moments.Polynomial.Raw
open Scalar.Numeric QE

open MvPolynomial
variable {n D : ℕ} {L : Table} {e : Coord (Fin n) D ≃ Fin L.length} {u : Lookup}

def lookup (L : Table) (w : List ℕ) : Row :=
  if w = [] then QE.one else QE.ind (locate L w.mergeSort)

theorem lookup_pr : Primrec₂ lookup :=
  (Primrec.ite (Primrec.eq.comp .snd (.const [])) (.const _)
    (ind_pr.comp (locate_pr.comp .fst (sort_pr.comp .snd)))).to₂

theorem missing {w : List ℕ} (hw : w ≠ []) (h : w.mergeSort ∉ L) :
    poly L.length (lookup L w) = 0 := by
  rw [lookup,ite_eq_right hw,poly_ind,locate,List.idxOf_eq_length_iff.mpr h,atom_ge le_rfl]

theorem correct (n D : ℕ) :
    ∃ e : Coord (Fin n) D ≃ Fin (table n D).length, Correct lookup (L := table n D) e := by
  have hd := table_nodup n D
  obtain ⟨e,he⟩ := numbering_exists (n := n) (D := D) hd (fun w => mem_table)
  refine ⟨e,he,?_,?_⟩
  · intro w m hm
    have hc : w.length = m.card := by simpa using congrArg Multiset.card hm.symm
    by_cases hz : w = []
    · have hm₀ := Multiset.card_eq_zero.mp (show m.card = 0 by rw [← hc,hz]; rfl)
      simp [lookup,hz,hm₀,variableOf]
    have h₀ : m ≠ 0 := by
      intro heq
      exact hz (List.length_eq_zero_iff.mp (by rw [hc,heq]; rfl))
    by_cases hb : m.card ≤ D
    · let t := coord m hb h₀
      have hp := (mem_table.mp ((table n D).get_mem (e t))).2.2.2
      have hloc := locate_sorted hd (e t) hp (hm.symm.trans (he t).symm)
      rw [lookup,ite_eq_right hz,poly_ind,hloc,atom_val,variableOf,dite_eq_right h₀,dite_eq_left hb,rename_X]
    rw [variableOf,dite_eq_right h₀,dite_eq_right hb,map_zero]
    apply missing hz
    intro ht
    exact hb (by simpa only [List.length_mergeSort,hc] using (mem_table.mp ht).2.1)
  intro w i hi hn
  apply missing (List.ne_nil_of_mem hi)
  exact fun ht => hn.not_gt ((mem_table.mp ht).2.2.1 i (List.mem_mergeSort.mpr hi))

end Stability.Moments.Polynomial.Raw
