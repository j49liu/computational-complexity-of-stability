import Stability.AppendixA.PanelRows

/-! Exact columns and the spare cell test, including a display of length zero. -/
namespace Stability.Panel
open Logical Unary


variable {m n : ℕ} {H : Type}

theorem block_fits (m n : ℕ) (H : Type) (w : List Bit) :
    Transfer.Fits n (block m H w) ↔ w.length+1 < n := by
  constructor
  · intro h
    simpa [Transfer.tracks,block,mem,Logical.pack,bundle] using h (some (.bank false 0))
  intro h i
  cases i with
  | none => simpa [Transfer.tracks,block,mem] using (show 0 < n by omega)
  | some z =>
    cases z with
    | temp => simpa [Transfer.tracks,block,mem,Logical.pack] using (show 0 < n by omega)
    | bank b j =>
      cases b <;> by_cases hj : j = 0 <;>
        simp [Transfer.tracks,block,mem,Logical.pack,bundle,hj] <;> omega

theorem block_columns (w : List Bit) (k : ℕ) :
    Transfer.columns (Transfer.tracks (block m H w)) (w.length+k+1) =
      floor :: (w.map cell ++ List.replicate k gap) := by
  rw [Transfer.columns,List.range_succ_eq_map,List.map_cons,floor_eq,List.map_map]
  congr 1
  refine List.ext_getElem (by simp) ?_
  intro i hi _
  simp only [List.length_map,List.length_range] at hi
  rw [List.getElem_map,Function.comp_apply,List.getElem_range,entry_eq]
  by_cases hl : i < w.length
  · rw [List.getElem_append_left (by simpa),List.getElem_map,List.getElem?_eq_getElem hl]
    rfl
  rw [List.getElem_append_right (by simpa using le_of_not_gt hl),
    List.getElem_replicate,List.getElem?_eq_none (le_of_not_gt hl)]
  rfl

def written (x j : ℕ) := ticks x ++ none :: (ticks j ++ none :: ticks j)

theorem start_block (m : ℕ) (H : Type) (x : ℕ) : start m H x = block m H (ticks x) := by
  rw [start_eq]
  simp [header,block,ticks]

theorem panel_block (m : ℕ) (H : Type) (x j : ℕ) :
    mem m H (pair x j) [none] [] = block m H (written x j) := by
  simp [block,written,pair,header,ticks]

theorem start_fits (m : ℕ) (H : Type) (x n : ℕ) :
    Transfer.Fits n (start m H x) ↔ x+1 < n := by
  rw [start_block,block_fits]
  simp [ticks]

theorem prepared (x j : ℕ) :
    (prepare m H).Executes (5*j+6) (visible m H x j) (block m H (written x j)) := by
  rw [← panel_block]
  exact prepares _ _


end Stability.Panel

