import Stability.Section11.AverageWords

/-! A coefficient for each ordered tuple of coordinates represents
exactly the partial sums of real formal multilinear series. -/
noncomputable section
namespace Stability.Average.Words
open Plane Pad Power
variable {n : ℕ}

def coord (i : Letter n) : Space n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (sep n).symm.toContinuousLinearEquiv.toContinuousLinearMap
def basis (i : Letter n) : Space n := sep n (Pi.single i 1)

theorem coord_apply (i : Letter n) (x : Space n) : coord i x = (sep n).symm x i := rfl

theorem resolve (x : Space n) : (∑ i, coord i x • basis i) = x := by
  apply (sep n).symm.injective
  rw [map_sum]
  funext j
  rw [Finset.sum_apply]
  simp [basis,coord_apply,Pi.single_apply]

def wordValue (w : Word n) (x : Space n) := (w.map (fun i => coord i x)).prod

def expr (c : Scalars n) (m : ℕ) (x : Space n) :=
  ((through n m).map fun w => wordValue w x * c w).sum

theorem word_ofFn {d : ℕ} (u : Fin d → Letter n) (x : Space n) :
    wordValue (List.ofFn u) x = ∏ j, coord (u j) x := by
  rw [wordValue,List.map_ofFn,List.prod_ofFn]
  rfl

abbrev Series (n : ℕ) := FormalMultilinearSeries ℝ (Space n) ℝ

def form (c : Scalars n) : Series n :=
  fun d => ∑ u : Fin d → Letter n,
    ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin d) ℝ).compContinuousLinearMap
      (fun i => coord (u i))).smulRight (c (List.ofFn u))

theorem partial_form (c : Scalars n) (m : ℕ) :
    (form c).partialSum (m+1) = expr c m := by
  funext x
  rw [expr,through_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [form,sum_apply]
  apply Finset.sum_congr rfl
  intro u _
  rw [word_ofFn]
  rfl

def letterList (s : Σ d, Fin d → Letter n) : Word n := List.ofFn s.2

theorem letterList_injective : Function.Injective (letterList (n := n)) := by
  rintro ⟨d,u⟩ ⟨e,v⟩ h
  exact List.ofFn_inj'.mp h

def coefficients (p : Series n) : Scalars n :=
  Function.extend letterList (fun s => p s.1 (fun i => basis (s.2 i))) 0

theorem coefficients_spec (p : Series n) {d : ℕ} (u : Fin d → Letter n) :
    coefficients p (List.ofFn u) = p d (fun i => basis (u i)) :=
  letterList_injective.extend_apply _ _ ⟨d,u⟩

theorem partial_coefficients (p : Series n) (m : ℕ) :
    p.partialSum (m+1) = expr (coefficients p) m := by
  funext x
  rw [expr,through_sum]
  apply Finset.sum_congr rfl
  intro d _
  have hs := (p d).map_sum (α := fun _ => Letter n)
    (fun (_ : Fin d) i => coord i x • basis i)
  simp only [resolve] at hs
  refine hs.trans (Finset.sum_congr rfl ?_)
  intro u _
  rw [word_ofFn,coefficients_spec]
  exact (p d).map_smul_univ (fun i => coord (u i) x) (fun i => basis (u i))

end Stability.Average.Words
