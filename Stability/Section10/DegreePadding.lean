import Stability.Section10.DegreeLists
import Stability.Section10.DegreeShear
import Stability.Section10.DegreeTransfer
import Stability.Section01.Dimension

/-! # Passing from degree two to every prescribed degree

The dimension increase is two independently of the degree. Further
linear sinks attain every larger dimension without changing the degree. -/
noncomputable section
namespace Stability.DegreePad
open Plane Pad Power Scalar Rates
variable {n m d D : ℕ}

def splitPair (n : ℕ) : Space (n+2) ≃L[ℝ] Pair (Space n) :=
  (Padding.split (n+1)).trans ((Padding.split n).prodCongr (ContinuousLinearEquiv.refl ℝ _))

theorem formula (n d e : ℕ) (x : Space (n+2)) :
    splitPair n (Poly.field (n+2) (index n d e) x) =
      pair d (Poly.field n e) (splitPair n x) := by
  change (Padding.split n (Padding.split (n+1) _).1,(Padding.split (n+1) _).2) = _
  rw [conjugate]
  exact Prod.ext (Padding.conjugate _ _) rfl

theorem preserves (n e : ℕ) (hd : 2 ≤ d) :
    Preserves (Poly.field (n+2) (index n d e)) (Poly.field n e) := by
  apply (Preserves.linear (splitPair n) (formula n d e)).trans
  have hp : Preserves (pair d (Poly.field n e))
      (Pad.field 1 (Pad.field 1 (Poly.field n e))) :=
    Preserves.homeomorph (shear _ d) (shear_zero hd)
      (fun _ _ h => shear_solves hd h) (fun _ _ h => unshear_solves hd h)
  exact hp.trans ((Preserves.sink _).trans (Preserves.sink _))

theorem next (n e : ℕ) :
    Preserves (Poly.field (n+1) (Padding.index n e)) (Poly.field n e) := by
  simp only [Poly.field,Padding.index,Poly.decode_encode]
  exact (Preserves.linear (Padding.split n) (Padding.conjugate _)).trans (Preserves.sink _)

theorem padding (hm : n+2 ≤ m) (hd : 2 ≤ d) :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ i, Poly.Domain n 2 i →
      Poly.Domain m d (g i) ∧ Preserves (Poly.field m (g i)) (Poly.field n i) := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨_,index_pr n d,fun i hi => ⟨valid hd hi,preserves _ _ hd⟩⟩
  | succ j _ ih =>
    obtain ⟨g,hg,h⟩ := ih
    refine ⟨_,(Padding.index_pr j).comp hg,fun i hi => ?_⟩
    exact ⟨Padding.valid hd (h i hi).1,(next j (g i)).trans (h i hi).2⟩

end Stability.DegreePad
