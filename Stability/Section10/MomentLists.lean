import Stability.Section10.MomentPrinter
import Stability.Section10.MomentCoordinates

/-! # Primitive recursion on natural-number codes of polynomial lists -/
noncomputable section
namespace Stability.Moments.Polynomial
open Plane Pad Power Stability.Endpoint.Code
variable {n m D : ℕ}

theorem primitive_lists (e : Coord (Fin (n+2)) D ≃ Fin (m+2)) :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ i j,
      rows m (g i) (e j) = MvPolynomial.rename e (compile D (rows n i) j) := by
  obtain ⟨a,ha,hs⟩ := primitive_rows e
  refine ⟨fun i => Stability.Poly.encode (toTable (a (Endpoint.Code.ofTable
    (Stability.Poly.decode n i)))),?_,fun i j => ?_⟩
  · exact (Stability.Poly.encode_pr _).comp ((toTable_pr _).comp
      (ha.comp ((ofTable_pr _).comp (Stability.Poly.decode_pr _))))
  rw [rows,Stability.Poly.decode_encode,system_toTable]
  exact hs _ j

theorem zero_input {i : ℕ} (h : Stability.Poly.field n i 0 = 0) :
    original (rows n i) 0 = 0 := by
  simpa [h] using (original_rows n i 0).symm

theorem flat_input {i : ℕ}
    (h : HasFDerivAt (𝕜 := ℝ) (Stability.Poly.field n i) 0 0) :
    HasFDerivAt (𝕜 := ℝ) (original (rows n i)) 0 0 := by
  let u := (sep n).toContinuousLinearEquiv
  have he : original (rows n i) = u.symm ∘ Stability.Poly.field n i ∘ u := by
    funext x
    simp only [Function.comp_apply,u]
    simpa using (original_rows n i (sep n x)).symm
  rw [he]
  have hd : HasFDerivAt (𝕜 := ℝ) (Stability.Poly.field n i) 0 (u 0) := by rwa [map_zero]
  simpa using u.symm.toContinuousLinearMap.hasFDerivAt.comp 0
    (hd.comp 0 u.toContinuousLinearMap.hasFDerivAt)

theorem lift_size (n : ℕ) (hd : 2 ≤ D) :
    ∃ m : ℕ, m+2 = (n+2+D).choose D - 1 ∧
      Nonempty (Coord (Fin (n+2)) D ≃ Fin (m+2)) := by
  let I := Coord (Fin (n+2)) D
  have inj : Function.Injective (unit (ι := Fin (n+2)) hd) := by
    intro i j h
    have h' := congrArg (fun p : I => p.val.index) h
    simpa [unit,coord] using h'
  have h := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin] at h
  have eq := dimension (Fin (n+2)) D
  rw [Fintype.card_fin] at eq
  refine ⟨Fintype.card I - 2,?_,⟨Fintype.equivFinOfCardEq ?_⟩⟩ <;> unfold I <;> omega

end Stability.Moments.Polynomial
