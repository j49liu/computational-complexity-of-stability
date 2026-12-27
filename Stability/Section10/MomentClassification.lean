import Stability.Section10.MomentLists
import Stability.Section11.EndpointTableDegree

/-! # Theorem 10.1 on natural-number input and output codes

The index n in the list representation counts coordinates after the
first pair. The input degree is an upper bound, so cancellation and
repeated monomials are allowed. -/
noncomputable section
namespace Stability.Moments.Polynomial
open Plane Pad Power Stability.Endpoint.Code
variable {n m D : ℕ}

variable {i j : ℕ} (e : Coord (Fin (n+2)) D ≃ Fin (m+2))

def numbering : Power.Space m ≃L[ℝ] State (Fin (n+2)) D :=
  (sep m).symm.toContinuousLinearEquiv.trans (changeIndex e)

theorem same_field (h : ∀ l, rows m j (e l) = MvPolynomial.rename e (compile D (rows n i) l))
    (x : Power.Space m) :
    numbering e (Stability.Poly.field m j x) = evaluated D (rows n i) (numbering e x) := by
  change changeIndex e ((sep m).symm _) = _
  rw [original_rows]
  exact reindex e _ h _

theorem output_domain (hd : 2 ≤ D) (hf : ∀ a, (rows n i a).totalDegree ≤ D)
    (h₀ : original (rows n i) 0 = 0) (hz : HasFDerivAt (𝕜 := ℝ) (original (rows n i)) 0 0)
    (h : ∀ l, rows m j (e l) = MvPolynomial.rename e (compile D (rows n i) l)) :
    Stability.Poly.Domain m 2 j := by
  have hdg (l) : (rows m j (e l)).totalDegree = (compile D (rows n i) l).totalDegree := by
    rw [h]
    exact MvPolynomial.totalDegree_renameEquiv e _
  refine ⟨(numbering e).injective ?_,(exactDegree_iff _ (by decide : 0 < 2)).mpr ⟨?_,?_⟩⟩
  · rw [same_field e h,map_zero,equilibrium hf h₀]
  · intro a
    obtain ⟨l,rfl⟩ := e.surjective a
    exact (hdg l).trans_le (quadratic _ _ _)
  exact ⟨_,(hdg _).trans (degree_of_zero_derivative hd hz 0)⟩

theorem list_lift (n : ℕ) (hd : 2 ≤ D) :
    ∃ m : ℕ, m+2 = (n+2+D).choose D - 1 ∧ ∃ g : ℕ → ℕ, Primrec g ∧ ∀ i,
      (∀ a, (rows n i a).totalDegree ≤ D) → Stability.Poly.field n i 0 = 0 →
      HasFDerivAt (𝕜 := ℝ) (Stability.Poly.field n i) 0 0 →
      Stability.Poly.Domain m 2 (g i) ∧
      (ODE.LS (Stability.Poly.field m (g i)) ↔ ODE.LS (Stability.Poly.field n i)) ∧
      (ODE.LAS (Stability.Poly.field m (g i)) ↔ ODE.LAS (Stability.Poly.field n i)) ∧
      (Inward D (rows n i) →
        (ODE.GAS (Stability.Poly.field m (g i)) ↔ ODE.GAS (Stability.Poly.field n i))) := by
  obtain ⟨m,hm,⟨e⟩⟩ := lift_size n hd
  obtain ⟨g,hg,h⟩ := primitive_lists e
  refine ⟨m,hm,g,hg,fun i hf h₀ hz => ?_⟩
  have h₁ := zero_input h₀
  have h₂ := flat_input hz
  obtain ⟨ls,las,gas⟩ := stability hd hf h₁ h₂
  obtain ⟨x,y,z⟩ := coordinates (sep n).symm.toContinuousLinearEquiv (original_rows n i)
  obtain ⟨u,v,w⟩ := coordinates (numbering e) (same_field e (h i))
  exact ⟨output_domain e hd hf h₁ h₂ (h i),u.trans (ls.trans x.symm),
    v.trans (las.trans y.symm),fun hi => w.trans ((gas hi).trans z.symm)⟩

end Stability.Moments.Polynomial
