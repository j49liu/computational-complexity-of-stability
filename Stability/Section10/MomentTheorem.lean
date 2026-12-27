import Stability.Section10.MomentProperties
import Stability.Section10.MomentOrbits
import Stability.Section10.MomentTransport

/-! # Theorem 10.1 with the compiler and all dynamical conclusions

The row representation works in every positive dimension. The second
form uses the natural-number list decoder of the classification theorems,
in which the first two coordinates are stored as a pair. -/
noncomputable section
namespace Stability.Moments.Polynomial
open Plane Endpoint.Code

variable {D : ℕ}

theorem lift_of_formula {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → Poly ι}
    (hd : 2 ≤ D) (hf : ∀ i, (f i).totalDegree ≤ D) (h₀ : original f 0 = 0)
    (hz : HasFDerivAt (𝕜 := ℝ) (original f) 0 0)
    {G : E → E} (u : E ≃L[ℝ] State ι D)
    (h : ∀ x, u (G x) = evaluated D f (u x)) : Lift D f G u := by
  obtain ⟨hs,ha,hg⟩ := stability hd hf h₀ hz
  obtain ⟨s,a,g⟩ := coordinates u h
  refine ⟨h,u.injective ?_,s.trans hs,a.trans ha,fun hi => g.trans (hg hi),
    fun hi => transport_bounds u h (forward hd hf h₀ hi),?_,?_⟩
  · rw [h,map_zero,equilibrium hf h₀]
  · intro x hx
    apply (equilibrium_iff hd hf).mp
    rw [← h,hx,map_zero]
  intro x v hv T ht he
  obtain ⟨hp,hr⟩ := return_projection hd hf (map_flow u h x v hv) ht (congrArg u he)
  exact ⟨hr.1,hr.2,hp⟩

theorem quadratic_lift {n : ℕ} (hn : 0 < n) (hd : 2 ≤ D) :
    ∃ (m : ℕ) (_ : m = (n+D).choose D - 1) (e : Coord (Fin n) D ≃ Fin m)
      (g : Endpoint.Code.Field n → Endpoint.Code.Field m), Primrec g ∧
    ∀ f, (∀ i, (system f i).totalDegree ≤ D) → original (system f) 0 = 0 →
      HasFDerivAt (𝕜 := ℝ) (original (system f)) 0 0 →
      (∀ i, (system (g f) i).totalDegree ≤ 2) ∧ (∃ i, (system (g f) i).totalDegree = 2) ∧
      Lift D (system f) (original (system (g f))) (changeIndex e) := by
  let e := Fintype.equivFin (Coord (Fin n) D)
  obtain ⟨g,hg,h⟩ := primitive_rows e
  refine ⟨_,by rw [dimension,Fintype.card_fin],e,g,hg,fun f hf h₀ hz => ?_⟩
  have he (i) : (system (g f) (e i)).totalDegree = (compile D (system f) i).totalDegree := by
    rw [h]
    exact MvPolynomial.totalDegree_renameEquiv e _
  refine ⟨?_,⟨_,(he _).trans (degree_of_zero_derivative hd hz ⟨0,hn⟩)⟩,
    lift_of_formula hd hf h₀ hz _ (reindex e _ (h f))⟩
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  exact (he j).trans_le (quadratic _ _ _)

theorem encoded_lift (n : ℕ) (hd : 2 ≤ D) :
    ∃ (m : ℕ) (_ : m+2 = (n+2+D).choose D - 1) (e : Coord (Fin (n+2)) D ≃ Fin (m+2))
      (g : ℕ → ℕ), Primrec g ∧ ∀ i,
    (∀ a, (rows n i a).totalDegree ≤ D) → Stability.Poly.field n i 0 = 0 →
    HasFDerivAt (𝕜 := ℝ) (Stability.Poly.field n i) 0 0 →
    Stability.Poly.Domain m 2 (g i) ∧ Lift D (rows n i) (Stability.Poly.field m (g i)) (numbering e) := by
  obtain ⟨m,hm,⟨e⟩⟩ := lift_size n hd
  obtain ⟨g,hg,h⟩ := primitive_lists e
  refine ⟨m,hm,e,g,hg,fun i hf h₀ hz => ?_⟩
  have h₁ := zero_input h₀
  have h₂ := flat_input hz
  exact ⟨output_domain e hd hf h₁ h₂ (h i),
    lift_of_formula hd hf h₁ h₂ _ (same_field e (h i))⟩

end Stability.Moments.Polynomial
