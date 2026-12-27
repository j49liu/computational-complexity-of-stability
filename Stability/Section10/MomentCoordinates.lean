import Stability.Section10.MomentStability
import Stability.Section11.EndpointTables

/-! # Stability under a linear change of coordinates -/
noncomputable section
namespace Stability.Moments
open Plane
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {f : E → E} {g : H → H}

theorem map_flow (u : E ≃L[ℝ] H) (h : ∀ x, u (f x) = g (u x))
    (x : E) (v : ℝ → E) (h₁ : ODE.Solves f x v) : ODE.Solves g (u x) (u ∘ v) := by
  refine ⟨congrArg u h₁.1,fun t ht => ?_⟩
  change HasDerivWithinAt (u ∘ v) (g (u (v t))) (Set.Ici 0) t
  rw [← h]
  exact u.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (h₁.2 t ht)

theorem coordinates (u : E ≃L[ℝ] H) (h : ∀ x, u (f x) = g (u x)) :
    (ODE.LS f ↔ ODE.LS g) ∧ (ODE.LAS f ↔ ODE.LAS g) ∧ (ODE.GAS f ↔ ODE.GAS g) := by
  have hr (y : H) : u.symm (g y) = f (u.symm y) := by
    rw [← u.apply_symm_apply y,← h,u.symm_apply_apply,u.symm_apply_apply]
  have a := push (f := f) (g := g) u.toHomeomorph (map_zero u) (map_flow u h) (map_flow _ hr)
  have b := push (f := g) (g := f) u.symm.toHomeomorph (map_zero u.symm)
    (map_flow _ hr) (map_flow u h)
  exact ⟨⟨a.1,b.1⟩,⟨a.2.1,b.2.1⟩,⟨a.2.2,b.2.2⟩⟩

namespace Polynomial
open Pad Power Stability.Endpoint.Code
variable {n m D : ℕ}

def rows (n e : ℕ) := system (Endpoint.Code.ofTable (Stability.Poly.decode n e))

theorem original_rows (n e : ℕ) (x : Power.Space n) :
    (sep n).symm (Stability.Poly.field n e x) = original (rows n e) ((sep n).symm x) := by
  funext i
  exact realization _ x i

def changeIndex (e : Coord (Fin n) D ≃ Fin m) :
    (Fin m → ℝ) ≃L[ℝ] State (Fin n) D :=
  (LinearEquiv.funCongrLeft ℝ ℝ e).toContinuousLinearEquiv

theorem reindex (e : Coord (Fin n) D ≃ Fin m) (f : Fin n → Poly (Fin n))
    {g : Fin m → Poly (Fin m)}
    (h : ∀ j, g (e j) = MvPolynomial.rename e (compile D f j)) (x : Fin m → ℝ) :
    changeIndex e (original g x) = evaluated D f (changeIndex e x) := by
  funext j
  change read x (g (e j)) = read (x ∘ e) (compile D f j)
  rw [h]
  exact MvPolynomial.eval₂Hom_rename _ _ _ _

end Polynomial
end Stability.Moments
