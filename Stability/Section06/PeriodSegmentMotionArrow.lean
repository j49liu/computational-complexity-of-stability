import Stability.Section06.PeriodSegmentPullMotion

/-! The transport at a variable time is an affine equivalence.
We use actual solutions of the original equation to differentiate
the transport, including at both ends of the clock interval. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Tube.Motion
open Filter Topology Set Pull
open Stability.Period.Section (E)

variable {q : Param ℝ} (hq : q.path) {t : ℝ}

def chart (q : Param ℝ) (t : ℝ) : Z
  | .angle => q.u t
  | .base => q.V t
  | .radius₁ => q.r t
  | .ordinate₁ => q.y t
  | .radius₂ => q.R t
  | .ordinate₂ => q.Y t

@[simp] theorem coords_chart (q : Param ℝ) : coords (chart q) = q := rfl

private theorem restricted (hq : q.path) (ht : t ∈ Picard.I) :
    Law.Regular ((q.comp (Param.line 0 t)).law 1) :=
  Param.regular (Param.subpath hq (left_mem_Icc.mpr zero_le_one) ht)

def arrow (t : ℝ) : Arrow := by
  classical
  exact if ht : t ∈ Picard.I then (restricted hq ht).affine.choose else Arrow.id

theorem arrow_solution (ht : t ∈ Picard.I) {x y : ℝ → ℝ}
    (hs : Law.Solves (q.law 1) x y) : (arrow hq t).act (x 0,y 0) = (x t,y t) := by
  rw [arrow,dite_eq_left ht]
  symm
  apply (restricted hq ht).affine.choose_spec _ _ |>.mp
  have h₀ : (0:ℝ) ∈ Picard.I := left_mem_Icc.mpr zero_le_one
  simpa [Param.line] using Param.reparam hq hs
    (fun s _ => ((Param.line_smooth 0 t s).differentiableAt (by norm_num)))
    (Param.line_mem h₀ ht)

theorem solves (u : ℝ × ℝ) :
    ∃ v : ℝ → ℝ × ℝ, v 0 = u ∧
      Law.Solves (q.law 1) (fun t => (v t).1) (fun t => (v t).2) ∧
      ∀ t ∈ Picard.I, v t = (arrow hq t).act u := by
  obtain ⟨x,y,hx,hy,hs⟩ := (Param.regular hq).exists_solution u.1 u.2
  refine ⟨fun t => (x t,y t),Prod.ext hx hy,hs,fun t ht => ?_⟩
  simpa only [hx,hy,Prod.mk.eta] using (arrow_solution hq ht hs).symm

@[simp] theorem start (u : ℝ × ℝ) : (arrow hq 0).act u = u := by
  obtain ⟨_,h,_,he⟩ := solves hq u
  exact (he _ (left_mem_Icc.mpr zero_le_one)).symm.trans h

theorem finish (u : ℝ × ℝ) : Law.Carries (q.law 1) u ((arrow hq 1).act u) := by
  obtain ⟨v,h,hs,he⟩ := solves hq u
  exact ⟨fun t => (v t).1,fun t => (v t).2,h,he _ (right_mem_Icc.mpr zero_le_one),hs⟩

def response (A : E ≃ ℝ × ℝ) (t : ℝ) : E ≃ ℝ × ℝ where
  toFun x := (arrow hq t).act (A x)
  invFun y := A.symm ((arrow hq t).undo y)
  left_inv x := by dsimp only; rw [(arrow hq t).left (A x),Equiv.symm_apply_apply]
  right_inv y := by dsimp only; rw [Equiv.apply_symm_apply,(arrow hq t).right y]

@[simp] theorem response_start (A : E ≃ ℝ × ℝ) : response hq A 0 = A :=
  Equiv.ext fun x => start hq (A x)

end Stability.Period.Routing.Chart.Tube.Motion
