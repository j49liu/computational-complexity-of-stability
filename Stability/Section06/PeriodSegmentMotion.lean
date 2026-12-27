import Stability.Section06.PeriodSegmentMotionPatch
import Stability.Section06.PeriodSegmentSlice
import Stability.Section06.PeriodSegmentPullSmooth

/-! Begin a loop with the response of any completed prefix. All these
incoming responses and their inverses are smooth. At the end of a stack
word the response is exactly the one required by the arrival site. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Tube.Motion
open Filter Topology Set Pull Routing.Cross Segment
open Stability.Period.Section (E)
open scoped ContDiff

variable {x y : ℝ} (s : System x y)

def after (w : List Loop) : E ≃ ℝ × ℝ :=
  w.foldl (fun B i => step s i B 1) (encoding s.actions)

@[simp] theorem after_nil : after s [] = encoding s.actions := rfl

@[simp] theorem after_append (w : List Loop) (i : Loop) :
    after s (w ++ [i]) = step s i (after s w) 1 := by simp [after]

theorem after_apply (w : List Loop) (u : E) :
    after s w u = s.actions.run w (respond s.actions u) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w i ih =>
    rw [after_append,step_one,ih,Actions.run_append]
    rfl

theorem after_stack {b : ℕ} (m : ℕ) (e : Stack.Move b) (u : E) :
    after s (Stack.loops m e) u = respond s.actions (Segment.act (rho^m) e u) :=
  (after_apply _ _ _).trans (respond_act _ _ _ _)

theorem after_smooth (w : List Loop) :
    ContDiff ℝ 1 (after s w) ∧ ContDiff ℝ 1 (after s w).symm := by
  induction w using List.reverseRecOn with
  | nil =>
    constructor
    · change ContDiff ℝ 1 (respond s.actions)
      unfold respond Stack.response Actions.code
      simp only [Function.comp_apply]
      fun_prop
    exact (readback_smooth s.actions).of_le (by simp)
  | append_singleton w i ih =>
    rw [after_append]
    have ht {X : Type} [TopologicalSpace X] (z : X) :
        ∀ᶠ _ in 𝓝 z, (1:ℝ) ∈ Picard.I :=
      Eventually.of_forall fun _ => right_mem_Icc.mpr zero_le_one
    exact ⟨contDiff_iff_contDiffAt.mpr fun z =>
      response_smooth (s.based i).path ih.1 (τ := fun _ => 1) contDiffAt_const (ht z) contDiffAt_id,
      contDiff_iff_contDiffAt.mpr fun z =>
      inverse_smooth (s.based i).path ih.2 (τ := fun _ => 1) contDiffAt_const (ht z) contDiffAt_id⟩

variable {ι : Box → U} {p : U → Z} {A : Box → E ≃ ℝ × ℝ} {z : Box} {τ : Box → ℝ}

theorem Patch.prefix_loop (w : List Loop) (i : Loop) (hτ : ContDiffAt ℝ 1 τ z)
    (h : ∀ᶠ u in 𝓝 z, τ u ∈ Picard.I ∧ p (ι u) = Motion.loop s i (τ u) ∧
      A u = step s i (after s w) (τ u)) : Patch ι p A z :=
  Patch.loop s i _ (after_smooth s w).1 (after_smooth s w).2 hτ h

theorem Patch.prefix_constant (w : List Loop) {b : Z} (hc : OnCurves b) (hs : b ∈ Surface)
    (h : ∀ᶠ u in 𝓝 z, p (ι u) = b ∧ A u = after s w) : Patch ι p A z :=
  Patch.constant hc hs _ (after_smooth s w).1 (after_smooth s w).2 h

end Stability.Period.Routing.Chart.Tube.Motion
