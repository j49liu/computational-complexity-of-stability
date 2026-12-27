import Stability.Section06.PeriodSegmentEmbedding
import Stability.Section06.PeriodSegmentMotionTube

/-! # Running a word before reaching the inspection plane

The running part occupies the interval between 1/64 and 3/64.
The loop response has finished when the passage leaves its first
vertical arm. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Metric Stack Angle Routing.Cross
open Stability.Period.Section (E)
open Stability.Period.Routing.Chart.Tube (Box)
variable {b : ℕ} {R η : ℝ} {e : Move b}

open Tube.Motion Filter Topology
namespace WireEmbedding
variable {I A : Type} {p : Wire.Block I A} {f : Transfer.Letter I A ≃ Letter b}
  {m : ℕ} {x y : ℝ} {s : Pull.System x y} {K N : Set U}
  {T : Set (U × Form)} {d : Success} {r : U → Z}
  {X Y : U → ℝ} {v : WireEmbedding p f (rho^m) η}

def early (s : Pull.System x y) (w : List Loop) (z : Box) := word s w (16*z.1)

theorem early_inverse (s : Pull.System x y) (w : List Loop) :
    ContDiff ℝ 1 (fun u : Box × ℝ × ℝ => (early s w u.1).2.symm u.2) :=
  (word_inverse s w).comp (f := fun u : Box × ℝ × ℝ => (16*u.1.1,u.2)) (by fun_prop)

theorem early_joint (s : Pull.System x y) (w : List Loop) :
    ContDiff ℝ 1 (fun z : Box => (early s w z).2 z.2) :=
  (word_joint s w).comp (f := fun z : Box => (16*z.1,z.2)) (by fun_prop)

theorem early_motion (s : Pull.System x y) (w : List Loop) {ι : Box → U} {z : Box}
    (h : ∀ᶠ u in 𝓝 z, r (ι u) = (early s w u).1) :
    Tube.LocalMotion ι r (fun u => (early s w u).2) z :=
  (word_patch s w (τ := fun z => 16*z.1) (A := fun u => (early s w u).2)
    (ι := ι) (p := r) (by fun_prop) (h.mono fun _ hu => Prod.ext hu rfl)).motion

theorem early_end (s : Pull.System x y) (m : ℕ) (e : Move b) (u v : E) :
    (early s (loops m e) (1,u)).2 v = respond s.actions (act (rho^m) e v) := by
  rw [early,word_finish s _ (by norm_num : 3/4 ≤ 16*((1,u) : Box).1)]
  exact after_stack s m e v

theorem before_plane (v : WireEmbedding p f (rho^m) η) (s : Pull.System x y)
    (j : WireEdge p) (w : List Loop) (z : Box)
    (hz : (early s w z).1 ≠ basepoint x y) :
    7/32 < v.embed j z 2 ∧ v.embed j z 2 < 21/32 := by
  have ht : 1/4 < 16*z.1 := by
    by_contra! h
    apply hz
    rw [early,word_start s w h]
    rfl
  have hu : 16*z.1 < 3/4 := by
    by_contra! h
    apply hz
    rw [early,word_finish s w h]
    rfl
  have he : v.embed j z 2 = 14*z.1 := v.height j _ (by linarith : z.1 ≤ 1/14) z.2
  constructor <;> linarith

theorem early_covers (s : Pull.System x y) (w : List Loop)
    {l : List Loop} {i : Loop} {k : List Loop} (hw : w = l ++ i :: k)
    {u : ℝ} (hu : u ∈ Picard.I) :
    ∃ t ∈ Icc (1/64:ℝ) (3/64), ∀ a : E, early s w (t,a) = play s l i u := by
  obtain ⟨v,hv,hv',_⟩ := covers s w hw hu
  refine ⟨v/16,⟨by linarith [hv.1],by linarith [hv.2]⟩,fun a => ?_⟩
  change word s w (16 * (v/16)) = _
  rw [show 16 * (v/16) = v by ring,hv']

end WireEmbedding

end Stability.Period.Routing.Chart.Segment
