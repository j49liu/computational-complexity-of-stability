import Stability.Section06.PeriodSegmentMotionPath

/-! The glued response and its inverse are jointly C¹ in time and the
transverse pair. Use the first tube coordinate as the nominal time. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Tube.Motion
open Filter Set Topology Pull Routing.Cross Segment
open Stability.Period.Section (E)
open scoped ContDiff

variable {x y : ℝ} (s : System x y) (w : List Loop)

theorem word_joint : ContDiff ℝ 1 (fun u : ℝ × E => (word s w u.1).2 u.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  rcases word_local s w z.1 with ⟨l,h⟩|⟨l,i,_,_,h⟩
  · refine ((after_smooth s l).1.contDiffAt.comp z contDiffAt_snd).congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_fst (p := z)).eventually h] with u hu
    rw [hu]
    rfl
  have hτ : ContDiffAt ℝ 1 (fun u : ℝ × E => clock w l u.1) z :=
    ((clock_smooth w l).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).contDiffAt.comp z contDiffAt_fst
  refine (response_smooth (s.based i).path (after_smooth s l).1 hτ
    (Eventually.of_forall fun _ => clock_mem _ _ _) contDiffAt_snd).congr_of_eventuallyEq ?_
  filter_upwards [(continuousAt_fst (p := z)).eventually h] with u hu
  rw [hu]
  rfl

theorem word_inverse : ContDiff ℝ 1 (fun u : ℝ × ℝ × ℝ => (word s w u.1).2.symm u.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  rcases word_local s w z.1 with ⟨l,h⟩|⟨l,i,_,_,h⟩
  · refine ((after_smooth s l).2.contDiffAt.comp z contDiffAt_snd).congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_fst (p := z)).eventually h] with u hu
    rw [hu]
    rfl
  have hτ : ContDiffAt ℝ 1 (fun u : ℝ × ℝ × ℝ => clock w l u.1) z :=
    ((clock_smooth w l).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).contDiffAt.comp z contDiffAt_fst
  refine (inverse_smooth (s.based i).path (after_smooth s l).2 hτ
    (Eventually.of_forall fun _ => clock_mem _ _ _) contDiffAt_snd).congr_of_eventuallyEq ?_
  filter_upwards [(continuousAt_fst (p := z)).eventually h] with u hu
  rw [hu]
  rfl

def columns (z : Box) : E ≃ ℝ × ℝ := (word s w z.1).2

theorem column_values : ContDiff ℝ 1 (fun z : Box => columns s w z z.2) :=
  word_joint s w

theorem column_inverse :
    ContDiff ℝ 1 (fun u : Box × ℝ × ℝ => (columns s w u.1).symm u.2) :=
  (word_inverse s w).comp (contDiff_fst.fst.prodMk contDiff_snd)

theorem column_motion {ι : Box → U} {p : U → Z} {z : Box}
    (h : ∀ᶠ u in 𝓝 z, p (ι u) = (word s w u.1).1) :
    LocalMotion ι p (fun u => columns s w u) z :=
  (word_patch s w (τ := Prod.fst) (A := columns s w) (ι := ι) (p := p) contDiffAt_fst
    (h.mono fun _ hu => Prod.ext hu rfl)).motion

theorem column_start (u v : E) :
    columns s w (0,u) v = respond s.actions v := by
  rw [columns,word_start s w (by norm_num : (0:ℝ) ≤ 1/4)]
  rfl

theorem column_end (u v : E) :
    columns s w (1,u) v = s.actions.run w (respond s.actions v) := by
  rw [columns,word_finish s w (by norm_num : (3:ℝ)/4 ≤ 1)]
  exact after_apply s w v

theorem column_stack {b : ℕ} (m : ℕ) (e : Stack.Move b) (u v : E) :
    columns s (Stack.loops m e) (1,u) v = respond s.actions (Segment.act (rho^m) e v) :=
  (column_end s _ u v).trans (respond_act s.actions m e v)

/-- Every occurrence of a letter traverses the full prescribed loop
between the two constant collars. -/
theorem covers {l : List Loop} {i : Loop} {r : List Loop}
    (hw : w = l ++ i :: r) {u : ℝ} (hu : u ∈ Picard.I) :
    ∃ t ∈ Icc (1/4:ℝ) (3/4), word s w t = play s l i u ∧ clock w l t = u := by
  have h₀ : 0 ≤ (l.length:ℝ) := Nat.cast_nonneg _
  have h₁ : (l.length:ℝ)+1 ≤ w.length := by
    exact_mod_cast (show l.length + 1 ≤ w.length by rw [hw]; simp)
  have hi := intermediate_value_Icc (f := Real.smoothTransition) zero_le_one
    Real.smoothTransition.continuous.continuousOn
  obtain ⟨z,hz,he⟩ := hi (show u ∈ Icc (Real.smoothTransition 0) (Real.smoothTransition 1) by
    simpa using hu)
  let v := (l.length:ℝ) + (z+1/2)/2
  have hv : v ∈ Icc (scale w (1/4)) (scale w (3/4)) :=
    ⟨(scale_before le_rfl).trans (by unfold v; linarith [hz.1]),
      (show v ≤ w.length by unfold v; linarith [hz.2]).trans (scale_after le_rfl)⟩
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc (f := scale w) (by norm_num : (1:ℝ)/4 ≤ 3/4)
    (by unfold scale; fun_prop) hv
  have hc : clock w l t = u := by
    rw [clock,ht',show 2*(v-l.length)-1/2 = z by unfold v; ring,he]
  refine ⟨t,ht,?_,hc⟩
  rw [← hc]
  apply word_piece s hw
  rw [ht']
  unfold v
  constructor <;> linarith [hz.1,hz.2]

end Stability.Period.Routing.Chart.Tube.Motion

namespace Stability.Period.Routing.Chart.Segment
open Filter Set Topology Pull Routing.Cross
open Stability.Period.Routing.Chart.Tube (Box)
open Stability.Period.Section (E)
open scoped ContDiff

/-- On the open port it suffices to identify the nominal chart
pointwise. All response and transfer clauses follow from the word. -/
def TubeData.of_word {x y : ℝ} (s : System x y) {b : ℕ} (m : ℕ) (e : Stack.Move b)
    {η : ℝ} {d : Success} {K : Set U} {M : Set (U × Form)} {p : U → Z}
    {ι : Box → U} {T : Set ℝ} {W : Set Box}
    (ht : IsOpen T) (hf : Icc (0:ℝ) 1 ⊆ T) (hw : IsCompact W)
    (hs : T ×ˢ port (rho^m) η e ⊆ W) (hm : MapsTo ι W K)
    (hi : ∀ z ∈ W, ContDiffAt ℝ 1 ι z)
    (hr : ∀ z ∈ W, (fderiv ℝ ι z).IsInvertible)
    (ha : ∀ z ∈ Icc (0:ℝ) 1 ×ˢ closure (port (rho^m) η e), (ι z,Tube.longitudinal ι z) ∈ M)
    (hn : ∀ z ∈ Icc (0:ℝ) 1 ×ˢ closure (port (rho^m) η e), d.Q (ι z) ≠ 0)
    (hp : ∀ z ∈ T ×ˢ port (rho^m) η e, p (ι z) = (Tube.Motion.word s (Stack.loops m e) z.1).1) :
    TubeData d K M p s.actions (rho^m) η e where
  embed := ι
  response := Tube.Motion.columns s (Stack.loops m e)
  time := T
  region := W
  opened := ht
  whole := hf
  compact := hw
  range := hs
  image := hm
  smooth := hi
  regular := hr
  frame := ha
  avoids := hn
  motion z hz := Tube.Motion.column_motion s _ (((ht.prod open_port).eventually_mem
    (show z ∈ T ×ˢ port (rho^m) η e from ⟨hf hz.1,hz.2⟩)).mono hp)
  initial u _ := Tube.Motion.column_start s _ u
  terminal u _ := Tube.Motion.column_stack s m e u

end Stability.Period.Routing.Chart.Segment
