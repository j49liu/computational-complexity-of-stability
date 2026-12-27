import Stability.Section06.PeriodSegmentPull

/-! The transverse decoder uses the inverse response only at the
nominal output and the short connector only on its diagonal. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Stack Routing.Cross
open Stability.Period.Section (E)
open Stability.Period.Routing.Chart.Tube (Box)
open scoped ContDiff

theorem readback_smooth (a : Actions) :
    ContDiff ℝ ∞ (fun x : ℝ × ℝ => pair (Stack.readback a x)) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [pair,Stack.readback,Actions.decode] <;> fun_prop

theorem decoder_smooth {ι : Box → U} {p : U → Z} {A : Box → E ≃ ℝ × ℝ}
    {z : Box} {X Y : U → ℝ}
    (hi : ContDiffAt ℝ 1 ι z) (hp : ContDiffAt ℝ 1 p (ι z))
    (ha : ContDiffAt ℝ 1 (fun w : Box × ℝ × ℝ => (A w.1).symm w.2)
      (z,X (ι z),Y (ι z)))
    (hu : ContDiffAt ℝ 1 (fun w : Z × Z × ℝ × ℝ => undo w.1 w.2.1 w.2.2)
      (p (ι z),p (ι z),X (ι z),Y (ι z))) :
    ContDiffAt ℝ 1 (decoder ι p A) (Tube.input (Tube.center ι p X Y z)) := by
  let u : Tube.Data := (z,p (ι z),X (ι z),Y (ι z))
  let y (w : Tube.Data) := undo (p (ι w.1)) w.2.1 w.2.2
  have hy : ContDiffAt ℝ 1 y u :=
    hu.comp u (f := fun w : Tube.Data => (p (ι w.1),w.2))
      (((hp.comp z hi).comp u contDiffAt_fst).prodMk contDiffAt_snd)
  have he : y u = (X (ι z),Y (ι z)) := undo_self _ _
  rw [← he] at ha
  exact (ha.comp u (f := fun w : Tube.Data => (w.1,y w))
    (contDiffAt_fst.prodMk hy)).sub contDiffAt_fst.snd

theorem TubeData.decoder_smooth {b : ℕ} {R η : ℝ} {e : Move b}
    {K : Set U} {M : Set (U × Form)} {d : Success}
    {p : U → Z} {a : Actions} {X Y : U → ℝ}
    (f : TubeData d K M p a R η e) (hg : Tube.Smooth K p X Y)
    (ha : ∀ z ∈ f.region, ContDiffAt ℝ 1 (fun w : Box × ℝ × ℝ => (f.response w.1).symm w.2)
      (z,X (f.embed z),Y (f.embed z)))
    (hu : ∀ x ∈ K, ContDiffAt ℝ 1 (fun w : Z × Z × ℝ × ℝ => undo w.1 w.2.1 w.2.2)
      (p x,p x,X x,Y x)) :
    ∀ z ∈ f.region, ContDiffAt ℝ 1 (decoder f.embed p f.response)
      (Tube.input (Tube.center f.embed p X Y z)) :=
  fun z hz => Segment.decoder_smooth (f.smooth z hz) (hg.map _ (f.image hz)) (ha z hz)
    (hu _ (f.image hz))

end Stability.Period.Routing.Chart.Segment
