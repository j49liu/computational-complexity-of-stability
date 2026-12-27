import Stability.Section06.PeriodSegmentTiming
import Stability.Section06.PeriodSegmentPrescription
import Stability.Section06.PeriodSegmentGate

/-! # Installing loop words on the smooth embedding

The time coordinate has a fixed extension on either side of the
passage. It lies in the straight part where the word is constant.
Only pointwise agreement of the reference map and of the two
responses with these prescriptions has to be checked. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Metric Stack Angle Routing.Cross
open Stability.Period.Section (E)
open Stability.Period.Routing.Chart.Tube (Box)
variable {b : ℕ} {R η : ℝ} {e : Move b}

open Tube.Motion
namespace WireEmbedding
variable {I A : Type} {p : Wire.Block I A} {f : Transfer.Letter I A ≃ Letter b}
  {m : ℕ} {x y : ℝ} {s : Pull.System x y} {K N : Set U}
  {T : Set (U × Form)} {d : Success} {r : U → Z}
  {X Y : U → ℝ} {v : WireEmbedding p f (rho^m) η}


def schedule := Ioo (-((1:ℝ)/112)) (1+1/112)

structure Data (v : WireEmbedding p f (rho^m) η) (s : Pull.System x y)
    (d : Success) (K N : Set U) (T : Set (U × Form)) (r : U → Z) where
  slice : p.Q → Slice K N η
  face : ∀ i x, (slice i).face x = horizontal (siteCenter v.label i x) 0
  range : ∀ j, MapsTo (v.embed j) (extended (rho^m) η (1/112) ((wireGraph p f).action j)) K
  inside : ∀ j, MapsTo (v.embed j) (Icc (0:ℝ) 1 ×ˢ core (rho^m) η ((wireGraph p f).action j)) N
  frame : ∀ j, ∀ z ∈ Icc (0:ℝ) 1 ×ˢ closure (port (rho^m) η ((wireGraph p f).action j)),
    (v.embed j z,Tube.longitudinal (v.embed j) z) ∈ T
  avoids : ∀ j, ∀ z ∈ Icc (0:ℝ) 1 ×ˢ closure (port (rho^m) η ((wireGraph p f).action j)),
    d.Q (v.embed j z) ≠ 0
  reference : ∀ j, ∀ z ∈ schedule ×ˢ port (rho^m) η ((wireGraph p f).action j),
    r (v.embed j z) = (early s (loops m ((wireGraph p f).action j)) z).1

namespace Data
variable (o : v.Data s d K N T r)

def tube (j : WireEdge p) : TubeData d K T r s.actions (rho^m) η ((wireGraph p f).action j) where
  embed := v.embed j
  response z := (early s (loops m ((wireGraph p f).action j)) z).2
  time := schedule
  region := extended (rho^m) η (1/112) ((wireGraph p f).action j)
  opened := isOpen_Ioo
  whole := Icc_subset_Ioo (by norm_num) (by norm_num)
  compact := isCompact_Icc.prod ((isCompact_closedBall (0:E) (η/2)).of_isClosed_subset
    isClosed_closure (fun _ hz => mem_closedBall_zero_iff.mpr (closed_port_bound hz)))
  range := Set.prod_mono Ioo_subset_Icc_self subset_closure
  image := o.range j
  smooth z hz := (v.smooth _ z hz.2).of_le (by simp)
  regular z hz := v.regular _ z hz.2
  frame := o.frame j
  avoids := o.avoids j
  motion z hz := by
    apply early_motion
    have ht : IsOpen schedule := isOpen_Ioo
    have hs : Icc (0:ℝ) 1 ⊆ schedule := Icc_subset_Ioo (by norm_num) (by norm_num)
    exact ((ht.prod open_port).eventually_mem
      (show z ∈ schedule ×ˢ port (rho^m) η ((wireGraph p f).action j) from
        ⟨hs hz.1,hz.2⟩)).mono (o.reference j)
  initial u _ a := by
    rw [early,word_start s _ (by norm_num : 16*((0,u) : Box).1 ≤ 1/4)]
    rfl
  terminal u _ := early_end s m _ u

def drawing : Drawing d K N T r s.actions (rho^m) η (wireGraph p f) where
  slice := o.slice
  tube := o.tube
  inside := o.inside
  start j u _ := by
    change v.embed j (0,u) = (o.slice j.src).face u
    rw [v.start _ _ (by norm_num),o.face,mul_zero]
  finish j u _ := by
    change v.embed j (1,u) = (o.slice j.dst).face _
    rw [v.finish _ _ (by norm_num),o.face,sub_self,mul_zero]

theorem prescribed
    (hi : ∀ i, ∀ z ∈ (o.slice i).time ×ˢ square η,
      (X ((o.slice i).embed z),Y ((o.slice i).embed z)) = respond s.actions z.2)
    (he : ∀ j, ∀ z ∈ schedule ×ˢ port (rho^m) η ((wireGraph p f).action j),
      (X (v.embed j z),Y (v.embed j z)) = (early s (loops m ((wireGraph p f).action j)) z).2 z.2) :
    o.drawing.Prescribed X Y :=
  ⟨hi,fun j _ _ => (early_inverse s (loops m ((wireGraph p f).action j))).contDiffAt,he⟩

def spacing (gate : ∀ i, o.drawing.Gate i)
    (hd : Pairwise fun i j => Disjoint (gate i).region (gate j).region) :
    o.drawing.Spacing where
  gate := gate
  disjoint := hd
  middle j z hz w hw he :=
    (v.unique j j z ⟨Icc_subset_Ioo (by norm_num) (by norm_num) hz.1,hz.2⟩
      w ⟨Icc_subset_Ioo (by norm_num) (by norm_num) hw.1,hw.2⟩ he).2
  clear i j z hz x hx := by
    change (o.slice i).face x ≠ v.embed j z
    rw [o.face]
    exact v.clear i j z ⟨hz.1,subset_closure hz.2⟩ x hx

end Data
end WireEmbedding

end Stability.Period.Routing.Chart.Segment
