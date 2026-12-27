import Stability.Section06.PeriodSegmentPull

/-! # The same coordinates at the central plane and at the exit

The reference field gives the two physical coordinates everywhere
in the collar. One uniform inverse estimate controls both the central
section and every aperture in its forward boundary. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Filter Topology Set Stack Routing.Cross Metric
open Stability.Period.Section (E code Control)
open Stability.Period.Routing.Chart.Tube (Box)
variable {b : ℕ} {R η : ℝ} {N : Set U} {e : Move b}
    {K : Set U} {M : Set (U × Form)} {d : Success} {L : Poly}
    {n : Realized d K M L} {p : U → Z} {a : Actions} {X Y : U → ℝ}


def encoding (a : Actions) : E ≃ ℝ × ℝ where
  toFun := respond a
  invFun u := pair (readback a u)
  left_inv x := by
    apply ext
    intro i
    simp [respond]
  right_inv u := by
    have he : pair (readback a u) ∘ index = readback a u := funext (pair_index _)
    change respond a (pair (readback a u)) = u
    rw [respond,he,Stack.restore]

structure Slice (K N : Set U) (η : ℝ) where
  embed : Box → U
  time : Set ℝ
  region : Set Box
  start : 0 ∈ time
  opened : IsOpen time
  compact : IsCompact region
  range : time ×ˢ square η ⊆ region
  image : MapsTo embed region K
  smooth : ∀ z ∈ region, ContDiffAt ℝ 1 embed z
  inside : ∀ x ∈ square η, embed (0,x) ∈ N

namespace Slice
variable (v : Slice K N η)

def face (x : E) := v.embed (0,x)

def Valid (a : Actions) (p : U → Z) (X Y : U → ℝ) : Prop :=
  (∀ z ∈ v.region, ContDiffAt ℝ 1 (decoder v.embed p (fun _ => encoding a))
    (Tube.input (Tube.center v.embed p X Y z))) ∧
  ∀ z ∈ v.time ×ˢ square η, (X (v.embed z),Y (v.embed z)) = respond a z.2

def Bound (n : Realized d K M L) (p : U → Z) (a : Actions) (R : ℝ) :=
  Control v.time (square η) (corrected n v.embed p (fun _ => encoding a)) (radius R η)

theorem control (h : Width b R η) (hg : Tube.Smooth K p X Y) (hv : v.Valid a p X Y) :
    ∃ δ > 0, ∀ {L : Poly} (n : Realized d K M L),
      Close K δ p n.F → Close K δ X (read n.X) → Close K δ Y (read n.Y) →
        v.Bound n p a R := by
  have hpos : 0 < radius R η := div_pos h.positive (mul_pos (by norm_num) (zero_lt_one.trans h.large))
  obtain ⟨δ,hδ,hc⟩ := Tube.recovery v.compact v.smooth v.image hg hv.1 v.opened
    isOpen_ball (convex_ball _ _) hpos v.range (fun z hz => zero_error (hv.2 z hz))
  exact ⟨δ,hδ,fun n => hc n.F (read n.X) (read n.Y) (Tube.smooth_realized n)⟩

theorem equation (n : Realized d K M L) (p : U → Z) (a : Actions) (z : Box) :
    pair (n.codes p a (v.embed z)) =
      code (corrected n v.embed p (fun _ => encoding a)) z.1 z.2 := by
  apply respond_injective a
  rw [pair_codes]
  exact recovered_code n v.embed p (fun _ => encoding a) z

def site (hc : v.Bound n p a R) : Site N R η where
  embed := v.face
  err := corrected n v.embed p (fun _ => encoding a)
  time := v.time
  start := v.start
  control := hc
  regular := fun x hx =>
    ((v.smooth _ (v.range (show (0,x) ∈ v.time ×ˢ square η from ⟨v.start,hx⟩))).continuousAt.comp
      (f := fun x => (0,x)) (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  inside := fun _ hx => v.inside _ hx

theorem aligned (hc : v.Bound n p a R) : Aligned n p a (v.site hc) :=
  fun x _ => v.equation n p a (0,x)

theorem accuracy (hc : v.Bound n p a R) {t : ℝ} {x : E} (ht : t ∈ v.time) (hx : x ∈ square η) :
    dist (pair (n.codes p a (v.embed (t,x)))) x ≤ radius R η := by
  rw [v.equation,code,dist_self_add_left]
  exact (hc.small _ ht _ hx).le.trans (half_le_self hc.radius.le)

end Slice

end Stability.Period.Routing.Chart.Segment
