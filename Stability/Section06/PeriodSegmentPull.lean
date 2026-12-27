import Stability.Section06.PeriodSegmentPullCode

/-! Construct a passage between two given sites from a nominal tube.
The same tolerance works for every tracking realization close enough
on the compact range. No orbit of the realized field is prescribed. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Filter Topology Set Stack Routing.Cross
open Stability.Period.Section (E code Control)
open Stability.Period.Routing.Chart.Tube (Box)
open scoped ContDiff

variable {b : ℕ} {R η : ℝ} {N : Set U} {e : Move b}
    {K : Set U} {M : Set (U × Form)} {d : Success} {L : Poly}
    {n : Realized d K M L} {p : U → Z} {a : Actions}

/-- All data in this structure can be fixed before the polynomial
approximation. The end responses use the nominal stack action. -/
structure TubeData (d : Success) (K : Set U) (M : Set (U × Form))
    (p : U → Z) (a : Actions) (R η : ℝ) (e : Move b) where
  embed : Box → U
  response : Box → E ≃ ℝ × ℝ
  time : Set ℝ
  region : Set Box
  opened : IsOpen time
  whole : Icc (0:ℝ) 1 ⊆ time
  compact : IsCompact region
  range : time ×ˢ port R η e ⊆ region
  image : MapsTo embed region K
  smooth : ∀ z ∈ region, ContDiffAt ℝ 1 embed z
  regular : ∀ z ∈ region, (fderiv ℝ embed z).IsInvertible
  frame : ∀ z ∈ Icc (0:ℝ) 1 ×ˢ closure (port R η e),
    (embed z,Tube.longitudinal embed z) ∈ M
  avoids : ∀ z ∈ Icc (0:ℝ) 1 ×ˢ closure (port R η e), d.Q (embed z) ≠ 0
  motion : ∀ z ∈ Icc (0:ℝ) 1 ×ˢ port R η e,
    Tube.LocalMotion embed p (fun u => response u) z
  initial : ∀ x ∈ port R η e, ∀ u, response (0,x) u = respond a u
  terminal : ∀ x ∈ port R η e, ∀ u, response (1,x) u = respond a (act R e u)

namespace TubeData
variable (f : TubeData d K M p a R η e) {s t : Site N R η} {X Y : U → ℝ}

theorem flow (hn : n.Tracks p)
    (hc : Control f.time (port R η e) (corrected n f.embed p f.response) (radius R η)) :
    ∃ r, Tube.Flow f.embed (eval n.G) (Tube.pull f.embed (eval n.G)) f.time
      (port R η e) (corrected n f.embed p f.response) r := by
  apply Tube.flow_of_realized n f.compact f.smooth f.regular f.whole f.range f.frame f.avoids hc
  intro z hz
  apply (f.motion z hz).conserved hn
  filter_upwards [(f.opened.prod open_port).eventually_mem
    (show z ∈ f.time ×ˢ port R η e from ⟨f.whole hz.1,hz.2⟩)] with u hu
  exact ⟨f.image (f.range hu),recovered_code n f.embed p f.response u⟩

/-- Matching the physical embeddings suffices on both collars. Alignment
identifies the two recovered codes through the common ambient response. -/
def passage (h : Width b R η) (hn : n.Tracks p)
    (hc : Control f.time (port R η e) (corrected n f.embed p f.response) (radius R η))
    (hs : Aligned n p a s) (ht : Aligned n p a t)
    (hN : MapsTo f.embed (Icc (0:ℝ) 1 ×ˢ core R η e) N)
    (h₀ : ∀ x ∈ port R η e, f.embed (0,x) = s.embed x)
    (h₁ : ∀ x ∈ port R η e, f.embed (1,x) = t.embed (act R e x)) :
    Passage (eval n.G) e s t where
  embed := f.embed
  err := corrected n f.embed p f.response
  time := f.time
  field := Tube.pull f.embed (eval n.G)
  speed := (f.flow hn hc).choose
  control := hc
  flow := (f.flow hn hc).choose_spec
  inside := hN
  start x hx := by
    refine ⟨h₀ x hx,respond_injective a ?_⟩
    rw [← hs x (section_mem h.positive hx.1),pair_codes,← h₀ x hx,
      recovered_code n f.embed p f.response,f.initial x hx]
  finish x hx := by
    refine ⟨h₁ x hx,respond_injective a ?_⟩
    rw [← ht _ (section_mem h.positive hx.2),pair_codes,← h₁ x hx,
      recovered_code n f.embed p f.response,f.terminal x hx]

theorem control (h : Width b R η) (hg : Tube.Smooth K p X Y)
    (hd : ∀ z ∈ f.region, ContDiffAt ℝ 1 (decoder f.embed p f.response)
      (Tube.input (Tube.center f.embed p X Y z)))
    (hr : ∀ z ∈ f.time ×ˢ port R η e, (X (f.embed z),Y (f.embed z)) = f.response z z.2) :
    ∃ δ > 0, ∀ {L : Poly} (n : Realized d K M L),
      Close K δ p n.F → Close K δ X (read n.X) → Close K δ Y (read n.Y) →
        Control f.time (port R η e) (corrected n f.embed p f.response) (radius R η) := by
  have hpos : 0 < radius R η := div_pos h.positive (mul_pos (by norm_num) (zero_lt_one.trans h.large))
  obtain ⟨δ,hδ,hc⟩ := Tube.recovery f.compact f.smooth f.image hg hd f.opened open_port
    convex_port hpos f.range (fun z hz => zero_error (hr z hz))
  exact ⟨δ,hδ,fun n => hc n.F (read n.X) (read n.Y) (Tube.smooth_realized n)⟩

theorem passages (h : Width b R η) (hg : Tube.Smooth K p X Y)
    (hd : ∀ z ∈ f.region, ContDiffAt ℝ 1 (decoder f.embed p f.response)
      (Tube.input (Tube.center f.embed p X Y z)))
    (hr : ∀ z ∈ f.time ×ˢ port R η e, (X (f.embed z),Y (f.embed z)) = f.response z z.2) :
    ∃ δ > 0, ∀ {L : Poly} (n : Realized d K M L), n.Tracks p →
      Close K δ p n.F → Close K δ X (read n.X) → Close K δ Y (read n.Y) →
      ∀ {N : Set U} (s t : Site N R η), Aligned n p a s → Aligned n p a t →
      MapsTo f.embed (Icc (0:ℝ) 1 ×ˢ core R η e) N →
      (∀ x ∈ port R η e, f.embed (0,x) = s.embed x) →
      (∀ x ∈ port R η e, f.embed (1,x) = t.embed (act R e x)) →
      ∃ v : Passage (eval n.G) e s t, v.embed = f.embed ∧
        v.err = corrected n f.embed p f.response ∧ v.time = f.time ∧
        v.field = Tube.pull f.embed (eval n.G) := by
  obtain ⟨δ,hδ,hc⟩ := f.control h hg hd hr
  refine ⟨δ,hδ,?_⟩
  intro L n hn hF hX hY N s t hs ht hN h₀ h₁
  exact ⟨f.passage h hn (hc n hF hX hY) hs ht hN h₀ h₁,rfl,rfl,rfl,rfl⟩

end TubeData
end Stability.Period.Routing.Chart.Segment
