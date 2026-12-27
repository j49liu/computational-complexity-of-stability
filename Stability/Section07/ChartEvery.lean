import Stability.Section07.ChartFinite
import Stability.Section06.PeriodSegmentReturn

/-! # Passages between arbitrary sections

Every middle section lies at height zero. A segment ending at any
such section must therefore leave the box of each earlier visit
through an outgoing aperture. The same argument applies when a new
section subdivides the idle success edge. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Metric Stack Routing.Cross
open Stability.Period.Section (E code)

variable {V J : Type} {b : ℕ} {R η : ℝ} {N : Set U} {G : U → U} {g : Graph V J b}

theorem Site.strict (s : Site N R η) (h : Width b R η) {x : E} (hx : x ∈ square η) :
    ∀ i, |s.real x i| < η := by
  intro i
  have hs := s.control.small 0 s.start x hx
  have hr : radius R η ≤ η/4 := by
    unfold radius
    have hR : 0 < R := by linarith [h.large]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [h.large,h.positive]
  have hm : ‖x‖ < 3*η/4 := mem_ball_zero_iff.mp hx
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (code s.err 0 x) (index i)).trans_lt
    ((norm_add_le x (s.err (0,x))).trans_lt (by linarith [h.positive]))

/-- The itinerary and its symbolic realization cover the whole segment. -/
def Network.Every (n : Network N G R η g) : Prop :=
  ∀ {a c : ℝ} {γ : ℝ → U} {i k : V} {x y : E}, a ≤ c →
    (∀ t ∈ Icc a c, HasDerivAt γ (G (γ t)) t ∧ γ t ∈ N) →
    x ∈ square η → y ∈ square η → γ a = (n.site i).embed x → γ c = (n.site k).embed y →
    ∃ l, n.Path γ a i x l c k y ∧ Run g i ((n.site i).read b x) l k ((n.site k).read b y)

/-- Consecutive visits to the family of middle sections determine
one complete edge, with the strict tests at both endpoints. -/
theorem Network.Every.edge {n : Network N G R η g} (he : n.Every) (h : Width b R η)
    {a c : ℝ} {γ : ℝ → U} {i k : V} {x y : E} (hac : a < c)
    (hγ : ∀ t ∈ Icc a c, HasDerivAt γ (G (γ t)) t ∧ γ t ∈ N)
    (hx : x ∈ square η) (hy : y ∈ square η)
    (ha : γ a = (n.site i).embed x) (hc : γ c = (n.site k).embed y)
    (hi : ∀ t ∈ Ioo a c, ∀ r z, z ∈ square η → γ t ≠ (n.site r).embed z) :
    ∃ j, n.Path γ a i x [j] c k y ∧
      AtPort R η (g.action j) ((n.site i).real x) ((n.site k).real y) ∧
      (∀ d, |(n.site i).real x d| < η) ∧ (∀ d, |(n.site k).real y d| < η) := by
  obtain ⟨l,hp,_⟩ := he hac.le hγ hx hy ha hc
  cases hp with
  | nil => exact (lt_irrefl _ hac).elim
  | @cons a z c j k x u y r first tail =>
    have hr : r = [] := by
      by_contra hne
      obtain ⟨_,hu,_,eq,_⟩ := first.endpoints h
      exact hi z ⟨first.positive,tail.positive hne⟩ _ u hu eq
    subst r
    have equal : g.dst j = k ∧ u = y := by
      generalize g.dst j = d at tail ⊢
      cases tail
      exact ⟨rfl,rfl⟩
    obtain ⟨rfl,rfl⟩ := equal
    exact ⟨j,.cons first tail,first.port h,Site.strict _ h hx,Site.strict _ h hy⟩

namespace WireEmbedding.Setup
variable {I A : Type} {p : Wire.Block I A} {f : Transfer.Letter I A ≃ Letter b}
    {m : ℕ} {δ : ℚ} (o : Setup p f m δ) (g : o.Field)
    (ht : g.Tracks o.r) (hc : o.data.drawing.Bounds g)

def planeExit (i : p.Q) :
    ExitBox g o.r o.s.actions (o.data.drawing.network o.width ht hc) i {z | z 2 = 0} :=
  { (o.gate i).exit o.data.drawing o.width ht hc with
    ends := fun _ hz => le_of_eq hz.2 }

theorem every : (o.data.drawing.network o.width ht hc).Every := by
  let : Finite (WireEdge p) := WireEdge.finite p f
  intro a c γ i k x y hac hγ hx hy ha hb
  have hm := ExitBox.ports ht (fun _ hz => o.clear_rim _ (subset_closure hz))
    o.width (o.planeExit g ht hc) hγ (by rw [hb]; rfl)
  have hg : ContDiff ℝ 1 (eval g.G) := contDiff_pi.mpr
    (fun i => contDiff_iff_contDiffAt.mpr (read_smooth (g.G i)))
  exact Network.decode o.width (o.spacing.distinct o.width ht hc)
    (o.spacing.separated o.width ht hc) hg.locallyLipschitz (fun t h => (hγ t h).1)
    hm (o.spacing.clear k) hac hx hy ha hb

theorem Route.every {ε : ℝ} {o : Setup p f m δ} (u : o.Route ε) : u.net.Every :=
  o.every u.g u.tracks u.bounds

end WireEmbedding.Setup

variable {I A : Type} {p : Wire.Block I A} {f : Transfer.Letter I A ≃ Letter b}

namespace WireEdge

/-- The second half of the success edge goes to the old entry. -/
def afterMidpoint (p : Wire.Block I A) : WireEdge (Wire.splitAtSuccess p) :=
  ⟨(Wire.splitAtSuccess p).start,Wire.pause none,false,Wire.oldStart p,.act Wire.Chain.bridge⟩

def subdivide (j : WireEdge p) : List (WireEdge (Wire.splitAtSuccess p)) :=
  if h : j.success = false then
    [⟨Sum.inr j.src,j.label,false,Sum.inr j.dst,.act (.right (j.ordinary h))⟩]
  else [final (Wire.splitAtSuccess p),afterMidpoint p]

theorem length_subdivide (l : List (WireEdge p)) : (l.flatMap subdivide).length ≤ 2*l.length := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    unfold subdivide at *
    split <;> simp only [List.length_cons,List.length_nil] <;> omega

end WireEdge

/-- The old vertices and words are unchanged by the subdivision.
The run can contain any number of successes. -/
theorem Run.subdivide {i k : p.Q} {a c : Bool → Word b} {l : List (WireEdge p)}
    (hr : Run (wireGraph p f) i a l k c) :
    Run (wireGraph (Wire.splitAtSuccess p) f) (Sum.inr i) a
      (l.flatMap WireEdge.subdivide) (Sum.inr k) c := by
  induction hr with
  | nil => exact .nil
  | @cons j u v w l k hm _ ih =>
    rw [List.flatMap_cons]
    by_cases hj : j.success = false
    · rw [WireEdge.subdivide,dite_eq_left hj,List.singleton_append]
      refine Run.cons (g := wireGraph (Wire.splitAtSuccess p) f)
        (j := ⟨Sum.inr j.src,j.label,false,Sum.inr j.dst,.act (.right (j.ordinary hj))⟩)
        (v := v) ?_ ?_
      · exact hm
      exact ih
    obtain rfl := WireEdge.success_iff.mp (Bool.eq_true_of_not_eq_false hj)
    refine Run.cons (j := WireEdge.final (Wire.splitAtSuccess p)) (v := v) ?_ ?_
    · exact hm
    refine Run.cons (j := WireEdge.afterMidpoint p) (v := v) ?_ ih
    rfl

namespace WireEdge

def oldVertex (p : Wire.Block I A) : (Wire.splitAtSuccess p).Q → p.Q :=
  Sum.elim (fun _ => p.start) id

/-- Forget just the idle connector from the new midpoint to the old entry. -/
def oldLabel (j : WireEdge (Wire.splitAtSuccess p)) : Option (Wire.Label I A × Bool) :=
  Sum.elim (fun _ => none) (fun _ => some (j.label,j.success)) j.src

end WireEdge

open WireEdge (oldVertex oldLabel)

/-- Collapsing a subdivided itinerary preserves both endpoint tapes,
all transfers, all inspection marks and every success. -/
theorem Run.collapse {i k : (Wire.splitAtSuccess p).Q} {a c : Bool → Word b}
    {l : List (WireEdge (Wire.splitAtSuccess p))}
    (hr : Run (wireGraph (Wire.splitAtSuccess p) f) i a l k c) :
    ∃ r, Run (wireGraph p f) (oldVertex p i) a r (oldVertex p k) c ∧
      r.map (fun j => (j.label,j.success)) = l.filterMap oldLabel := by
  induction hr with
  | nil => exact ⟨[],.nil,rfl⟩
  | @cons j u v w l k hm _ ih =>
    obtain ⟨r,hread,hl⟩ := ih
    obtain ⟨s,c,b,t,he⟩ := j
    cases he with
    | success =>
      refine ⟨WireEdge.final p :: r,Run.cons (g := wireGraph p f)
        (j := WireEdge.final p) (v := v) hm hread,?_⟩
      rw [List.map_cons,hl]
      rfl
    | act he =>
      cases he with
      | left h => exact False.elim h
      | right h =>
        let j : WireEdge p := ⟨_,_,false,_,.act h⟩
        refine ⟨j :: r,Run.cons (g := wireGraph p f) (j := j) (v := v) hm hread,?_⟩
        rw [List.map_cons,hl]
        rfl
      | bridge =>
        have huv : v = u := hm
        subst v
        exact ⟨r,hread,hl⟩

namespace WireEmbedding.Setup

variable {ε : ℝ} {m : ℕ} {δ : ℚ} {o : Setup (Wire.splitAtSuccess p) f m δ} {u : o.Route ε}

/-- A factor of two in the time estimate suffices when lengths
are counted before the subdivision. -/
theorem Route.FiniteLifts.original (hl : u.FiniteLifts) :
    ∃ (B : ℝ) (K : Set U), 0 < B ∧ IsCompact K ∧ K ⊆ o.v.active ∧
      ∀ {i a l k w}, Run (wireGraph p f) i a l k w →
        ∃ (D : ℝ) (γ : ℝ → U), 0 ≤ D ∧ D ≤ l.length * (2*B) ∧
          γ 0 = (u.net.site (Sum.inr i)).place o.width a ∧
          γ D = (u.net.site (Sum.inr k)).place o.width w ∧
          (∀ t ∈ Icc 0 D, HasDerivAt γ (eval u.g.G (γ t)) t ∧ γ t ∈ K) ∧
          u.net.Trace o.width B γ D (Sum.inr i) a (l.flatMap WireEdge.subdivide) (Sum.inr k) w := by
  obtain ⟨B,K,hB,hK,hin,h⟩ := hl
  refine ⟨B,K,hB,hK,hin,?_⟩
  intro i a l k w hr
  obtain ⟨D,γ,hD,ht,hγ⟩ := h hr.subdivide
  refine ⟨D,γ,hD,ht.trans ?_,hγ⟩
  rw [← mul_assoc, mul_comm (l.length : ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast WireEdge.length_subdivide l) hB.le

open Stability.Radial.Lift.Transport (Ray)

theorem Route.Decodes.original (hd : u.Decodes)
    {a c : ℝ} {γ : ℝ → U} (hac : a ≤ c)
    (hγ : ∀ t ∈ Icc a c, HasDerivAt γ (eval u.g.G (γ t)) t ∧ γ t ∈ o.v.active)
    (ha : Ray (o.success.Q (γ a))) (hc : Ray (o.success.Q (γ c))) :
    let q := (Wire.splitAtSuccess p).start
    ∃ x y l r, u.net.Path γ a q x l c q y ∧
      Run (wireGraph p f) p.start ((u.net.site q).read b x) r p.start ((u.net.site q).read b y) ∧
      r.map (fun j => (j.label,j.success)) = l.filterMap oldLabel := by
  obtain ⟨x,y,l,hp,hr⟩ := hd hac hγ ha hc
  obtain ⟨r,hs,he⟩ := hr.collapse
  exact ⟨x,y,l,r,hp,hs,he⟩

theorem corollary_6_3_midpoint (p : Wire.Block I A) (f : Transfer.Letter I A ≃ Letter b)
    {ε : ℝ} (hp : 0 < ε) (ht : ε < 1/100) :
    ∃ (m : ℕ) (δ : ℚ) (o : Setup (Wire.splitAtSuccess p) f m δ) (u : o.Route ε),
      (δ:ℝ) < ε/1000 ∧ o.Ready ∧ (∀ q ∈ closure o.v.active, o.success.Q q ≠ 0) ∧
      u.FiniteLifts ∧ u.net.Infinite o.width ∧ u.Reads ∧ u.Decodes ∧ u.net.Every := by
  obtain ⟨m,δ,o,u,hs,hr,hq,hl,hi,hw,hd⟩ := corollary_6_3 (Wire.splitAtSuccess p) f hp ht
  exact ⟨m,δ,o,u,hs,hr,hq,hl,hi,hw,hd,u.every⟩

end WireEmbedding.Setup
end Stability.Period.Routing.Chart.Segment
