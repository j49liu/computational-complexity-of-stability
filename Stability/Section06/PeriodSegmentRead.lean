import Stability.Section06.PeriodSegmentLift

/-! # Reading arbitrary real passages in Corollary 6.3

Every coordinate path of the tube field conserves its starting code.
The two visits to interior levels also give a positive time cost on
each fixed compact trajectory, using only continuity in chart time. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Metric Stack Routing.Cross Filter Topology
open Stability.Period.Section (E code)
open Stability.Period.Routing.Chart.Tube (Box)

variable {b : ℕ} {R η a c A B : ℝ} {N : Set U} {G : U → U} {e : Move b}
  {s t : Site N R η} {x y : E} {γ : ℝ → U}

namespace Site

def real (s : Site N R η) (x : E) := code s.err 0 x ∘ index

def read (s : Site N R η) (b : ℕ) (x : E) : Bool → Word b := decode R η b ∘ s.real x

theorem read_point (h : Width b R η) (u : Bool → Word b) :
    s.read b (s.point h u) = u := by
  have hm : ((b:ℝ)+1)/(R-1) ≤ η := h.alphabet.trans (by linarith [h.positive])
  funext i
  simp only [read,real,Function.comp_apply,point]
  rw [(s.recover u h).choose_spec.2.1,encode,pair_index]
  exact decode_value h.large h.thin hm _

theorem bound (s : Site N R η) (h : Width b R η) (hx : x ∈ square η) :
    ∀ i, |s.real x i| ≤ η := by
  intro i
  have hs := s.control.small 0 s.start x hx
  have hr : radius R η ≤ η/4 := by
    unfold radius
    have hR : 0 < R := by linarith [h.large]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [h.large,h.positive]
  have hm : ‖x‖ < 3*η/4 := mem_ball_zero_iff.mp hx
  rw [← Real.norm_eq_abs]
  apply (norm_le_pi_norm (code s.err 0 x) (index i)).trans
  exact (norm_add_le x (s.err (0,x))).trans (by linarith [h.positive])

end Site

namespace Passage
variable (p : Passage G e s t)

/-- One local passage in chart coordinates. Neither endpoint code
is required to be the value of a word. -/
def Crosses (γ : ℝ → U) (a c : ℝ) (x y : E) :=
  a ≤ c ∧ ∃ u : ℝ → Box, u a = (0,x) ∧ (u c).1 = 1 ∧ y = act R e (u c).2 ∧
    ∀ z ∈ Icc a c, u z ∈ Icc (0:ℝ) 1 ×ˢ port R η e ∧ γ z = p.embed (u z) ∧
      HasDerivAt u (p.field (u z)) z

variable {p}

theorem Crosses.endpoints (hc : p.Crosses γ a c x y) (h : Width b R η) :
    x ∈ square η ∧ y ∈ square η ∧ γ a = s.embed x ∧ γ c = t.embed y ∧
    code t.err 0 y = act R e (code s.err 0 x) := by
  obtain ⟨hac,u,hu,h₁,rfl,hp⟩ := hc
  have conserved : code p.err (u a).1 (u a).2 = code p.err (u c).1 (u c).2 := by
    let f := fun z : Box => code p.err z.1 z.2
    apply Angle.endpoints (f := f ∘ u) hac
    intro z hz
    obtain ⟨hm,_,hd⟩ := hp z hz
    have hf : DifferentiableAt ℝ f (u z) := differentiableAt_snd.add
      ((p.control.smooth _ (p.flow.whole hm.1) _ hm.2).differentiableAt one_ne_zero)
    rw [← p.flow.tangent _ hm]
    exact hf.hasFDerivAt.comp_hasDerivAt z hd
  obtain ⟨ha,ea,_⟩ := hp a (left_mem_Icc.mpr hac)
  obtain ⟨hb,eb,_⟩ := hp c (right_mem_Icc.mpr hac)
  rw [hu] at ha ea conserved
  rw [h₁] at conserved
  obtain ⟨h₀,hs⟩ := p.start x ha.2
  obtain ⟨h₂,ht⟩ := p.finish _ hb.2
  refine ⟨section_mem h.positive ha.2.1,section_mem h.positive hb.2.2,ea.trans h₀,
    eb.trans ((congrArg p.embed (show u c = (1,(u c).2) from Prod.ext h₁ rfl)).trans h₂),?_⟩
  rw [ht,hs,conserved]

theorem Crosses.port (hc : p.Crosses γ a c x y) (h : Width b R η) :
    AtPort R η e (s.real x) (t.real y) := by
  obtain ⟨hx,hy,_,_,he⟩ := hc.endpoints h
  refine ⟨s.bound h hx,t.bound h hy,?_⟩
  cases e with
  | idle => exact congrArg (fun z : E => z ∘ index) he
  | cross i d j => simp only [Site.real,Function.comp_apply,he,act_read,act_write, and_self]

theorem Crosses.matches (hc : p.Crosses γ a c x y) (h : Width b R η) :
    Matches e (s.read b x) (t.read b y) :=
  (hc.port h).matches (by linarith [h.large]) h.thin

/-- Only the closed middle third needs to be embedded. In particular
the two ends of a loop edge are allowed to share a section. -/
def middle (R η : ℝ) (e : Move b) :=
  Icc (1/3:ℝ) (2/3) ×ˢ closure (port R η e)

def Separated (p : Passage G e s t) :=
  ContinuousOn p.embed (middle R η e) ∧ InjOn p.embed (middle R η e)

def level (p : Passage G e s t) (r : ℝ) :=
  p.embed '' (({r} : Set ℝ) ×ˢ closure (port R η e))

theorem Separated.compact (hp : p.Separated) {r : ℝ} (hr : r ∈ Icc (1/3:ℝ) (2/3)) :
    IsCompact (p.level r) := by
  have hc : IsCompact (closure (port R η e)) :=
    (isCompact_closedBall (0:E) (η/2)).of_isClosed_subset isClosed_closure
      (closure_minimal (fun x hx => mem_closedBall_zero_iff.mpr hx.1.le) isClosed_closedBall)
  exact (isCompact_singleton.prod hc).image_of_continuousOn
    (hp.1.mono (fun z hz => ⟨show z.1 ∈ Icc (1/3:ℝ) (2/3) from
      (mem_singleton_iff.mp hz.1).symm ▸ hr,hz.2⟩))

theorem Separated.disjoint (hp : p.Separated) :
    Disjoint (p.level (1/3)) (p.level (2/3)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨r,x⟩,⟨hr,hx⟩,rfl⟩ ⟨⟨s,y⟩,⟨hs,hy⟩,he⟩
  change r = 1/3 at hr
  change s = 2/3 at hs
  subst r s
  have h₁ : (1/3:ℝ) ≤ 2/3 := by norm_num
  have eq := hp.2 (show ((2/3:ℝ),y) ∈ (middle R η e) from ⟨right_mem_Icc.mpr h₁,hy⟩)
    (show ((1/3:ℝ),x) ∈ (middle R η e) from ⟨left_mem_Icc.mpr h₁,hx⟩) he
  have : (2/3:ℝ) = 1/3 := congrArg Prod.fst eq
  norm_num at this

theorem Crosses.hit (hc : p.Crosses γ a c x y) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    ∃ z ∈ Icc a c, γ z ∈ p.level r := by
  obtain ⟨hac,u,hu,h₁,_,hp⟩ := hc
  have hu' : ContinuousOn u (Icc a c) :=
    fun z hz => (hp z hz).2.2.continuousAt.continuousWithinAt
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc hac hu'.fst (show r ∈ Icc (u a).1 (u c).1 by
    rwa [hu,h₁])
  obtain ⟨hm,hg,_⟩ := hp z hz
  exact ⟨z,hz,_,⟨he,subset_closure hm.2⟩,hg.symm⟩

private theorem time_separation {S T : Set U} (hγ : ContinuousOn γ (Icc A B))
    (hs : IsCompact S) (ht : IsCompact T) (hd : Disjoint S T) :
    ∃ ε > 0, ∀ a ∈ Icc A B, ∀ c ∈ Icc A B, γ a ∈ S → γ c ∈ T → ε ≤ dist a c := by
  let L := Icc A B ∩ γ ⁻¹' S
  let R := Icc A B ∩ γ ⁻¹' T
  have hl : IsCompact L := isCompact_Icc.of_isClosed_subset
    (hγ.preimage_isClosed_of_isClosed isClosed_Icc hs.isClosed) inter_subset_left
  have hr : IsCompact R := isCompact_Icc.of_isClosed_subset
    (hγ.preimage_isClosed_of_isClosed isClosed_Icc ht.isClosed) inter_subset_left
  by_cases h : (L ×ˢ R).Nonempty
  · obtain ⟨⟨u,v⟩,hu,hm⟩ := (hl.prod hr).exists_isMinOn h
      (f := fun z => dist z.1 z.2) (by fun_prop)
    have hn : u ≠ v := by
      rintro rfl
      exact Set.disjoint_left.mp hd hu.1.2 hu.2.2
    exact ⟨_,dist_pos.mpr hn,fun a ha c hc hx hy =>
      hm (show (a,c) ∈ L ×ˢ R from ⟨⟨ha,hx⟩,⟨hc,hy⟩⟩)⟩
  exact ⟨1,zero_lt_one,fun a ha c hc hx hy => False.elim (h ⟨(a,c),⟨ha,hx⟩,⟨hc,hy⟩⟩)⟩

theorem Separated.delay (hp : p.Separated) (hγ : ContinuousOn γ (Icc A B)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {a c : ℝ} {x y : E},
      A ≤ a → c ≤ B → p.Crosses γ a c x y → ε ≤ c-a := by
  have h₁ : (1/3:ℝ) ≤ 2/3 := by norm_num
  obtain ⟨δ,hδ,hm⟩ := time_separation hγ (hp.compact (left_mem_Icc.mpr h₁))
    (hp.compact (right_mem_Icc.mpr h₁)) hp.disjoint
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with ε he
  intro a c x y ha hc h
  obtain ⟨u,hu,hgu⟩ := h.hit (show (1/3:ℝ) ∈ Icc (0:ℝ) 1 by constructor <;> norm_num)
  obtain ⟨v,hv,hgv⟩ := h.hit (show (2/3:ℝ) ∈ Icc (0:ℝ) 1 by constructor <;> norm_num)
  have h' := Icc_subset_Icc ha hc
  have bound : δ ≤ dist u v := hm u (h' hu) v (h' hv) hgu hgv
  apply (le_trans (show ε ≤ δ from le_of_lt he) bound).trans
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith [hu.1,hu.2,hv.1,hv.2]

end Passage
end Stability.Period.Routing.Chart.Segment
