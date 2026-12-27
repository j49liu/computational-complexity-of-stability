import Stability.Section06.PeriodSegmentPath

/-! # From a port choice to the next section

If a trajectory ends on a section, it cannot end in the open part of
any passage. ODE uniqueness then forces it to complete every passage
for which its recovered starting pair has the required margin. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Metric Stack Routing.Cross
open Stability.Period.Section (E code)
open Stability.Period.Routing.Chart.Tube (Box)

variable {b : ℕ} {R η a B : ℝ} {N : Set U} {G : U → U} {e : Move b}
  {s t : Site N R η} {x : E} {γ : ℝ → U}

private theorem agree {f g : ℝ → U} (hl : LocallyLipschitz G)
    (hf : ∀ z ∈ Icc a B, HasDerivAt f (G (f z)) z)
    (hg : ∀ z ∈ Icc a B, HasDerivAt g (G (g z)) z) (he : f a = g a) :
    EqOn f g (Icc a B) := by
  have h₁ : ContinuousOn f (Icc a B) := fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have h₂ : ContinuousOn g (Icc a B) := fun z hz => (hg z hz).continuousAt.continuousWithinAt
  let S := f '' Icc a B ∪ g '' Icc a B
  have hc : IsCompact S := (isCompact_Icc.image_of_continuousOn h₁).union
    (isCompact_Icc.image_of_continuousOn h₂)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc hl.locallyLipschitzOn
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => G) (s := fun _ => S)
    (K := K) (fun _ _ => hK) h₁ (fun z hz => (hf z (Ico_subset_Icc_self hz)).hasDerivWithinAt)
    (fun z hz => Or.inl ⟨z,Ico_subset_Icc_self hz,rfl⟩)
    h₂ (fun z hz => (hg z (Ico_subset_Icc_self hz)).hasDerivWithinAt)
    (fun z hz => Or.inr ⟨z,Ico_subset_Icc_self hz,rfl⟩) he

namespace Passage

/-- The recovered pair lies in the smaller rectangle of half-width
η/4. This test makes sense for arbitrary real pairs. -/
def Admits (p : Passage G e s t) (x : E) :=
  x ∈ port R η e ∧ code p.err 0 x ∈ port R (η/2) e

variable {p : Passage G e s t}

theorem admits_point (p : Passage G e s t) (h : Width b R η) {u v : Bool → Word b}
    (hm : Matches e u v) : p.Admits (s.point h u) := by
  obtain ⟨_,he,hd⟩ := (s.recover u h).choose_spec
  have hx : s.point h u ∈ port R η e := h.inside e (h.margin hm
    (mem_closedBall.mpr (hd.le.trans (half_le_self s.control.radius.le))))
  refine ⟨hx,?_⟩
  rw [← (p.start _ hx).2,Site.point,he]
  have hh : η/10 < η/2/2 := by linarith [h.positive]
  exact ⟨(h.bound _).trans_lt hh,by rw [step h.large hm]; exact (h.bound _).trans_lt hh⟩

theorem Admits.room (hx : p.Admits x) (h : Width b R η) :
    closedBall (code p.err 0 x) (radius R η) ⊆ port R η e := by
  intro y hy
  have hr : 0 < R := by linarith [h.large]
  have hd : R * dist y (code p.err 0 x) ≤ η/4 := by
    have he := (le_div_iff₀ (show 0 < 32*R by positivity)).mp (mem_closedBall.mp hy)
    linarith [h.positive]
  have small {z w : E} (hz : ‖z‖ < η/2/2) (hd : dist w z ≤ η/4) : ‖w‖ < η/2 := by
    rw [dist_eq_norm] at hd
    linarith [norm_sub_norm_le w z]
  exact ⟨small hx.2.1 ((le_mul_of_one_le_left dist_nonneg h.large.le).trans hd),
    small hx.2.2 ((stretch h.large e _ _).trans hd)⟩

theorem Admits.crosses (hx : p.Admits x) (h : Width b R η) (hl : LocallyLipschitz G)
    (hγ : ∀ z ∈ Icc a B, HasDerivAt γ (G (γ z)) z) (hab : a < B)
    (ha : γ a = s.embed x)
    (hb : ∀ z ∈ Ioo (0:ℝ) 1 ×ˢ port R η e, γ B ≠ p.embed z) :
    ∃ c ≤ B, ∃ y, p.Crosses γ a c x y := by
  obtain ⟨u,D,hD,_,h₀,h₁,hu⟩ := p.control.passage p.flow.whole (hx.room h)
    p.flow.regular p.flow.positive p.flow.speed p.flow.tangent
  have hstart : u 0 = (0,x) := by
    obtain ⟨hm,_,he,_⟩ := hu 0 (left_mem_Icc.mpr hD.le)
    rw [h₀] at he
    exact Prod.ext h₀ (p.control.unique (p.flow.whole (left_mem_Icc.mpr zero_le_one))
      hm.2 hx.1 he)
  have inc : StrictMonoOn (fun z => (u z).1) (Icc 0 D) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact (show ContinuousOn u (Icc 0 D) from
        fun z hz => (hu z hz).2.2.2.continuousAt.continuousWithinAt).fst
    · intro z hz
      obtain ⟨hm,_,_,hd⟩ := hu z (interior_subset hz)
      have he : HasDerivAt (fun t => (u t).1) (p.field (u z)).1 z :=
        (hasFDerivAt_fst (𝕜 := ℝ) (p := u z)).comp_hasDerivAt z hd
      rw [he.deriv]
      exact p.flow.positive.trans_le (p.flow.speed _ hm)
  let v := fun z => u (z-a)
  have hv (z) (hz : z ∈ Icc a (a+D)) :
      v z ∈ Icc (0:ℝ) 1 ×ˢ port R η e ∧ HasDerivAt v (p.field (v z)) z := by
    obtain ⟨hm,_,_,hd⟩ := hu (z-a) ⟨sub_nonneg.mpr hz.1,by linarith [hz.2]⟩
    have hh := hd.scomp z ((hasDerivAt_id' z).sub_const a)
    rw [one_smul] at hh
    exact ⟨hm,hh⟩
  have hv₀ : v a = (0,x) := by simpa [v] using hstart
  have eq : EqOn γ (p.embed ∘ v) (Icc a (min B (a+D))) := by
    apply agree hl (fun z hz => hγ z ⟨hz.1,hz.2.trans (min_le_left _ _)⟩)
    · intro z hz
      obtain ⟨hm,hd⟩ := hv z ⟨hz.1,hz.2.trans (min_le_right _ _)⟩
      rw [Function.comp_apply,← p.flow.push _ hm]
      exact (p.flow.smooth _ hm).hasFDerivAt.comp_hasDerivAt z hd
    · rw [Function.comp_apply,hv₀,ha,(p.start x hx.1).1]
  have hle : a+D ≤ B := by
    by_contra! hlt
    have hm : B-a ∈ Icc 0 D := ⟨sub_nonneg.mpr hab.le,by linarith⟩
    have lo := inc (left_mem_Icc.mpr hD.le) hm (sub_pos.mpr hab)
    have hi := inc hm (right_mem_Icc.mpr hD.le) (by linarith)
    apply hb (v B) ⟨⟨h₀.symm.trans_lt lo,hi.trans_eq h₁⟩,(hu _ hm).1.2⟩
    exact eq ⟨hab.le,le_min le_rfl hlt.le⟩
  rw [min_eq_right hle] at eq
  refine ⟨a+D,hle,_,le_add_of_nonneg_right hD.le,v,hv₀,?_,rfl,fun z hz =>
    ⟨(hv z hz).1,eq hz,(hv z hz).2⟩⟩
  simpa [v] using h₁

end Passage

namespace Network

variable {V J : Type} {A : ℝ} {g : Graph V J b} {p : Network N G R η g} {i k : V} {y : E}

/-- A local test at each visited section, with no subsequent time,
point or edge path specified. -/
def Ports (p : Network N G R η g) (γ : ℝ → U) (A B : ℝ) :=
  ∀ a ∈ Ico A B, ∀ i, ∀ x ∈ square η, γ a = (p.site i).embed x →
    ∃ j, g.src j = i ∧ (p.tube j).Admits x

def Clear (p : Network N G R η g) (k : V) :=
  ∀ j, ∀ z ∈ Ioo (0:ℝ) 1 ×ˢ port R η (g.action j),
    ∀ y ∈ square η, (p.site k).embed y ≠ (p.tube j).embed z

theorem Ports.continues (hm : p.Ports γ A B) (h : Width b R η) (hl : LocallyLipschitz G)
    (hγ : ∀ z ∈ Icc A B, HasDerivAt γ (G (γ z)) z)
    (hc : p.Clear k) (hy : y ∈ square η) (hb : γ B = (p.site k).embed y) :
    p.Continues γ A B := by
  intro a ha i x hx he
  obtain ⟨j,rfl,hx'⟩ := hm a ha i x hx he
  obtain ⟨c,hc',w,hw⟩ := hx'.crosses h hl
    (fun z hz => hγ z (Icc_subset_Icc ha.1 le_rfl hz)) ha.2 he
    (fun z hz => by rw [hb]; exact hc j z hz y hy)
  exact ⟨j,c,w,rfl,hc',hw⟩

theorem decode [Finite J] (h : Width b R η) (hd : p.Distinct) (hs : ∀ j, (p.tube j).Separated)
    (hl : LocallyLipschitz G) (hγ : ∀ z ∈ Icc A B, HasDerivAt γ (G (γ z)) z)
    (hm : p.Ports γ A B) (hc : p.Clear k) (hab : A ≤ B)
    (hx : x ∈ square η) (hy : y ∈ square η)
    (ha : γ A = (p.site i).embed x) (hb : γ B = (p.site k).embed y) :
    ∃ l, p.Path γ A i x l B k y ∧ Run g i ((p.site i).read b x) l k ((p.site k).read b y) :=
  (finite_path h hd hs (fun z hz => (hγ z hz).continuousAt.continuousWithinAt)
    (hm.continues h hl hγ hc hy hb) hab hx hy ha hb).2

end Network
end Stability.Period.Routing.Chart.Segment
