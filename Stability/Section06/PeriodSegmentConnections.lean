import Stability.Section06.PeriodSegmentShrink
import Stability.Section06.PeriodTubeClearance

/-! # Simultaneous connection of every edge of a reversible circuit

A common positive factor shrinks the physical rectangles about their
centers. The two straight collars implement exactly the identity and
the affine transfer in the source coordinates. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Metric Stack Angle Routing.Cross
open Stability.Period.Section (E)
open Stability.Period.Routing.Chart.Tube (Box)
variable {b : ℕ} {R η : ℝ} {e : Move b}

open scoped ContDiff

def verticalEnd (q : E) (c : ℝ) : LinearCollar where
  point := ![q 0,q 1,c]
  tangent := ![0,0,12]
  first := ![1,0,0]
  second := ![0,1,0]
  positive := by
    change 0 < Matrix.det (!![0,0,12; 1,0,0; 0,1,0] : Matrix (Fin 3) (Fin 3) ℝ)
    norm_num [Matrix.det_fin_three]

def horizontal (q : E) (z : ℝ) : U := ![q 0,q 1,z]

def scaled (δ : ℝ) (o x : E) := o + δ • (x-o)

variable {I A : Type} {p : Wire.Block I A} {f : Transfer.Letter I A ≃ Letter b}
  {l : p.Q ↪ ℕ} {δ : ℝ}

theorem verticalEnd_embed (l : p.Q ↪ ℕ) (i : p.Q) (o x : E) (c s t : ℝ) :
    (verticalEnd (siteCenter l i o) c).embed s (t,δ • (x-o)) =
      horizontal (siteCenter l i (scaled δ o x)) (c + (t-s)*12) := by
  funext k
  fin_cases k <;> simp [verticalEnd,LinearCollar.embed,LinearCollar.line,horizontal,scaled,siteCenter]
  ring

theorem scaled_arrival (h : 1 < R) (e : Move b) (x : E) :
    (fun k => (0:E) k + ratio R e k * (δ • (x-focus R e)) k) =
      δ • (act R e x - focus R (reverse e)) := by
  funext k
  rw [centered h e]
  simp only [Pi.zero_apply,zero_add,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

def leftEnd (l : p.Q ↪ ℕ) (R : ℝ) (f : Transfer.Letter I A ≃ Letter b) (j : WireEdge p) :=
  verticalEnd (exitCenter l R f j) 1

def rightEnd (l : p.Q ↪ ℕ) (hR : 1 < R) (f : Transfer.Letter I A ≃ Letter b) (j : WireEdge p) :=
  (verticalEnd (entryCenter l R f j) (-1)).retarget 0 _ (ratio_pos hR ((wireGraph p f).action j))

structure Connections (l : p.Q ↪ ℕ) (R η M : ℝ) (f : Transfer.Letter I A ≃ Letter b) where
  δ : ℝ
  small : 0 < δ ∧ δ < 1/2
  embed : WireEdge p → Box → U
  smooth : ∀ j, ∀ z ∈ extended R η δ ((wireGraph p f).action j), ContDiffAt ℝ ∞ (embed j) z
  regular : ∀ j, ∀ z ∈ extended R η δ ((wireGraph p f).action j),
    (fderiv ℝ (embed j) z).IsInvertible
  injective : ∀ j, InjOn (embed j) (extended R η δ ((wireGraph p f).action j))
  separate : Pairwise fun i j =>
    Disjoint (embed i '' extended R η δ ((wireGraph p f).action i))
      (embed j '' extended R η δ ((wireGraph p f).action j))
  avoids : ∀ j, Disjoint (embed j '' extended R η δ ((wireGraph p f).action j)) (Bend.slab M)
  initial : ∀ j, ∀ t ∈ Icc (-δ) δ, ∀ x, embed j (t,x) =
    horizontal (siteCenter l j.src (scaled δ (focus R ((wireGraph p f).action j)) x)) (1+(t-0)*12)
  terminal : ∀ j, ∀ t ∈ Icc (1-δ) (1+δ), ∀ x, embed j (t,x) =
    horizontal (siteCenter l j.dst (scaled δ (focus R (reverse ((wireGraph p f).action j)))
      (act R ((wireGraph p f).action j) x))) (-1+(t-1)*12)

def Connections.clear {M : ℝ} (c : Connections l R η M f) : Prop :=
  ∀ j, ∀ z ∈ Ioo (0:ℝ) 1 ×ˢ closure (port R η ((wireGraph p f).action j)),
    M < c.embed j z 0 ∨ 1 < |c.embed j z 2|

theorem wire_tubes_clear (l : p.Q ↪ ℕ) (f : Transfer.Letter I A ≃ Letter b) (h : Width b R η) (M : ℝ) :
    ∃ c : Connections l R η M f, c.clear := by
  let : Finite (WireEdge p) := WireEdge.finite p f
  obtain ⟨φ,ε,δ,hd,he,hb,hl,hr,⟨c⟩,hc⟩ := Bend.vertical_clear_tubes
    (exitCenter_injective l f h) (entryCenter_injective l f h)
    M (leftEnd l R f) (rightEnd l h.large f) (fun _ => ⟨rfl,rfl⟩)
    (fun j => ⟨by simp [rightEnd,LinearCollar.retarget,verticalEnd],rfl⟩)
    (fun j => by simp [leftEnd,rightEnd,LinearCollar.retarget,verticalEnd])
  let e := (wireGraph p f).action
  let ψ (j : WireEdge p) := shrink δ (focus R (e j))
  have hm (j) : MapsTo (ψ j) (extended R η δ (e j)) (c.chart j).source := by
    rw [c.source]
    exact h.shrink_maps hd he _
  have hsub (j) : ((c.chart j) ∘ ψ j) '' extended R η δ (e j) ⊆ (c.chart j).target :=
    ((c.chart j).mapsTo.comp (hm j)).image_subset
  refine ⟨⟨δ,⟨hd,hb⟩,fun j => (c.chart j) ∘ ψ j,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro j z hz
    exact (c.smooth _ _ (hm j hz)).comp z (shrink_smooth _ _).contDiffAt
  · intro j z hz
    have h₁ := (c.smooth _ _ (hm j hz)).differentiableAt (by simp)
    have h₂ : DifferentiableAt ℝ (ψ j) z := (shrink_smooth _ _).differentiable (by simp) z
    rw [fderiv_comp _ h₁ h₂]
    exact (c.regular _ _ (hm j hz)).comp (shrink_regular hd _ _)
  · exact fun j => (c.chart j).injOn.comp (shrink_inj hd _).injOn (hm j)
  · exact fun i j hij => (c.disjoint hij).mono (hsub i) (hsub j)
  · exact fun j => (c.avoid j).mono_left (hsub j)
  · intro j t ht x
    rw [Function.comp_apply,c.forward]
    change φ j (t,δ • (x-focus R (e j))) = _
    rw [hl j t ht]
    exact verticalEnd_embed _ _ _ _ _ _ _
  · intro j t ht x
    rw [Function.comp_apply,c.forward]
    change φ j (t,δ • (x-focus R (e j))) = _
    rw [hr j t ht,rightEnd,LinearCollar.retarget_embed,scaled_arrival h.large]
    exact verticalEnd_embed _ _ _ _ _ _ _

  · intro j z hz
    change M < ((c.chart j) ∘ ψ j) z 0 ∨ 1 < |((c.chart j) ∘ ψ j) z 2|
    have hm' := hm j (show z ∈ extended R η δ (e j) from
      ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,hz.2⟩)
    rw [c.source] at hm'
    rw [Function.comp_apply,c.forward]
    exact hc j z.1 hz.1 (ψ j z).2 (mem_ball_zero_iff.mp hm'.2)

theorem wire_tubes (l : p.Q ↪ ℕ) (f : Transfer.Letter I A ≃ Letter b) (h : Width b R η) (M : ℝ) :
    Nonempty (Connections l R η M f) :=
  (wire_tubes_clear l f h M).nonempty

end Stability.Period.Routing.Chart.Segment
