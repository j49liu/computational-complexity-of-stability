import Stability.Section06.PeriodSegmentDrawing
import Stability.Section06.PeriodSegmentExit

/-! # Forward apertures of the smooth boxes

The geometric test involves only positions in a collar. The reference
response has no approximation error. The realized response is within
the port margin by the uniform slice estimate. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Filter Topology Set Stack Routing.Cross Metric
open Stability.Period.Section (E code Control)
open Stability.Period.Routing.Chart.Tube (Box)
variable {b : ℕ} {R η : ℝ} {N : Set U} {e : Move b}
    {K : Set U} {M : Set (U × Form)} {d : Success} {L : Poly}
    {n : Realized d K M L} {p : U → Z} {a : Actions} {X Y : U → ℝ}

variable {V J : Type} {g : Graph V J b}
namespace Drawing
variable (D : Drawing d K N M p a R η g)

structure Gate (i : V) where
  region : Set U
  height : U → ℝ
  vertex : Z
  opened : IsOpen region
  section_in : ∀ x ∈ square η, (D.slice i).face x ∈ region ∧ height ((D.slice i).face x) = 0
  ends : ∀ z ∈ closure region ∩ (N ∩ d.disk), height z ≤ 0
  forward : ∀ z ∈ closure region ∩ N, DifferentiableAt ℝ height z ∧
    (z,fderiv ℝ height z) ∈ M
  constant : closure region ∩ N ⊆ Constant p vertex K
  aperture : ∀ z ∈ frontier region ∩ N, 0 < height z →
    ∃ j, g.src j = i ∧ ∃ t ∈ (D.slice i).time, ∃ x ∈ port R (2*η/5) (g.action j),
      z = (D.slice i).embed (t,x)

def Gate.exit {i : V} (v : D.Gate i) (h : Width b R η) (ht : n.Tracks p) (hc : D.Bounds n) :
    ExitBox n p a (D.network h ht hc) i (N ∩ d.disk) := by
  classical
  let B := {z ∈ frontier v.region ∩ N | 0 < v.height z}
  have hs (z : U) (hz : z ∈ B) : ∃ x : E, (∃ j, g.src j = i ∧ x ∈ port R (2*η/5) (g.action j)) ∧
      dist (pair (n.codes p a z)) x ≤ radius R η := by
    obtain ⟨j,hj,t,hs,x,hx,rfl⟩ := v.aperture z hz.1 hz.2
    exact ⟨x,⟨j,hj,hx⟩,(D.slice i).accuracy (hc.sites i) hs
      (section_mem h.positive (hx.1.trans (by linarith [h.positive])))⟩
  refine ⟨v.region,v.height,(fun z => if hz : z ∈ B then (hs z hz).choose else 0),v.vertex,
    v.opened,v.section_in,(D.slice i).aligned (hc.sites i),v.ends,v.forward,v.constant,?_,?_⟩
  · intro z hz hp
    rw [dite_eq_left (show z ∈ B from ⟨hz,hp⟩)]
    exact (hs z ⟨hz,hp⟩).choose_spec.2
  · intro z hz hp
    rw [dite_eq_left (show z ∈ B from ⟨hz,hp⟩)]
    exact (hs z ⟨hz,hp⟩).choose_spec.1

structure Spacing where
  gate : ∀ i, D.Gate i
  disjoint : Pairwise (fun i k => Disjoint (gate i).region (gate k).region)
  middle : ∀ j, InjOn (D.tube j).embed (Passage.middle R η (g.action j))
  clear : ∀ i j, ∀ z ∈ Ioo (0:ℝ) 1 ×ˢ port R η (g.action j),
    ∀ x ∈ square η, (D.slice i).face x ≠ (D.tube j).embed z

variable {D} (v : D.Spacing) (h : Width b R η) (ht : n.Tracks p) (hc : D.Bounds n)
include v

theorem Spacing.distinct : (D.network h ht hc).Distinct := by
  intro i k x hx y hy he
  change (D.slice i).face x = (D.slice k).face y at he
  have hik : i = k := by
    by_contra hn
    exact disjoint_left.mp (v.disjoint hn) ((v.gate i).section_in x hx).1
      (he.symm ▸ ((v.gate k).section_in y hy).1)
  subst k
  refine ⟨rfl,(hc.sites i).unique (D.slice i).start hx hy ?_⟩
  exact ((D.slice i).aligned (hc.sites i) x hx).symm.trans
    ((congrArg (fun z => pair (n.codes p a z)) he).trans ((D.slice i).aligned (hc.sites i) y hy))

theorem Spacing.separated (j : J) : ((D.network h ht hc).tube j).Separated := by
  refine ⟨?_,v.middle j⟩
  intro z hz
  have hs : Icc (1/3:ℝ) (2/3) ×ˢ port R η (g.action j) ⊆ (D.tube j).region := by
    intro y hy
    exact (D.tube j).range ⟨(D.tube j).whole (Icc_subset_Icc (by norm_num) (by norm_num) hy.1),hy.2⟩
  have hm := closure_minimal hs (D.tube j).compact.isClosed
  rw [closure_prod_eq,isClosed_Icc.closure_eq] at hm
  exact ((D.tube j).smooth z (hm hz)).continuousAt.continuousWithinAt

end Drawing

end Stability.Period.Routing.Chart.Segment
