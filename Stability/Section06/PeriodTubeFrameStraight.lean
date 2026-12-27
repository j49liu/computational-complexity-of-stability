import Stability.Section06.PeriodTubeFrameEnds

/-! # Straight collars for the framed tubes -/

noncomputable section

namespace Stability.Period.Routing.Chart
open Filter Set Topology Stability.Period.Routing.Cross Tube
open Stability.Period.Section (E)
open scoped ContDiff

open Matrix


/-- A straight parametrized collar about a specified center point. -/
structure LinearCollar where
  point : U
  tangent : U
  first : U
  second : U
  positive : 0 < Matrix.det ![tangent,first,second]

namespace LinearCollar

def line (c : LinearCollar) (s t : ℝ) : U := c.point + (t-s) • c.tangent

def embed (c : LinearCollar) (s : ℝ) (z : Box) : U :=
  c.line s z.1 + z.2 0 • c.first + z.2 1 • c.second

variable {c : LinearCollar} {γ : ℝ → U} {s : ℝ}

theorem prescribed (h : γ =ᶠ[𝓝 s] c.line s) :
    EndFrame γ (fun _ => c.first) (fun _ => c.second) s := by
  have hd : HasDerivAt (c.line s) c.tangent s := by
    have h' := (((hasDerivAt_id' s).sub_const s).smul_const c.tangent).const_add c.point
    rw [one_smul] at h'
    exact h'
  apply EndFrame.const
  rw [h.deriv_eq,hd.deriv]
  exact c.positive

/-- Translate the center of a port and apply the two positive coordinate
scales of an affine transfer. -/
def retarget (c : LinearCollar) (offset scale : E) (h : ∀ i, 0 < scale i) : LinearCollar where
  point := c.point + offset 0 • c.first + offset 1 • c.second
  tangent := c.tangent
  first := scale 0 • c.first
  second := scale 1 • c.second
  positive := by
    have hp := c.positive
    rw [← Frame.vol_eq_det,Frame.vol] at hp ⊢
    rw [map_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    exact mul_pos (h 0) (mul_pos (h 1) hp)

theorem retarget_embed (offset scale : E) (h : ∀ i, 0 < scale i) (s t : ℝ) (x : E) :
    (c.retarget offset scale h).embed s (t,x) =
      c.embed s (t,fun i => offset i + scale i * x i) := by
  simp only [embed,line,retarget,smul_smul,add_smul,mul_comm (x 0),mul_comm (x 1)]
  abel

end LinearCollar

/-- If the center arcs have straight ends, both prescribed affine maps
hold on full collars of a common positive size in the resulting charts. -/
theorem straight_arc_charts {ι : Type*} [Finite ι] {a : ι → ℝ → U}
    {left right : ι → LinearCollar} {B : ι → Set U}
    (ha : ∀ i, ∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1), ContDiffAt ℝ ∞ (a i) t)
    (hr : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, deriv (a i) t ≠ 0)
    (hi : ∀ i, InjOn (a i) (Icc (0:ℝ) 1))
    (hd : Pairwise fun i j => Disjoint (a i '' Icc (0:ℝ) 1) (a j '' Icc (0:ℝ) 1))
    (hB : ∀ i, IsClosed (B i)) (havoid : ∀ i, Disjoint (a i '' Icc (0:ℝ) 1) (B i))
    (h₀ : ∀ i, a i =ᶠ[𝓝 0] (left i).line 0)
    (h₁ : ∀ i, a i =ᶠ[𝓝 1] (right i).line 1) :
    ∃ (f : ι → Box → U) (ε δ : ℝ), 0 < δ ∧ δ < ε ∧ δ < 1/2 ∧
      (∀ i t, f i (t,0) = a i t) ∧
      (∀ i, ∀ t ∈ Icc (-δ) δ, ∀ x : E, f i (t,x) = (left i).embed 0 (t,x)) ∧
      (∀ i, ∀ t ∈ Icc (1-δ) (1+δ), ∀ x : E, f i (t,x) = (right i).embed 1 (t,x)) ∧
      Nonempty (TubeCharts f B ε) := by
  obtain ⟨u,v,ε,r,hr',hre,hrh,_,hs,ht,hf⟩ := regular_arc_charts_ends ha hr hi hd hB havoid
    (fun i => LinearCollar.prescribed (h₀ i)) (fun i => LinearCollar.prescribed (h₁ i))
  have hL : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, a i t = (left i).line 0 t := eventually_all.mpr h₀
  have hR : ∀ᶠ t in 𝓝 (1:ℝ), ∀ i, a i t = (right i).line 1 t := eventually_all.mpr h₁
  obtain ⟨p,hp,hp'⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hL
  obtain ⟨q,hq,hq'⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hR
  let δ := min r (min p q)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδr : δ ≤ r := min_le_left _ _
  refine ⟨fun i => framedTube (a i) (u i) (v i),ε,δ,hδ,hδr.trans_lt hre,hδr.trans_lt hrh,
    fun i t => framedTube_axis _ _ _ _,?_,?_,hf⟩
  · intro i t h x
    have hl : δ ≤ p := (min_le_right _ _).trans (min_le_left _ _)
    have he := hp' (Metric.closedBall_subset_closedBall hl
      (show t ∈ Metric.closedBall (0:ℝ) δ by simpa [Real.closedBall_eq_Icc] using h)) i
    obtain ⟨hu,hv⟩ := hs i t (Icc_subset_Icc (neg_le_neg hδr) hδr h)
    change a i t + x 0 • u i t + x 1 • v i t = _
    rw [he,hu,hv]
    rfl
  · intro i t h x
    have hl : δ ≤ q := (min_le_right _ _).trans (min_le_right _ _)
    have he := hq' (Metric.closedBall_subset_closedBall hl
      (show t ∈ Metric.closedBall (1:ℝ) δ by rwa [Real.closedBall_eq_Icc])) i
    obtain ⟨hu,hv⟩ := ht i t (Icc_subset_Icc
      (sub_le_sub_left hδr _) (add_le_add_right hδr _) h)
    change a i t + x 0 • u i t + x 1 • v i t = _
    rw [he,hu,hv]
    rfl

end Stability.Period.Routing.Chart

