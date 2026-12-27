import Stability.Section06.PeriodTubeControl
import Stability.Section06.PeriodChartRealization

/-! # Traversing a tube between prescribed physical ports -/
noncomputable section
namespace Stability.Period.Routing.Chart.Tube
open Filter Set Topology Stability.Period.Routing.Cross
open Stability.Period.Section (E Control)
open scoped ContDiff

open Stability.Period.Section (code)
variable {ι : Box → U} {D : Data → E} {p : U → Z} {X Y : U → ℝ}
    {K : Set U} {T : Set ℝ} {R : Set E} {r : ℝ} {W : Set Box}

variable {a x y : E} {b : ℝ} {e : Box → E} {G : U → U} {V : Box → Box}

structure Flow (ι : Box → U) (G : U → U) (V : Box → Box) (T : Set ℝ) (R : Set E)
    (e : Box → E) (b : ℝ) : Prop where
  whole : Icc (0:ℝ) 1 ⊆ T
  regular : ContinuousOn V (T ×ˢ R)
  positive : 0 < b
  speed : ∀ z ∈ Icc (0:ℝ) 1 ×ˢ R, b ≤ (V z).1
  tangent : ∀ z ∈ Icc (0:ℝ) 1 ×ˢ R,
    fderiv ℝ (fun u : Box => code e u.1 u.2) z (V z) = 0
  smooth : ∀ z ∈ Icc (0:ℝ) 1 ×ˢ R, DifferentiableAt ℝ ι z
  push : ∀ z ∈ Icc (0:ℝ) 1 ×ˢ R, fderiv ℝ ι z (V z) = G (ι z)

theorem Flow.traverse (g : Flow ι G V T R e b) (h : Control T R e r)
    (ha : Metric.closedBall a r ⊆ R) (hx : x ∈ R) (hy : y ∈ R)
    (h₀ : code e 0 x = a) (h₁ : code e 1 y = a) :
    ∃ (D : ℝ) (v : ℝ → U), 0 < D ∧ D ≤ 1/b ∧ v 0 = ι (0,x) ∧ v D = ι (1,y) ∧
      ∀ t ∈ Icc 0 D, HasDerivAt v (G (v t)) t ∧
        ∃ z ∈ Icc (0:ℝ) 1 ×ˢ R, dist z.2 a < r/2 ∧ code e z.1 z.2 = a ∧ v t = ι z := by
  obtain ⟨u,D,hD,hb,hf,hl,hu⟩ := h.passage g.whole ha g.regular g.positive g.speed g.tangent
  obtain ⟨hs,_,hc,_⟩ := hu 0 (left_mem_Icc.mpr hD.le)
  obtain ⟨he,_,hc',_⟩ := hu D (right_mem_Icc.mpr hD.le)
  have e₀ : u 0 = (0,x) := Prod.ext hf (h.unique (g.whole hs.1) hs.2 hx (by rwa [hc,hf,eq_comm]))
  have e₁ : u D = (1,y) := Prod.ext hl (h.unique (g.whole he.1) he.2 hy (by rwa [hc',hl,eq_comm]))
  refine ⟨D,ι ∘ u,hD,hb,congrArg ι e₀,congrArg ι e₁,fun t ht => ?_⟩
  obtain ⟨hz,hm,hz',hd⟩ := hu t ht
  refine ⟨?_,_,hz,hm,hz',rfl⟩
  rw [Function.comp_apply,← g.push _ hz]
  exact (g.smooth _ hz).hasFDerivAt.comp_hasDerivAt t hd

theorem smooth_realized {d : Success} {L : Poly} {M : Set (U × Form)}
    (f : Realized d K M L) : Smooth K f.F (read f.X) (read f.Y) :=
  ⟨fun _ hx => f.clear.valid.smooth (f.subset hx),fun x _ => read_smooth _ x,
    fun x _ => read_smooth _ x⟩

end Stability.Period.Routing.Chart.Tube
