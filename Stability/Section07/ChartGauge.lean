import Stability.Section07.ChartFrame

/-! # The same rational calibration works for every inspection prefix

Only the two real tails are bounded. They need not decode to valid words. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric
open Set Filter Topology

open Stability.Period.Routing (read read_smooth)
open Stability.Period.Routing.Cross (Poly eval)
open Stability.Period.Routing.Chart (Success probe probe_q probe_field probe_vertical
  promote read_promote boost vertical)
open Sensor Transport
namespace Chart
variable {K : ℝ} {F : Constants K} {P : Chart} {r : ℚ} {e i n : ℕ} {x y : ℝ} {v : ℝ → U}

open Stability.Period (Actions Law)
open Stability.Period.Routing (Paths Close)
open Stability.Period.Routing.Cross (Form)
open Stability.Period.Routing.Chart (Z Frame Negative Constant Realized calibrate_sections)

namespace FrameData
variable {b : FrameData} (W : b.Windows) (f : b.Field)

/-- What is required at a physical inspection. -/
def Prefix (F : Constants K) (η : ℝ) (x : U) (j : ℕ) :=
  x ∈ W.A ∪ W.B ∧ ∃ (w : List ℕ) (u v : ℝ), w.length = j ∧ |u| ≤ η ∧ |v| ≤ η ∧
    f.Vertex b.action b.z x
      (Angle.encode (Parameter.base ^ F.m) (w ++ [1]) u,
       Angle.encode (Parameter.base ^ F.m) (w ++ [2]) v)

structure Accurate (ε : ℝ) : Prop where
  map : Close b.W ε b.p f.F
  first : Close b.W ε b.X (read f.X)
  second : Close b.W ε b.Y (read f.Y)
  unique : ∀ x ∈ Constant b.p b.z b.W, ∃! u, f.Vertex b.action b.z x u
  same : ∀ (γ : ℝ → U) (m : ℝ → ℝ), (∀ t ∈ Law.segment, γ t ∈ Constant b.p b.z b.W) →
    (∀ t ∈ Law.segment, ContDiffAt ℝ 2 γ t) →
    (∀ t ∈ Law.segment, HasDerivAt γ (m t • eval f.G (γ t)) t) →
    ∀ u v, f.Vertex b.action b.z (γ 0) u → f.Vertex b.action b.z (γ 1) v → u = v

theorem approximate (b : FrameData) {ε η : ℝ} (he : 0 < ε) (hη : η < F.δ/1000) :
    ∃ (f : b.Field) (q : ℚ), Accurate f ε ∧
      ∀ W : b.Windows, ∃ R : Reading (W.chart f q) F, R.seen = Prefix W f F η := by
  let M := {x ∈ Constant b.p b.z b.W | read b.plane x = 0}
  obtain ⟨f,q,hF,hX,hY,hm,hu,hs⟩ := calibrate_sections b.paths b.compact b.covered
    b.strip b.smoothX b.smoothY b.directions b.work b.frames b.member b.disk
    M (fun _ h => h.2) (fun _ h => h.1) b.neg b.zero b.base hη he
  refine ⟨f,q,⟨hF,hX,hY,hu,hs⟩,fun W => ⟨⟨Prefix W f F η,?_⟩,rfl⟩⟩
  rintro x _ ⟨hx,w,u,v,rfl,hl,hr,h⟩
  exact hm x ⟨W.vertices hx,W.plane _ hx⟩ _ _ _ w (by linarith [F.large]) hl hr h

end FrameData
end Chart
end Stability.Radial.Lift
