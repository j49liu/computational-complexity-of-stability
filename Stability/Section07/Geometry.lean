import Stability.Section07.Authentic
import Stability.Section07.PatchTheorem

/-! Inputs still required from the geometric realization. The
reference trajectories are solutions of the unweighted chart field
on the full real line. Only positive traversals require decoding. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric

open Set Filter Topology
namespace Inspection
open Sensor Transport
variable (I : Inspection) {J : ℕ} {P : Patch J} {a : ℝ} (O : P.Orbit a)
variable {K : ℝ}

structure Geometry (B : Constants K) where
  valid : I.Valid
  scale : 0 < (I.scale:ℝ)
  width : B.w = 2 * Real.pi * (I.scale:ℝ)
  mark : ∀ e, I.Marker (val (Parameter.code B.m e))
  decode : ∀ {J : ℕ} {P : Patch J}, 0 < J → I.Compiled P →
    ∀ e (O : P.Orbit (val (Parameter.code B.m e))), I.ForwardRead O (B.frame e) (mark e)
  executions : ∀ l : ℕ, ∃ b : Budget, ∀ e n, ¬ Rates.Universal.U e n →
    Nonempty (I.Authentic (val (Parameter.code B.m e)) (B.frame e) b l n)

variable {B : Constants K} (g : I.Geometry B)
include g

theorem routes (hj : 0 < J) (h : I.Compiled P) (l : ℕ) :
    ∃ b, P.Routing B l b := by
  obtain ⟨b,hb⟩ := g.executions l
  refine ⟨b,fun e O => I.reports O (B.frame e) h (positive _ _) (g.mark e)
    g.scale g.width (g.decode hj h e O),fun e n hn => ?_⟩
  obtain ⟨A⟩ := hb e n hn
  exact ⟨A.v 0,A.θ 0,A.start,fun O hv _ _ hf =>
    ⟨_,I.passage O h (positive _ _) A rfl hv hf⟩⟩

theorem physical :
    ∃ (J l : ℕ) (P : Patch J) (b : Budget), 0 < J ∧ P.Fits l ∧ P.Sound B.m ∧
      P.Routing B l b := by
  obtain ⟨J,hj,P,h⟩ := ((eventually_gt_atTop 0).and I.compile).exists
  obtain ⟨l,hl⟩ := P.fits.exists
  obtain ⟨b,hb⟩ := I.routes g hj h l
  exact ⟨J,l,P,b,hj,hl,I.sound g.valid h _,hb⟩

theorem degrees (p : ℕ) :
    ∃ d₀, ∀ d ≥ d₀, ∃ D : ChartFamily 2 d K, ∀ e, Gaussian.ZeroJet p (D.V e).field := by
  obtain ⟨_,_,P,_,hj,hl,hs,hr⟩ := I.physical g
  exact P.all_degrees hj hl hs hr p

end Inspection
end Stability.Radial.Lift
