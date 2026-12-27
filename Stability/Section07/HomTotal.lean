import Stability.Section07.HomTraversal
import Stability.Section07.ChartForward

/-! If the program halts on every input, a positive-speed
trajectory passing the static inspection has finitely many forward hits. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport

open Plane Plane.Pad.Power Radial Radial.Lift Scalar Numeric
open Filter Topology Stability.Uniform
variable {K : ℝ} {Z : Probe.Site K} {P : Radial.Lift.Chart} {F : Constants K} {e : ℕ}
  {γ : ℝ → U} {d σ φ : ℝ → ℝ} {r : ℚ}

open Sensor

theorem total_finite {S Ψ : Test} (hg : Z.ForwardGraph) (h : Z.R.Pass Z.D Z.Y S Ψ)
    (he : Index.Total e) (hd : Continuous d) (hp : ∀ t, 0 ≤ t → 0 < d t)
    (hm : ∀ t, HasDerivAt γ (d t • Probe.field Z.L.G (Z.param e) (γ t)) t)
    (hz : Z.L.Q (Z.param e) (γ 0) ≠ 0)
    (htest : ∀ t, 0 ≤ t → 0 < test Z.D Z.Y S (Z.param e) (γ t) (Z.param e)) :
    {t | 0 ≤ t ∧ Ray (Z.L.Q (Z.param e) (γ t))}.Finite := by
  by_contra hi
  obtain ⟨_,_,_,hs,_,hA,_⟩ := h
  obtain ⟨σ,φ,H,hcut⟩ := positive_traversal Z e hd hp hm
    (fun t ht => hs _ _ (htest t ht).le) hz hi
  choose t ht using hcut
  obtain ⟨v,θ,trace⟩ := H.trace hg.bounded
  obtain ⟨j,n,hn,hj⟩ := hg.infinite e v (σ ∘ t) (trace.unbounded ht)
    (fun i => trace.epoch (ht i) (ht (i+1)))
  obtain ⟨⟨s,hs',hA',hD⟩,_⟩ := trace.passage (ht 0) (ht (0+1)) (hj 0)
  have ha : 0 < Z.param e := Inspection.positive _ _
  obtain ⟨lo,hi⟩ := hA _ ha _ hA' (Z.planeA e _ hA')
    (htest s ((ht 0).1.trans hs'.1)).le
  have hje : j = e := Angle.static_test zero_lt_one (Z.B.frame e).large
    (Z.B.frame e).small (Z.B.frame e).near₁ (Z.B.frame e).near₂ hD lo hi
  exact hn (hje.symm ▸ he n)


end Stability.Homogeneous

