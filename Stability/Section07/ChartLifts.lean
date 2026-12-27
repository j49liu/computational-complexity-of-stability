import Stability.Section07.ChartVisits

/-! The selected executions need only satisfy the chart ODE and its
real display equations. Their common compact set gives the two
protected sensor sets, independently of the input scale. -/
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

def timed (F : Constants K) (C : ℝ) (p e n : ℕ) := C*((F.T e n:ℝ)+1)^p

def Supplies (P : Chart) (F : Constants K) :=
  ∃ C : ℝ, 0 < C ∧ ∃ p : ℕ, ∀ e n, ¬ Rates.Universal.U e n →
    ∃ v, P.Visits F e n (timed F C p e n) v

theorem Visits.execution {C M : ℝ} {p : ℕ} (H : P.Visits F e n (timed F C p e n) v)
    (hm : ∀ x ∈ P.C, radius (embed x) ≤ M)
    (hr : 0 < (r:ℝ)) (hw : F.w = 2*Real.pi*(r:ℝ)) :
    Nonempty ((P.site F r hr hw).Execution e n M C p) := by
  obtain ⟨θ,h₀,hθ,hray,hd⟩ := H.angle hr hw
  refine ⟨⟨v,θ,?_,hθ,h₀,?_,fun t => hm _ (H.live.live t),?_,?_,hd⟩⟩
  · intro t
    simp only [site,L,probe_field]
    exact H.live.move t
  · intro j t ht
    simp only [site,L,probe_q]
    exact (hray t).mpr ⟨(j:ℤ),by simpa [site] using ht⟩
  · intro t
    have ha : 0 < (F.frame e).a := Inspection.positive _ _
    have hb : |(F.frame e).a/scale F e - 1| ≤ F.δ/2 :=
      (F.relative e).le.trans (by linarith [F.positive])
    simp only [sensor,site,read_promote]
    exact protected_mem H.live H.left (scale_pos F e) ha hb t
  intro t s hs hb
  simp only [sensor,site,read_promote]
  exact protected_mem H.live H.right (scale_pos F _) hs hb.le t

theorem Supplies.lifts (h : P.Supplies F) (hr : 0 < (r:ℝ)) (hw : F.w = 2*Real.pi*(r:ℝ)) :
    (P.site F r hr hw).Lifts := by
  obtain ⟨M,hM,hm⟩ := P.uniform
  obtain ⟨C,hC,p,h⟩ := h
  refine ⟨M,C,hM,hC,p,fun e n hn => ?_⟩
  obtain ⟨v,hv⟩ := h e n hn
  exact hv.execution hm hr hw

end Chart
end Stability.Radial.Lift
