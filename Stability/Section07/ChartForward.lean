import Stability.Section07.ChartRegions

/-! Ordinary forward executions of a single unweighted chart. The
input e plays no role in these paths or in either displayed length. -/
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

def scale (F : Constants K) (j : ℕ) := Angle.scale 1 (Parameter.base ^ F.m) j

theorem scale_pos (F : Constants K) (j : ℕ) : 0 < scale F j :=
  Angle.scale_pos zero_lt_one (by linarith [F.large]) _

def hit (P : Chart) (x : U) := Ray (P.success.Q x)

structure Epoch (P : Chart) (v : ℝ → U) (x y : ℝ) : Prop where
  lt : x < y
  path : ∀ s ∈ Icc x y, v s ∈ P.N ∧ HasDerivAt v (P.G (v s)) s
  first : P.hit (v x)
  last : P.hit (v y)
  inside : ∀ s ∈ Ioo x y, ¬ P.hit (v s)

def Display (P : Chart) (F : Constants K) (j n : ℕ) (v : ℝ → U) (x y : ℝ) :=
  (∃ t ∈ Icc x y, v t ∈ P.A ∧ |read P.D (v t)/scale F j - 1| < F.δ/40) ∧
  ∃ t ∈ Ioo x y, v t ∈ P.B ∧ |read P.D (v t)/scale F (j+F.T j n) - 1| < F.δ/40

structure Sound (P : Chart) (F : Constants K) : Prop where
  finite : ∀ v x y, P.Epoch v x y → ∃ j n, P.Display F j n v x y
  infinite : ∀ v (t : ℕ → ℝ), Tendsto t atTop atTop → (∀ i, P.Epoch v (t i) (t (i+1))) →
    ∃ j n, ¬ Rates.Universal.U j n ∧ ∀ i, P.Display F j n v (t i) (t (i+1))

variable {hr : 0 < (r:ℝ)} {hw : F.w = 2*Real.pi*(r:ℝ)}

theorem to_epoch (h : (P.site F r hr hw).Epoch e v x y) : P.Epoch v x y := by
  obtain ⟨ht,hl,ha,hb,hi⟩ := h
  simp only [site,L,probe_field,probe_q] at hl ha hb hi
  exact ⟨ht,hl,ha,hb,hi⟩

theorem to_displays {j n : ℕ} (h : P.Display F j n v x y) (e : ℕ) :
    (P.site F r hr hw).Displays e j n v x y := by
  simp only [Probe.Site.Displays,site,read_promote]
  exact h

theorem Sound.forward (h : P.Sound F) (hr : 0 < (r:ℝ)) (hw : F.w = 2*Real.pi*(r:ℝ)) :
    (P.site F r hr hw).ForwardGraph := by
  refine ⟨P.bounded,fun e v x y hxy => ?_,fun e v t ht hE => ?_⟩
  · obtain ⟨j,n,hd⟩ := h.finite v x y (to_epoch hxy)
    exact ⟨j,n,to_displays hd e⟩
  obtain ⟨j,n,hn,hd⟩ := h.infinite v t ht (fun i => to_epoch (hE i))
  exact ⟨j,n,hn,fun i => to_displays (hd i) e⟩

end Chart
end Stability.Radial.Lift
