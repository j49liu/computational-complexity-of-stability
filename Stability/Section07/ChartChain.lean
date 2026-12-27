import Stability.Section07.ChartGlue

/-! # The complete reference trajectory, with its time origin on the private section -/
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

theorem Chain.visits {B : ℝ} (c : P.Chain F e n B) :
    ∃ v, P.Visits F e n B v := by
  obtain ⟨u,hu,hb⟩ := (c.A 0).inspect
  obtain ⟨b,hpos,hd⟩ := P.separation (K := K)
  obtain ⟨t,ht,step,mono,cover⟩ := schedule (fun i => (c.A i).D) hpos (fun i => hd _ _ _ _) (-u)
  obtain ⟨v,hv⟩ := c.glue step mono cover
  have eq (i : ℤ) : v (t i) = (c.A i).path 0 := by
    rw [hv i _ (left_mem_Icc.mpr (mono (by omega)).le),sub_self]
  have live (s : ℝ) : v s ∈ P.C := by
    obtain ⟨i,hi⟩ := cover s
    have h := Ico_subset_Icc_self hi
    rw [hv i _ h]
    exact (c.A i).live _ (c.local_time step i h)
  refine ⟨v,⟨live,c.move step mono cover hv⟩,?_,?_,?_,?_⟩
  · have hs : (0:ℝ) ∈ Icc (t 0) (t (0+1)) := by
      rw [step,ht]
      exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
    intro ray
    rw [hv 0 _ hs,ht,zero_sub,neg_neg] at ray
    exact disjoint_left.mp P.privateB hb (P.success.ray_mem ray)
  · intro s hs
    obtain ⟨i,hi⟩ := cover s
    have h := Ico_subset_Icc_self hi
    rw [hv i _ h] at hs ⊢
    exact (c.A i).left _ (c.local_time step i h) hs
  · intro s hs
    obtain ⟨i,hi⟩ := cover s
    have h := Ico_subset_Icc_self hi
    rw [hv i _ h] at hs ⊢
    exact (c.A i).right _ (c.local_time step i h) hs
  intro s
  obtain ⟨i,hi⟩ := cover s
  refine ⟨t (i+1),hi.2,(step i).le.trans (add_le_add hi.1 (c.upper i)),?_⟩
  rw [eq]
  exact (c.A (i+1)).first

def Arcs (P : Chart) (F : Constants K) :=
  ∃ C : ℝ, 0 < C ∧ ∃ p : ℕ, ∀ e n, ¬ Rates.Universal.U e n →
    Nonempty (P.Chain F e n (timed F C p e n))

theorem Arcs.supplies (h : P.Arcs F) : P.Supplies F := by
  obtain ⟨C,hC,p,H⟩ := h
  refine ⟨C,hC,p,fun e n hn => ?_⟩
  obtain ⟨c⟩ := H e n hn
  exact c.visits

end Chart
end Stability.Radial.Lift
