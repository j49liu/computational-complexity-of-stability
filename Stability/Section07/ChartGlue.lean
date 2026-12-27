import Stability.Section07.ChartArc

/-! # Joining consecutive solutions at their common endpoint -/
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

structure Chain (P : Chart) (F : Constants K) (e n : ℕ) (B : ℝ) where
  A : ℤ → P.Arc F e n
  matchEnd : ∀ j, (A j).path (A j).D = (A (j+1)).path 0
  upper : ∀ j, (A j).D ≤ B

variable {B : ℝ} (c : P.Chain F e n B) {t : ℤ → ℝ}

theorem Chain.glue (step : ∀ i, t (i+1) = t i + (c.A i).D) (mono : StrictMono t)
    (cover : ∀ s, ∃ i, s ∈ Ico (t i) (t (i+1))) :
    ∃ v : ℝ → U, ∀ i s, s ∈ Icc (t i) (t (i+1)) → v s = (c.A i).path (s - t i) := by
  choose j hj using cover
  let v := fun s => (c.A (j s)).path (s-t (j s))
  have agree (i : ℤ) (s) (hs : s ∈ Ico (t i) (t (i+1))) : v s = (c.A i).path (s - t i) := by
    have h₁ := mono.lt_iff_lt.mp ((hj s).1.trans_lt hs.2)
    have h₂ := mono.lt_iff_lt.mp (hs.1.trans_lt (hj s).2)
    have he : j s = i := by omega
    simp only [v,he]
  refine ⟨v,fun i s hs => ?_⟩
  rcases hs.2.eq_or_lt with h|h
  · subst s
    rw [agree (i+1) _ (left_mem_Ico.mpr (mono (by omega))),sub_self]
    rw [show t (i+1) - t i = (c.A i).D by rw [step]; ring]
    exact (c.matchEnd i).symm
  exact agree i s ⟨hs.1,h⟩

theorem Chain.local_time (step : ∀ i, t (i+1) = t i + (c.A i).D) (i : ℤ) :
    MapsTo (fun s => s - t i) (Icc (t i) (t (i+1))) (Icc 0 (c.A i).D) := by
  intro s hs
  exact ⟨sub_nonneg.mpr hs.1,sub_le_iff_le_add'.mpr ((step i) ▸ hs.2)⟩

theorem Chain.move (step : ∀ i, t (i+1) = t i + (c.A i).D) (mono : StrictMono t)
    (cover : ∀ s, ∃ i, s ∈ Ico (t i) (t (i+1)))
    (h : ∀ i s, s ∈ Icc (t i) (t (i+1)) → v s = (c.A i).path (s - t i)) :
    ∀ s, HasDerivAt v (P.G (v s)) s := by
  have part (i : ℤ) (s) (hs : s ∈ Icc (t i) (t (i+1))) :
      HasDerivWithinAt v (P.G (v s)) (Icc (t i) (t (i+1))) s := by
    have hm := c.local_time step i
    have hd := ((c.A i).move _ (hm hs)).scomp s
      ((hasDerivAt_id' s).sub_const (t i)).hasDerivWithinAt hm
    rw [one_smul] at hd
    rw [h i _ hs]
    exact hd.congr (h i) (h i _ hs)
  intro s
  obtain ⟨i,hi⟩ := cover s
  have hd := part i s ⟨hi.1,hi.2.le⟩
  rcases hi.1.eq_or_lt with hs|hs
  · subst s
    have hp : t (i-1) < t i := mono (by omega)
    have hm := part (i-1) (t i) (by simpa using right_mem_Icc.mpr hp.le)
    rw [sub_add_cancel] at hm
    have hu := hm.union hd
    rw [Icc_union_Icc_eq_Icc hp.le hi.2.le] at hu
    exact hu.hasDerivAt (Icc_mem_nhds hp hi.2)
  exact hd.hasDerivAt (Icc_mem_nhds hs hi.2)

end Chart
end Stability.Radial.Lift
