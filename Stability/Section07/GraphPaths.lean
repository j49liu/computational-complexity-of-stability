import Stability.Section07.Decode
import Stability.Section07.ProbeTests

/-! The remaining decoding condition is on signed traversals of the
chart graph. It contains neither the radius input nor an exponent
of a physical polynomial. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric

open Set Filter Topology
namespace Inspection
open Sensor Transport
variable (I : Inspection) {J : ℕ} {P : Patch J} {a : ℝ} (O : P.Orbit a)
variable {e : ℕ} {K : ℝ} (B : Frame e K) {φ : ℝ → ℝ}

structure Graph (a : ℝ) (M : I.Marker a) where
  sections : I.Sections B a
  slab : Set U
  clear : ∀ u ∉ slab, ∀ s, 0 < s → 1 ≤ I.second a u s
  decode : ∀ (v : ℝ → U) (σ d φ : ℝ → ℝ), ContinuousOn v (Ici 0) →
    ContinuousOn σ (Ici 0) → ContinuousOn d (Ici 0) → ContinuousOn φ (Ici 0) →
    σ 0 = 0 → φ 0 ∈ Ico 0 B.w → Starts (M.Q (v 0)) I.scale (φ 0) →
    (∀ t, 0 ≤ t → 0 < I.first a (v t)) →
    (∀ t, 0 ≤ t → v t ∉ slab → 0 < d t) →
    (∀ t, 0 < t → HasDerivAt σ (d t) t) →
    (∀ t, 0 < t → HasDerivAt v (d t • I.vector a (v t)) t) →
    (∀ t, 0 < t → HasDerivAt φ (d t * I.change a (v t)) t) →
    (∀ j : ℕ, ∀ t, 0 < t → φ t = j * B.w → Ray (M.Q (v t)) ∧ 0 < d t) →
    I.Walk B sections v σ φ

theorem forwardRead (h : I.Compiled P) (ha : 0 < a) {M : I.Marker a}
    (G : I.Graph B a M) : I.ForwardRead O B M := by
  intro z hz hs φ hφ hp hup
  apply I.read O B (L := G.sections) ha hz.2 hφ hp (fun j t ht he => (hup j t ht he).2)
  have hh (t : ℝ) (ht : 0 ≤ t) (h₂ : 1 ≤ I.second a (O.v t) (O.s t)) :
      0 < I.speed O t :=
    mul_pos (mul_pos (mul_pos (O.pos t ht) (I.den_pos J ha _ (O.band _ ht).1))
      (zero_lt_one.trans_le h₂)) (hp t ht)
  refine G.decode O.v (I.elapsed O) (I.speed O) φ O.path
    (I.elapsed_cont O ha).continuousOn (I.speed_cont O ha) hφ.2.1
    time_zero (hφ.1.symm ▸ hz) ?_ hp
    (fun t ht hv => hh t ht (G.clear _ hv _ (O.band t ht).1))
    (fun _ ht => clock_at (I.speed_cont O ha) ht.le)
    (I.direction O h ha) (I.turn O h ha hφ) ?_
  · rw [hφ.1]; exact hs
  intro j t ht he
  have hr := (hup j t ht he).1
  exact ⟨hr,hh _ ht.le (M.outside _ hr _ (O.band _ ht.le).1)⟩

end Inspection
end Stability.Radial.Lift
