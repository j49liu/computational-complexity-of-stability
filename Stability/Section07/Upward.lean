import Stability.Section07.Marker

/-! Reduce the itinerary proof to paths which stay in the positive
region and whose crossings are all forward. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric

open Set Filter Topology
namespace Inspection
open Sensor Transport
variable (I : Inspection) {J : ℕ} {P : Patch J} {a : ℝ} (O : P.Orbit a)
variable {e : ℕ} {K : ℝ} (B : Frame e K)

def ForwardRead (M : I.Marker a) : Prop :=
  ∀ z ∈ Ico 0 B.w, Starts (M.Q (O.v 0)) I.scale z →
    ∀ φ, O.Turn z φ → (∀ t, 0 ≤ t → 0 < I.first a (O.v t)) →
    (∀ j : ℕ, ∀ t, 0 < t → φ t = j * B.w → Ray (M.Q (O.v t)) ∧
      0 < P.gain a (O.v t) (O.s t)) → O.Read B φ

theorem reports (h : I.Compiled P) (ha : 0 < a) (M : I.Marker a)
    (hr : 0 < (I.scale:ℝ)) (hw : B.w = 2 * Real.pi * (I.scale:ℝ))
    (forward : I.ForwardRead O B M) : O.Reports B := by
  by_cases hx : M.Q (O.v 0) = 0
  · exact ⟨0,⟨le_rfl,B.turn.le⟩,fun _ _ => Or.inr (Or.inr (M.vanishes O h ha hx))⟩
  obtain ⟨z,hz,hs⟩ := starts hx hr
  rw [← hw] at hz
  refine ⟨z,Ico_subset_Icc_self hz,fun φ hφ => ?_⟩
  have cut (j : ℕ) (t : ℝ) (ht : 0 < t) (he : φ t = j * B.w) :=
    M.cut O h ha hr hs hφ j ht (by rw [he,hw])
  rcases lt_trichotomy (I.first a (O.v 0)) 0 with hn|he|hp
  · refine Or.inr (Or.inl ⟨hz.2,fun t ht ht' => ?_⟩)
    obtain ⟨c,hc,hg⟩ := M.oriented O h ha ht.le hr (cut 1 t ht (by simpa using ht'))
    rw [hg]
    exact mul_neg_of_pos_of_neg hc hn
  · exact Or.inr (Or.inr (I.frozen O h ha he))
  apply Or.inl
  apply forward z hz hs φ hφ
  · intro t ht
    obtain ⟨c,hc,H⟩ := I.sign O h ha ht
    rw [H]
    exact mul_pos hc hp
  intro j t ht H
  have hy := cut j t ht H
  obtain ⟨c,hc,hg⟩ := M.oriented O h ha ht.le hr hy
  exact ⟨hy,by rw [hg]; exact mul_pos hc hp⟩

end Inspection
end Stability.Radial.Lift
