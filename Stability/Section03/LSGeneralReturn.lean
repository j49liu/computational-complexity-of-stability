import Stability.Section03.LSStrips

/-! The two estimates of Lemma 3.4 for arbitrary strip-dependent
disturbances. The lower cutoff in T may depend on the strip, the
input and the disturbance. All exponents are fixed before these. -/
noncomputable section
namespace Stability.Pulses.Word
open Filter Topology Stability.Pulses.Lie Real Set Rows

variable {w : List Letter} {H N e : ℕ} {q : Perturbation} {R : ℝ} {t : Time}

theorem Driven.restrict {x : ℝ → State} {a b : ℝ} (h : Driven w H N e t q x a b)
    (_ha : a ≤ b) (hb : b ≤ a + c) (hi : |(x a).1| ≤ R) (hr : R+1 ≤ (t:ℝ))
    (hd : drift w.length t < 1)
    (hq : ∀ θ (y : State), |y.1| ≤ R+1 → |q t θ y| ≤ ((t:ℝ)^N)⁻¹)
    (hs : ∀ a b x v d, Trajectory w e H N t x v d a b → a ≤ b → b ≤ a+c →
      |(x a).1|+1 ≤ (t:ℝ) → |(x b).1 - (x a).1| ≤ drift w.length t) :
    ∃ v d, Trajectory w e H N t x v d a b := by
  have hc : ContinuousOn x (Icc a b) := fun s h' => (h.deriv s h').continuousAt.continuousWithinAt
  let d (s : ℝ) := q t s (x s)
  let v (s : ℝ) := driven w center H N ⟨e,t,x s⟩ s (d s)
  have sub (u : ℝ) (hu : u ≤ b) (hh : ∀ s ∈ Icc a u, |(x s).1| ≤ R+1) :
      Trajectory w e H N t x v d a u :=
    ⟨h.cont.mono (Icc_subset_Icc_right hu),
      fun s hs => h.deriv s (Icc_subset_Icc_right hu hs),fun _ _ => rfl,
      fun _ hs _ => hq _ _ (hh _ hs)⟩
  exact ⟨v,d,sub b le_rfl (confined hc hi fun u hu h' =>
    (hs _ _ x _ _ (sub u hu.2 h') hu.1 (hu.2.trans hb) (by linarith)).trans_lt hd)⟩

end Stability.Pulses.Word
