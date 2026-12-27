import Stability.Section07.UnsignedRay

/-! The graph requirements for the forward implication now concern
ordinary solutions between two consecutive crossings of the ray.
There is no signed clock and no lifted argument in those requirements. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric
open Set Filter Topology

namespace Probe.Site
open Sensor Transport
variable {K : ℝ} {Z : Site K} {e i : ℕ} {x y : ℝ} {u v : ℝ → U} {d σ φ θ : ℝ → ℝ}

/-- One complete epoch in chart time, from the success cut to its next visit. -/
structure Epoch (Z : Site K) (e : ℕ) (v : ℝ → U) (x y : ℝ) : Prop where
  lt : x < y
  live : ∀ s ∈ Icc x y, v s ∈ Z.R.N ∧ HasDerivAt v (field Z.L.G (Z.param e) (v s)) s
  start : Ray (Z.L.Q (Z.param e) (v x))
  finish : Ray (Z.L.Q (Z.param e) (v y))
  inside : ∀ s ∈ Ioo x y, ¬ Ray (Z.L.Q (Z.param e) (v s))

def Displays (Z : Site K) (e j n : ℕ) (v : ℝ → U) (x y : ℝ) :=
  (∃ t ∈ Icc x y, v t ∈ Z.R.A ∧
    |readAt (Z.param e) (v t) Z.D / Angle.scale 1 (Z.B.frame e).R j - 1| < Z.B.δ/40) ∧
  ∃ t ∈ Ioo x y, v t ∈ Z.R.B ∧
    |readAt (Z.param e) (v t) Z.D / Angle.scale 1 (Z.B.frame e).R (j+Z.B.T j n) - 1| < Z.B.δ/40

structure ForwardGraph (Z : Site K) : Prop where
  bounded : Bornology.IsBounded Z.R.N
  single : ∀ e v x y, Z.Epoch e v x y → ∃ j n, Z.Displays e j n v x y
  infinite : ∀ e v (t : ℕ → ℝ), Tendsto t atTop atTop →
    (∀ i, Z.Epoch e v (t i) (t (i+1))) →
    ∃ j n, ¬ Rates.Universal.U j n ∧ ∀ i, Z.Displays e j n v (t i) (t (i+1))

structure Traversal (Z : Site K) (e : ℕ) (u : ℝ → U) (σ d φ : ℝ → ℝ) : Prop where
  path : ContinuousOn u (Ici 0)
  clock : ContinuousOn σ (Ici 0)
  rate : ContinuousOn d (Ici 0)
  phase : ContinuousOn φ (Ici 0)
  zero : σ 0 = 0
  initial : φ 0 ∈ Ico 0 Z.B.w
  starts : Starts (Z.L.Q (Z.param e) (u 0)) Z.r (φ 0)
  active : ∀ t, 0 ≤ t → u t ∈ Z.R.N
  speed : ∀ t, 0 < t → HasDerivAt σ (d t) t
  move : ∀ t, 0 < t → HasDerivAt u (d t • field Z.L.G (Z.param e) (u t)) t
  spin : ∀ t, 0 < t → HasDerivAt φ (d t * Z.turn e (u t)) t
  cut : ∀ j : ℕ, ∀ t, 0 < t → φ t = j * Z.B.w → Ray (Z.L.Q (Z.param e) (u t)) ∧ 0 < d t

def mark (Z : Site K) (i : ℕ) : ℝ := (i+1:ℝ)*Z.B.w

theorem mark_next (Z : Site K) (i : ℕ) : Z.mark (i+1) = (i+2:ℝ)*Z.B.w := by
  simp only [mark,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two]

theorem mark_lt (Z : Site K) (i : ℕ) : Z.mark i < Z.mark (i+1) := by
  rw [mark_next,mark]
  exact mul_lt_mul_of_pos_right (by linarith) Z.B.turn

namespace Traversal
variable (H : Z.Traversal e u σ d φ)
include H

theorem first (i : ℕ) : φ 0 < Z.mark i := H.initial.2.trans_le
  (le_mul_of_one_le_left Z.B.turn.le (by simp))

theorem time_pos (hx : Cut φ (Z.mark i) x) : 0 < x :=
  lt_of_le_of_ne hx.1 (by rintro rfl; exact (H.first i).ne hx.2.1)

theorem crosses (hx : Cut φ (Z.mark i) x) :
    Ray (Z.L.Q (Z.param e) (u x)) ∧ 0 < d x :=
  H.cut (i+1) _ (H.time_pos hx) (by simpa [mark] using hx.2.1)

theorem positive (i : ℕ) (t : ℝ) (ht : 0 < t) (he : φ t = Z.mark i) :
    0 < d t * Z.turn e (u t) := by
  obtain ⟨hr,hp⟩ := H.cut (i+1) _ ht (by simpa [mark] using he)
  exact mul_pos hp (mul_pos Z.pos (Z.L.up _ _ hr
    (Z.upward _ (Inspection.positive _ _) _ hr)))

theorem ray_index {t : ℝ} (ht : 0 ≤ t) (hr : Ray (Z.L.Q (Z.param e) (u t))) :
    ∃ j : ℤ, φ t = (j:ℝ)*Z.B.w := by
  let q (s : ℝ) := (d s : ℂ) * Z.L.H (Z.param e) (u s)
  have hq : ContinuousOn q (Ici 0) := (Complex.continuous_ofReal.comp_continuousOn H.rate).mul
    ((Probe.smooth _ _ _).continuous.comp_continuousOn H.path)
  let Q := Z.L.Q (Z.param e)
  have hQ : ContDiff ℝ 1 Q := Probe.smooth _ _ _
  have hd (s) (hs : 0 < s) : HasDerivAt (Q ∘ u) (q s * Q (u s)) s := by
    have hh := (hQ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s (H.move s hs)
    rw [map_smul,show fderiv ℝ Q _ _ = _ from Z.L.chain_rule _ _,Complex.real_smul] at hh
    simpa only [q,Q,mul_assoc] using hh
  rw [Z.width]
  apply (ray_all (y := Q ∘ u) Z.pos H.starts (hQ.continuous.comp_continuousOn H.path)
    hq hd H.phase _ ht).mp hr
  intro s hs
  convert H.spin s hs using 1
  simp only [q,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero,
    Probe.H,Probe.im,turn]
  ring

theorem no_ray (hx : Cut φ (Z.mark i) x) (hy : Cut φ (Z.mark (i+1)) y)
    {t : ℝ} (ht : t ∈ Ioo x y) : ¬ Ray (Z.L.Q (Z.param e) (u t)) := by
  intro hr
  obtain ⟨j,hj⟩ := H.ray_index (hx.1.trans ht.1.le) hr
  have hm := between_cuts H.phase H.spin (H.positive i) hx (H.first i) hy ht
  rw [mem_Ioo,hj,mark_next,mark,mul_lt_mul_iff_left₀ Z.B.turn,mul_lt_mul_iff_left₀ Z.B.turn] at hm
  have h₁ : (i:ℤ)+1 < j := by exact_mod_cast hm.1
  have h₂ : j < (i:ℤ)+2 := by exact_mod_cast hm.2
  omega

end Traversal
end Probe.Site
end Stability.Radial.Lift
