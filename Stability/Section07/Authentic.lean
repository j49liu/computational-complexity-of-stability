import Stability.Section07.Retrace

/-! Transfer a complete selected execution to an orbit with arbitrary
continuous squared radius. At an inspection one only needs the two
tests on the protected band. The duration bound concerns the unweighted
reference path and is independent of the radial input. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric

open Set Filter Topology
namespace Inspection
open Sensor Transport
variable (I : Inspection) {J : ℕ} {P : Patch J} {a : ℝ} (O : P.Orbit a)
variable {e n : ℕ} {K : ℝ} {B : Frame e K} {b : Budget} {l : ℕ}

structure Authentic (a : ℝ) (B : Frame e K) (b : Budget) (l n : ℕ) where
  v : ℝ → U
  θ : ℝ → ℝ
  path : ∀ r, HasDerivAt v (I.vector a (v r)) r
  angle : ∀ r, HasDerivAt θ (I.change a (v r)) r
  start : θ 0 ∈ Ioo 0 B.w
  success : ∀ j : ℕ, ∀ r, θ r = j * B.w → 0 < I.change a (v r) ∧
    ∀ s, 0 < s → 1 ≤ I.second a (v r) s
  compact : ∀ r, b.u₀ ≤ delay l (v r)
  first : ∀ r, 1 ≤ I.first a (v r)
  second : ∀ r s, 0 < s → |s / B.S.q n - 1| < B.δ/2 → 1 ≤ I.second a (v r) s
  duration : ∀ (j : ℕ) (x y : ℝ), θ x ∈ Icc (j*B.w) ((j+1:ℝ)*B.w) →
    θ y ∈ Icc (j*B.w) ((j+1:ℝ)*B.w) → y - x ≤ b.duration (B.T n)

theorem passage (h : I.Compiled P) (ha : 0 < a) (A : I.Authentic a B b l n) (ha' : B.a = a)
    (h₀ : O.v 0 = A.v 0) {φ : ℝ → ℝ} (hf : O.Turn (A.θ 0) φ) :
    O.Passage B l b n φ (I.elapsed O) := by
  have hv (t : ℝ) (ht : 0 ≤ t) : O.v t = A.v (I.elapsed O t) :=
    I.retrace O h ha A.path h₀ ht
  have hx (t : ℝ) (ht : 0 ≤ t) : φ t = A.θ (I.elapsed O t) :=
    I.lift_turn O h ha A.path h₀ A.angle hf rfl ht
  refine ⟨?_,(I.elapsed_cont O ha).continuousOn,?_,?_⟩
  · intro j t ht he
    have hs := (O.band t ht.le).1
    obtain ⟨hd,hψ⟩ := A.success j _ ((hx t ht.le).symm.trans he)
    rw [h.gain _ ha _ _ hs,hv t ht.le]
    exact mul_pos (mul_pos (mul_pos (I.den_pos J ha _ hs)
      (zero_lt_one.trans_le (A.first _))) (zero_lt_one.trans_le (hψ _ hs))) hd
  · intro t ht hband
    have hs := (O.band t ht.le).1
    have hv' := hv t ht.le
    refine ⟨hv'.symm ▸ A.compact (I.elapsed O t),
      I.first a (O.v t),I.second a (O.v t) (O.s t),readAt a (O.v t) I.D,
      readAt a (O.v t) I.Y,by rw [hv']; exact A.first _,
      by rw [hv']; exact A.second _ _ hs hband,?_⟩
    convert clock_at (I.speed_cont O ha) ht.le using 1
    · rfl
    rw [ha']
    unfold speed outer den
    ring
  intro j x y h₁ h₂ hφ _
  apply A.duration j
  · rw [← hx x h₁]; exact hφ x (left_mem_Icc.mpr h₂)
  rw [← hx y (h₁.trans h₂)]; exact hφ y (right_mem_Icc.mpr h₂)

end Inspection
end Stability.Radial.Lift
