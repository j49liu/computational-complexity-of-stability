import Stability.Section07.Geometry

/-! A traversal of the inspection slab gives a valid radius reading,
even if the signed clock reverses inside the slab. At least one hit
of each intermediate clock value has nonnegative velocity. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric

open Set Filter Topology
namespace Inspection
open Sensor Transport
variable (I : Inspection) {J : ℕ} {P : Patch J} {a : ℝ} (O : P.Orbit a)
variable {e : ℕ} {K : ℝ} (B : Frame e K) {φ : ℝ → ℝ}

theorem hit {f d : ℝ → ℝ} {x y z : ℝ} (hx : 0 < x) (hy : x ≤ y)
    (hc : ContinuousOn f (Ici 0)) (hd : ∀ t, 0 < t → HasDerivAt f (d t) t)
    (h₁ : f x < z) (h₂ : z < f y) :
    ∃ t ∈ Icc x y, f t = z ∧ 0 ≤ d t := by
  by_contra! hh
  exact h₂.not_ge (image_le_of_deriv_right_lt_deriv_boundary
    (f := f) (f' := d) (B := fun _ => z) (B' := fun _ => 0) (a := x) (b := y)
    (hc.mono (fun _ ht => hx.le.trans ht.1))
    (fun t ht => (hd t (hx.trans_le ht.1)).hasDerivWithinAt)
    h₁.le (fun _ => hasDerivAt_const _ _)
    (fun t ht => hh t (Ico_subset_Icc_self ht)) (right_mem_Icc.mpr hy))

structure Sections (a : ℝ) where
  A : Set U
  C : Set U
  index : ∀ u ∈ A, 0 < I.first a u →
    1/2 < readAt a u I.D / B.a ∧ readAt a u I.D / B.a < 2
  radius : ∀ u ∈ C, ∀ s, 0 < s → 0 ≤ I.second a u s →
    0 < readAt a u I.D ∧ |s / readAt a u I.D - 1| < 3*B.δ/4

def Spans (L : I.Sections B a) (v : ℝ → U) (σ : ℝ → ℝ) (j n : ℕ) (x y : ℝ) :=
  (∃ t ∈ Icc x y, v t ∈ L.A ∧
    |readAt a (v t) I.D / Angle.scale 1 B.R j - 1| < B.δ/40) ∧
  ∃ r, σ x < r ∧ r < σ y ∧ ∀ t ∈ Icc x y,
    σ t = r → v t ∈ L.C ∧
      |readAt a (v t) I.D / Angle.scale 1 B.R (j+B.T n) - 1| < B.δ/40

def Crosses (L : I.Sections B a) := I.Spans B L O.v (I.elapsed O)

theorem reading {L : I.Sections B a} {x y : ℝ} {j n : ℕ}
    (ha : 0 < a) (hx : 0 < x) (hy : x ≤ y)
    (hpos : ∀ t, 0 ≤ t → 0 < I.first a (O.v t)) (hc : I.Crosses O B L j n x y) :
    j = e ∧ ∃ t ∈ Icc x y, B.Reading n (O.s t) := by
  obtain ⟨⟨t,ht,hA,hd⟩,r,h₁,h₂,hC⟩ := hc
  obtain ⟨hl,hu⟩ := L.index _ hA (hpos _ (hx.le.trans ht.1))
  refine ⟨Angle.static_test zero_lt_one B.large B.small B.near₁ B.near₂ hd hl hu,?_⟩
  obtain ⟨s,hs,he,hv⟩ := hit (d := I.speed O) hx hy (I.elapsed_cont O ha).continuousOn
    (fun _ h => clock_at (I.speed_cont O ha) h.le) h₁ h₂
  have hs' := hx.le.trans hs.1
  have hb := (O.band s hs').1
  have hψ : 0 ≤ I.second a (O.v s) (O.s s) := by
    unfold speed outer at hv
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left hv (hpos s hs'))
      (mul_pos (O.pos s hs') (I.den_pos J ha _ hb))
  obtain ⟨hC',hD⟩ := hC s hs he
  exact ⟨s,hs,j,_,_,hd,hl,hu,fun _ => hD,L.radius _ hC' _ hb hψ⟩

end Inspection
end Stability.Radial.Lift
