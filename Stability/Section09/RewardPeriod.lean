import Plane.ScoreDecay
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The last obstruction in the nonperiodicity proof. A period in affine
time must return both unit rotations. -/
noncomputable section
namespace Stability.Reward
open Real Set

structure Rotation (ω : ℝ) (x y : ℝ → ℝ) : Prop where
  unit : x 0 ^ 2 + y 0 ^ 2 = 1
  dx : ∀ t, 0 ≤ t → HasDerivWithinAt x (-(ω * y t)) (Ici 0) t
  dy : ∀ t, 0 ≤ t → HasDerivWithinAt y (ω * x t) (Ici 0) t

private theorem fixed {f : ℝ → ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt f 0 (Ici 0) t) {T : ℝ} (ht : 0 ≤ T) :
    f T = f 0 := by
  have h₁ := Plane.Escape.anti_ray (g := fun _ => 0) hd (fun _ _ => le_rfl)
  have h₂ := Plane.Escape.anti_ray (f := fun t => -f t) (g := fun _ => -0)
    (fun t h => (hd t h).neg) (fun _ _ => by simp)
  exact le_antisymm (h₁ (mem_Ici.mpr le_rfl) ht ht)
    (neg_le_neg_iff.mp (h₂ (mem_Ici.mpr le_rfl) ht ht))

theorem Rotation.return_angle {ω T : ℝ} {x y : ℝ → ℝ} (h : Rotation ω x y)
    (ht : 0 ≤ T) (hx : x T = x 0) (hy : y T = y 0) :
    ∃ n : ℤ, n * (2 * π) = ω * T := by
  have ha (t : ℝ) := ((hasDerivAt_id' t).const_mul ω).hasDerivWithinAt (s := Ici 0)
  have he (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt (fun t => x t * cos (ω*t) + y t * sin (ω*t)) 0 (Ici 0) t := by
    convert ((h.dx t ht).fun_mul (ha t).cos).fun_add ((h.dy t ht).fun_mul (ha t).sin) using 1
    ring
  have hf (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt (fun t => y t * cos (ω*t) - x t * sin (ω*t)) 0 (Ici 0) t := by
    convert ((h.dy t ht).fun_mul (ha t).cos).fun_sub ((h.dx t ht).fun_mul (ha t).sin) using 1
    ring
  have e := fixed he ht
  have f := fixed hf ht
  simp [hx,hy] at e f
  apply (cos_eq_one_iff _).mp
  linear_combination x 0 * e + y 0 * f + (1 - cos (ω*T)) * h.unit

theorem incompatible {ω T : ℝ} {x y u v : ℝ → ℝ} (hw : Irrational ω)
    (h : Rotation 1 x y) (k : Rotation ω u v) (ht : 0 < T)
    (hx : x T = x 0) (hy : y T = y 0) (hu : u T = u 0) (hv : v T = v 0) : False := by
  obtain ⟨n,hn⟩ := h.return_angle ht.le hx hy
  obtain ⟨m,hm⟩ := k.return_angle ht.le hu hv
  rw [one_mul] at hn
  have hne : (n:ℝ) ≠ 0 := fun he => ht.ne (by simpa [he] using hn)
  apply hw.ne_rational m n
  rw [eq_div_iff hne]
  apply mul_right_cancel₀ (show (2:ℝ)*π ≠ 0 by positivity)
  rw [mul_assoc,hn,hm]

end Stability.Reward
