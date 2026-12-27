import Stability.Section09.PhysicalClock

/-! # Physical radius and the polynomial identity required off the origin -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open Tests.Data Rates.Universal
namespace Angular
variable {N H : ℕ}

def V (x : Point N H) := size x / 5

theorem V_cont : Continuous (V (N := N) (H := H)) := size_continuous.div_const _

@[simp] theorem V_zero : V (0 : Point N H) = 0 := by simp [V]

theorem V_norm (x : Point N H) : ‖x‖^2 ≤ 5 * V x := by
  unfold V
  linarith [norm_sq_bound x]

theorem V_pos {x : Point N H} (h : x ≠ 0) : 0 < V x := by
  linarith [V_norm x,sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h)]

theorem V_smul (r : ℝ) (v : Point N H) : V (r • v) = r^2 * V v := by
  rw [V,V,size_smul,mul_div_assoc]

def normalize (x : Point N H) := (Real.sqrt (V x))⁻¹ • x

theorem unit_normalize {x : Point N H} (h : x ≠ 0) : size (normalize x) = 5 := by
  have hp := V_pos h
  rw [normalize,size_smul,inv_pow,Real.sq_sqrt hp.le,inv_mul_eq_iff_eq_mul₀ hp.ne']
  unfold V
  ring

theorem from_normalize {x : Point N H} (h : x ≠ 0) :
    Real.sqrt (V x) • normalize x = x :=
  smul_inv_smul₀ (Real.sqrt_pos.mpr (V_pos h)).ne' _

def inflate (s : ℝ) (v : Point N H) := Real.sqrt s • v

theorem value {s : ℝ} (hs : 0 < s) {v : Point N H} (hv : size v = 5) :
    V (inflate s v) = s := by
  rw [inflate,V_smul,Real.sq_sqrt hs.le,V,hv]
  ring

theorem inflate_inj {s r : ℝ} (hs : 0 < s) (hr : 0 < r) {v w : Point N H}
    (hv : size v = 5) (hw : size w = 5) (he : inflate s v = inflate r w) :
    s = r ∧ v = w := by
  have h : s = r := (value hs hv).symm.trans ((congrArg V he).trans (value hr hw))
  subst r
  exact ⟨rfl,smul_right_injective (Point N H) (Real.sqrt_pos.mpr hs).ne' he⟩

namespace Rotor
variable (A : Rotor N H)

def radial (v : Point N H) (s : ℝ) :=
  -(tagged v ^ 2) + weight v * tagged v * A.observe v * s - s^2

theorem radial_eq {v : Point N H} {q : ℝ} (h : tagged v = weight v * q) (s : ℝ) :
    A.radial v s = rate q (weight v) (A.observe v) s := by
  rw [radial,h,rate]
  ring

structure Shell (e m : ℕ) (F : Point N H → Point N H) : Prop where
  lip : LocallyLipschitz F
  zero : F 0 = 0
  eval : ∀ r : ℝ, 0 < r → ∀ v, size v = 5 →
    F (r • v) = r^(2*m+1) • (A.vector e v + A.radial v (r^2) • v)

variable {A : Rotor N H} {s : ℝ → ℝ} {v : ℝ → Point N H} {C t : ℝ}

theorem Radial.root (h : A.Radial v C s) (ht : 0 ≤ t) :
    HasDerivAt (fun u => Real.sqrt (s u))
      (Real.sqrt (s t) * rate (ratio (v 0)) (weight (v t)) (A.observe (v t)) (s t)) t := by
  have hp := h.1.pos ht
  apply ((h.2 t ht).sqrt hp.ne').congr_deriv
  change (2 * rate _ _ _ _ * s t) / (2 * Real.sqrt (s t)) = _
  rw [div_eq_iff (by positivity)]
  generalize rate (ratio (v 0)) (weight (v t)) (A.observe (v t)) (s t) = a
  linear_combination -2 * a * Real.sq_sqrt hp.le

end Rotor

end Angular
end Stability.Reward
