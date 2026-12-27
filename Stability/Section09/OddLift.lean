import Stability.Section09.RootEliminate
import Stability.Section09.Polar
import Stability.Section02.Homogeneous

/-! # Raising an odd polynomial on the sphere to a common odd degree -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open Tests.Data Rates.Universal
namespace Angular
variable {N H : ℕ}

theorem V_form : Form (V (N := N) (H := H)) := by
  unfold V
  simpa only [div_eq_mul_inv,Rat.cast_inv,Rat.cast_ofNat] using
    (VForm.id (ι := Five N H)).square.mul (Form.rat (5⁻¹))

theorem V_nonneg (x : Point N H) : 0 ≤ V x :=
  div_nonneg (size_nonneg _) (by norm_num)

def lift (d : ℕ) (f : ℝ → ℝ → Point N H → Vec κ) (e b : ℝ) (x : Point N H) :=
  extended d f (Real.sqrt (V x)) e b x

variable {f : ℝ → ℝ → Point N H → Vec κ} {d : ℕ}

theorem lift_form (hd : Odd d) (hf : OddField f) (hp : VClear (withInputs f) d) :
    VForm (withInputs (lift d f)) := extended_form hd hf hp V_form V_nonneg

theorem lift_root (hd : Odd d) (hf : OddField f) (e b : ℝ) (x : Point N H)
    {r : ℝ} (hr : r^2 = V x) : lift d f e b x = extended d f r e b x := by
  unfold lift
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((Real.sq_sqrt (V_nonneg x)).trans hr.symm) with h|h
  · rw [h]
  · rw [h,extended_neg hd hf]

theorem lift_zero (hd : Odd d) (e b : ℝ) : lift d f e b 0 = 0 := by
  simp [lift,extended,zero_pow hd.pos.ne']

theorem lift_scale {f : ℝ → ℝ → Point N H → Point N H} (hd : Odd d) (hf : OddField f) (e b : ℝ) :
    Homogeneous d (lift d f e b) := by
  intro r x
  by_cases hr : r = 0
  · simp [hr,lift_zero hd,zero_pow hd.pos.ne']
  have he : (r * Real.sqrt (V x))^2 = V (r • x) := by
    rw [mul_pow,Real.sq_sqrt (V_nonneg _),V_smul]
  rw [lift_root hd hf e b _ he,lift,extended,extended,mul_inv_rev,
    mul_smul,inv_smul_smul₀ hr,mul_pow,mul_smul]

theorem lift_sphere (hd : Odd d) (hf : OddField f) (e b : ℝ) {v : Point N H}
    (hv : size v = 5) (r : ℝ) (hr : 0 < r) :
    lift d f e b (r • v) = r^d • f e b v := by
  have he : r^2 = V (r • v) := by rw [V_smul,V,hv]; ring
  rw [lift_root hd hf e b _ he,extended,inv_smul_smul₀ hr.ne']

end Angular
end Stability.Reward
