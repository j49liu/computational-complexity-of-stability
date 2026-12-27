import Stability.Section09.CapReward

/-! # The inverse maps to the open hemispheres and the punctured sphere -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

variable [Fintype ι]

def height (x : Vec ι) := (Real.sqrt (1 + size x))⁻¹
def depth (z : Vec ι) := 2 / (1 + size z)
def up (x : Vec ι) := cap (height x) (height x • x)
def down (z : Vec ι) := cap (depth z - 1) (depth z • z)

theorem radius_pos (x : Vec ι) : 0 < 1 + size x := add_pos_of_pos_of_nonneg one_pos (size_nonneg _)

theorem height_pos (x : Vec ι) : 0 < height x :=
  inv_pos.mpr (Real.sqrt_pos.mpr (radius_pos _))

theorem height_sq (x : Vec ι) : height x ^ 2 = (1 + size x)⁻¹ := by
  rw [height,inv_pow,Real.sq_sqrt (radius_pos _).le]

theorem depth_pos (x : Vec ι) : 0 < depth x := div_pos two_pos (radius_pos _)

@[simp] theorem up_size (x : Vec ι) : size (up x) = 1 := by
  rw [up,size_cap,top_cap,body_cap,size_smul,height_sq,← mul_one_add,
    inv_mul_cancel₀ (radius_pos _).ne']

@[simp] theorem down_size (z : Vec ι) : size (down z) = 1 := by
  rw [down,size_cap,top_cap,body_cap,size_smul,depth]
  have hp := radius_pos z
  field_simp
  ring

@[simp] theorem affine_up (x : Vec ι) : affine (up x) = x := by
  rw [up,affine,top_cap,body_cap,inv_smul_smul₀ (height_pos x).ne']

@[simp] theorem primitive_down (z : Vec ι) : primitive (down z) = z := by
  rw [down,primitive,top_cap,body_cap,add_sub_cancel,inv_smul_smul₀ (depth_pos z).ne']

theorem depth_loss (z : Vec ι) : 1 - down z none ≤ 2 * size z := by
  rw [down,top_cap,depth,sub_sub_eq_add_sub,sub_le_iff_le_add',← sub_le_iff_le_add,
    le_div_iff₀ (radius_pos _)]
  nlinarith [sq_nonneg (size z)]

theorem lift_high {x : Vec ι} [Fintype κ] {z : Vec κ} {c : ℝ}
    (hc : 0 < c) (hc' : c ≤ 1) (hx : c ≤ (1 + size x)⁻¹) (hz : size z ≤ (c/4)^2) :
    4 ≤ payoff c (up x) (down z) := by
  refine reward_high hc ?_ ((depth_loss z).trans ?_)
  · rwa [up,top_cap,height_sq]
  · nlinarith

variable {x : ℝ → Vec ι} {f : Vec ι} {t : ℝ}

theorem height_deriv (hx : HasDerivAt x f t) :
    HasDerivAt (height ∘ x) (-(height (x t))^3 * prod (x t) f) t := by
  have hp := radius_pos (x t)
  have hr := Real.sqrt_pos.mpr hp
  apply ((((size_deriv hx).const_add 1).sqrt hp.ne').inv hr.ne').congr_deriv
  unfold height
  field_simp

theorem depth_deriv (hx : HasDerivAt x f t) :
    HasDerivAt (depth ∘ x) (-(depth (x t))^2 * prod (x t) f) t := by
  have hp := radius_pos (x t)
  apply ((hasDerivAt_const t (2:ℝ)).div ((size_deriv hx).const_add 1) hp.ne').congr_deriv
  unfold depth
  field_simp
  ring

theorem up_deriv (hx : HasDerivAt x f t) :
    HasDerivAt (up ∘ x) (baseRate (up (x t)) f) t := by
  have hd := height_deriv hx
  apply (cap_deriv hd (hd.smul hx)).congr_deriv
  simp only [up,baseRate,top_cap,body_cap,Function.comp_apply,smul_prod]
  congr 1
  · ring
  · module

theorem down_deriv (hx : HasDerivAt x f t) :
    HasDerivAt (down ∘ x) (accRate (down (x t)) f) t := by
  have hd := depth_deriv hx
  apply (cap_deriv (hd.sub_const 1) (hd.smul hx)).congr_deriv
  simp only [down,accRate,top_cap,body_cap,Function.comp_apply,smul_prod]
  congr 1
  · ring
  · module

end Stability.Reward
