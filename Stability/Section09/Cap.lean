import Stability.Section09.Square

/-! # Coordinates and tangencies for the pair of unit spheres -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

abbrev Cap (ι : Type) := Vec (Option ι)

def cap (w : ℝ) (x : Vec ι) : Cap ι := fun i => i.elim w x

def body (x : Cap ι) : Vec ι := fun i => x (some i)

@[simp] theorem top_cap (w : ℝ) (x : Vec ι) : cap w x none = w := rfl

@[simp] theorem body_cap (w : ℝ) (x : Vec ι) : body (cap w x) = x := rfl

@[simp] theorem cap_body (x : Cap ι) : cap (x none) (body x) = x := by
  funext i
  cases i <;> rfl

theorem body_continuous : Continuous (body (ι := ι)) :=
  continuous_pi fun i => continuous_apply (some i)

theorem cap_deriv {w : ℝ → ℝ} {x : ℝ → Vec ι} {u : ℝ} {z : Vec ι} {t : ℝ}
    (hw : HasDerivAt w u t) (hx : HasDerivAt x z t) :
    HasDerivAt (fun s => cap (w s) (x s)) (cap u z) t := by
  apply hasDerivAt_pi.mpr
  rintro (_ | i)
  · exact hw
  · exact hasDerivAt_pi.mp hx i

theorem body_deriv {x : ℝ → Cap ι} {z : Cap ι} {t : ℝ} (h : HasDerivAt x z t) :
    HasDerivAt (body ∘ x) (body z) t :=
  hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mp h (some i)

variable [Fintype ι]

theorem prod_cap (x z : Cap ι) :
    prod x z = x none * z none + prod (body x) (body z) := by
  rw [prod,Fintype.sum_option]
  rfl

theorem size_cap (x : Cap ι) : size x = (x none)^2 + size (body x) := by
  rw [size,prod_cap,pow_two]
  rfl

theorem prod_sub (x y z : Vec ι) : prod x (y-z) = prod x y - prod x z := by
  simp [prod,mul_sub,Finset.sum_sub_distrib]

theorem prod_smul (t : ℝ) (x y : Vec ι) : prod x (t • y) = t * prod x y := by
  simp [prod,Finset.mul_sum,mul_left_comm]

theorem prod_comm (x y : Vec ι) : prod x y = prod y x :=
  Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem smul_prod (t : ℝ) (x y : Vec ι) : prod (t • x) y = t * prod x y := by
  rw [prod_comm,prod_smul,prod_comm]

def baseRate (Y : Cap ι) (P : Vec ι) : Cap ι :=
  let w := Y none
  let y := body Y
  cap (-w^2 * prod y P) (w • (P - prod y P • y))

def accRate (U : Cap ι) (g : Vec ι) : Cap ι :=
  let u := body U
  let d := 1 + U none
  cap (-d * prod u g) (d • g - prod u g • u)

theorem baseRate_tangent {Y : Cap ι} (hy : size Y = 1) (P : Vec ι) :
    prod Y (baseRate Y P) = 0 := by
  rw [size_cap,size] at hy
  rw [prod_cap,baseRate]
  simp only [top_cap,body_cap,prod_smul,prod_sub]
  rw [show prod (body Y) (body Y) = 1 - Y none ^ 2 by linarith]
  ring

theorem accRate_tangent {U : Cap ι} (hu : size U = 1) (g : Vec ι) :
    prod U (accRate U g) = 0 := by
  rw [size_cap,size] at hu
  rw [prod_cap,accRate]
  simp only [top_cap,body_cap,prod_smul,prod_sub]
  rw [show prod (body U) (body U) = 1 - U none ^ 2 by linarith]
  ring

end Stability.Reward
