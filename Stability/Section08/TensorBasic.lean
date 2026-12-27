import Stability.Section08.Base

/-! # The tensor coordinates and their quadratic constraints

The first block records the original direction. The second block
uses all ordered words of length k, including repeated letters.
Both blocks have squared norm 1/2 on a lifted unit direction. -/
noncomputable section
namespace Stability.Uniform.Tensor
open Set Filter Topology Real
open scoped BigOperators ContDiff
variable {ι J : Type} [Fintype ι] [Fintype J] {n k : ℕ}

abbrev V (ι : Type) := ι → ℝ

def sq (x : V ι) : ℝ := ∑ i, x i ^ 2

theorem sq_nonneg' (x : V ι) : 0 ≤ sq x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sq_cont : ContDiff ℝ ∞ (sq (ι := ι)) := by unfold sq; fun_prop

theorem sq_scale (c : ℝ) (x : V ι) : sq (c • x) = c^2 * sq x := by
  simp only [sq,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

theorem single_sq (x : V ι) (i : ι) : x i ^ 2 ≤ sq x :=
  Finset.single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem abs_le_root (x : V ι) (i : ι) : |x i| ≤ √(sq x) := by
  simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt (single_sq x i)

theorem abs_le_unit {x : V ι} (hx : sq x ≤ 1) (i : ι) : |x i| ≤ 1 :=
  (abs_le_root x i).trans (by simpa using Real.sqrt_le_sqrt hx)

theorem norm_le_sq (x : V ι) : ‖x‖^2 ≤ sq x := by
  have hl : ‖x‖ ≤ √(sq x) :=
    (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr (fun i => abs_le_root x i)
  simpa [Real.sq_sqrt (sq_nonneg' x)] using pow_le_pow_left₀ (norm_nonneg _) hl 2

theorem unit_norm {x : V ι} (hx : sq x = 1) : ‖x‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  exact fun i => abs_le_unit hx.le i

abbrev Word (n k : ℕ) := Fin k → Fin n
abbrev Axis (n k : ℕ) := Fin n ⊕ Word n k
abbrev State (n k : ℕ) := V (Axis n k)

def core (y : State n k) (i : Fin n) := y (.inl i)
def block (y : State n k) (w : Word n k) := y (.inr w)
def mono (x : V (Fin n)) (w : Word n k) := ∏ i, x (w i)

theorem sq_parts (y : State n k) : sq y = sq (core y) + sq (block y) :=
  Fintype.sum_sum_type (fun a => y a ^ 2)

theorem sq_mono (x : V (Fin n)) : sq (mono (k := k) x) = (sq x)^k := by
  simp only [sq,mono,← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (i : Fin n) => x i ^ 2)]
  simp

def half := √((1:ℝ)/2)
theorem half_pos : 0 < half := by unfold half; positivity
theorem half_sq : half^2 = 1/2 := Real.sq_sqrt (by norm_num)
theorem half_lower : 1/2 ≤ half := by nlinarith [half_pos, half_sq]

def lift (k : ℕ) (σ : ℝ) (x : V (Fin n)) : State n k :=
  Sum.elim (half • x) ((σ*half) • mono x)

theorem lift_core (σ : ℝ) (x : V (Fin n)) : core (lift k σ x) = half • x := rfl
theorem lift_block (σ : ℝ) (x : V (Fin n)) :
    block (lift k σ x) = (σ*half) • mono x := rfl

def sheet (n k : ℕ) : Set (State n k) :=
  {y | ∃ (σ : ℝ) (x : V (Fin n)), σ^2 = 1 ∧ sq x = 1 ∧ y = lift k σ x}

theorem lift_unit {σ : ℝ} {x : V (Fin n)} (hs : σ^2 = 1) (hx : sq x = 1) :
    sq (lift k σ x) = 1 := by
  rw [sq_parts,lift_core,lift_block,sq_scale,sq_scale,sq_mono,hx,mul_pow,hs,half_sq]
  ring

abbrev Constraint (n k : ℕ) := Option (Word n k × Fin k × Fin n)

/-- The balance of the two blocks and the relations obtained by
changing one letter at a time. -/
def rel (y : State n k) : V (Constraint n k)
  | none => sq (core y) - sq (block y)
  | some (w,j,i) => core y i * block y w - core y (w j) * block y (Function.update w j i)

def penalty (y : State n k) := sq (rel y)

theorem penalty_nonneg (y : State n k) : 0 ≤ penalty y := sq_nonneg' _

theorem mono_update (x : V (Fin n)) (w : Word n k) (j : Fin k) (i : Fin n) :
    mono x (Function.update w j i) =
      x i * ∏ l ∈ Finset.univ.erase j, x (w l) := by
  rw [mono,← Finset.mul_prod_erase _ _ (Finset.mem_univ j),Function.update_self]
  exact congrArg (x i * ·) (Finset.prod_congr rfl fun l hl => by
    rw [Function.update_of_ne (Finset.mem_erase.mp hl).1])

theorem lift_rel {σ : ℝ} {x : V (Fin n)} (hs : σ^2 = 1) (hx : sq x = 1) :
    rel (lift k σ x) = 0 := by
  funext i
  rcases i with _ | ⟨w,j,i⟩
  · simp only [rel,lift_core,lift_block,sq_scale,sq_mono,hx,mul_pow,hs,one_pow,
      Pi.zero_apply]
    ring
  simp only [rel,lift_core,lift_block,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  rw [mono_update, mono,← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  ring

end Stability.Uniform.Tensor
