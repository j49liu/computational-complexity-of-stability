import Stability.Section09.AffineTests

/-! # Euclidean size and block coordinates of the compactification -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

abbrev Vec (ι : Type) := ι → ℝ

def prod [Fintype ι] (x y : Vec ι) := ∑ i, x i * y i

def size [Fintype ι] (x : Vec ι) := prod x x

def cat (x : Vec ι) (y : Vec κ) : Vec (ι ⊕ κ) := Sum.elim x y

def fst (x : Vec (ι ⊕ κ)) : Vec ι := x ∘ Sum.inl

def snd (x : Vec (ι ⊕ κ)) : Vec κ := x ∘ Sum.inr

@[simp] theorem fst_cat (x : Vec ι) (y : Vec κ) : fst (cat x y) = x := rfl

@[simp] theorem snd_cat (x : Vec ι) (y : Vec κ) : snd (cat x y) = y := rfl

@[simp] theorem cat_join (x : Vec (ι ⊕ κ)) : cat (fst x) (snd x) = x := by
  funext i
  cases i <;> rfl

theorem cat_deriv [Fintype ι] [Fintype κ] {x : ℝ → Vec ι} {y : ℝ → Vec κ}
    {a : Vec ι} {b : Vec κ} {t : ℝ} (hx : HasDerivAt x a t) (hy : HasDerivAt y b t) :
    HasDerivAt (fun s => cat (x s) (y s)) (cat a b) t := by
  apply hasDerivAt_pi.mpr
  rintro (i | i)
  · exact hasDerivAt_pi.mp hx i
  · exact hasDerivAt_pi.mp hy i

variable [Fintype ι]

theorem size_sum (x : Vec ι) : size x = ∑ i, (x i)^2 := by simp [size,prod,pow_two]

theorem size_nonneg (x : Vec ι) : 0 ≤ size x := by
  rw [size_sum]
  exact Finset.sum_nonneg fun i _ => sq_nonneg (x i)

theorem sq_le_size (x : Vec ι) (i : ι) : x i ^ 2 ≤ size x := by
  rw [size_sum]
  exact Finset.single_le_sum (f := fun i => x i^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

@[simp] theorem size_zero : size (0 : Vec ι) = 0 := by simp [size_sum]

@[simp] theorem size_eq_zero (x : Vec ι) : size x = 0 ↔ x = 0 := by
  refine ⟨fun h => funext fun i => ?_,by rintro rfl; exact size_zero⟩
  exact sq_eq_zero_iff.mp (le_antisymm ((sq_le_size x i).trans_eq h) (sq_nonneg _))

theorem size_smul (r : ℝ) (x : Vec ι) : size (r • x) = r^2 * size x := by
  simp [size_sum,smul_eq_mul,mul_pow,Finset.mul_sum]

theorem size_cat [Fintype κ] (x : Vec ι) (y : Vec κ) :
    size (cat x y) = size x + size y := by
  rw [size_sum,Fintype.sum_sum_type,size_sum,size_sum]
  rfl

theorem size_split [Fintype κ] (x : Vec (ι ⊕ κ)) :
    size x = size (fst x) + size (snd x) := by
  simpa only [cat_join] using size_cat (fst x) (snd x)

theorem finite_size {n : ℕ} (x : Fin n → ℝ) : size x = HGAS.normSq x := rfl

theorem size_deriv {x : ℝ → Vec ι} {a : Vec ι} {t : ℝ} (h : HasDerivAt x a t) :
    HasDerivAt (fun s => size (x s)) (2 * prod (x t) a) t := by
  simp only [size_sum,prod,Finset.mul_sum]
  refine HasDerivAt.fun_sum fun i _ => ?_
  convert (hasDerivAt_pi.mp h i).pow 2 using 1
  norm_num [mul_assoc]

theorem size_continuous : Continuous (size (ι := ι)) := by
  unfold size prod
  fun_prop

end Stability.Reward
