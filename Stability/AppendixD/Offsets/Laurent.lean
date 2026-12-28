import Stability.AppendixD.Arithmetic.Coefficients

/-! Laurent polynomials in s, with coefficients polynomial in the
natural input index. A fixed bivariate polynomial clears all poles.
We carry an integer bound with its primitive recursive printer. -/
noncomputable section
namespace Stability.Isolation.Offsets
open Real MvPolynomial

abbrev Formula := MvPolynomial Bool ℚ

def value (e : ℕ) (s : ℝ) : Formula →+* ℝ :=
  eval₂Hom (Rat.castHom ℝ) (fun i => if i then s else e)

@[simp] theorem value_C (e : ℕ) (s : ℝ) (q : ℚ) : value e s (C q) = q := by
  simp [value]

@[simp] theorem value_index (e : ℕ) (s : ℝ) : value e s (X false) = e := by
  simp [value]

@[simp] theorem value_param (e : ℕ) (s : ℝ) : value e s (X true) = s := by
  simp [value]

structure Entry where
  f : ℕ → ℝ → ℝ
  d : ℕ
  p : Formula
  eval : ∀ e s, 0 < s → value e s p = s^d * f e s
  cap : ℕ → ℕ
  prim : Primrec cap
  bound : ∀ e s, 0 < s → s ≤ 1 → |value e s p| ≤ cap e

namespace Entry
variable {e n : ℕ} {s : ℝ}

def constant (q : ℚ) : Entry where
  f := fun _ _ => q
  d := 0
  p := C q
  eval := by simp
  cap := fun _ => ⌈|(q:ℝ)|⌉₊
  prim := .const _
  bound := fun _ _ _ _ => by simpa using Nat.le_ceil |(q:ℝ)|

def input : Entry where
  f := fun e _ => e
  d := 0
  p := X false
  eval := by simp
  cap := id
  prim := .id
  bound := by simp

def param : Entry where
  f := fun _ s => s
  d := 0
  p := X true
  eval := by simp
  cap := fun _ => 1
  prim := .const _
  bound := fun _ _ hs hs' => by simpa [abs_of_pos hs] using hs'

def reciprocal : Entry where
  f := fun _ s => s⁻¹
  d := 1
  p := 1
  eval := fun _ _ hs => by simp [hs.ne']
  cap := fun _ => 1
  prim := .const _
  bound := by simp

theorem scaled_bound (a : Entry) (hd : a.d ≤ n) (e : ℕ) (hs : 0 < s) (hs' : s ≤ 1) :
    s^n * |a.f e s| ≤ a.cap e := by
  have ha := a.bound e s hs hs'
  rw [a.eval e s hs,abs_mul,abs_of_pos (pow_pos hs _)] at ha
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hs.le hs' hd) (abs_nonneg _)).trans ha

theorem spare_bound (a : Entry) (hd : a.d < n) (e : ℕ) (hs : 0 < s) (hs' : s ≤ 1) :
    |s^n * a.f e s| ≤ a.cap e * s := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ((Nat.zero_le a.d).trans_lt hd).ne'
  rw [abs_mul,abs_of_pos (pow_pos hs _),pow_succ,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (a.scaled_bound (by omega) e hs hs') hs.le

def cleared (a : Entry) (n : ℕ) := (X true)^(n-a.d) * a.p

theorem cleared_eval (a : Entry) (hd : a.d ≤ n) (e : ℕ) (hs : 0 < s) :
    value e s (a.cleared n) = s^n * a.f e s := by
  rw [cleared,map_mul,map_pow,value_param,a.eval e s hs,← mul_assoc,← pow_add,Nat.sub_add_cancel hd]

theorem cleared_zero (a : Entry) (hd : a.d < n) (e : ℕ) :
    value e 0 (a.cleared n) = 0 := by
  simp [cleared,zero_pow (Nat.sub_pos_of_lt hd).ne']

def plus (a b : Entry) : Entry where
  f := fun e s => a.f e s + b.f e s
  d := a.d+b.d
  p := a.cleared (a.d+b.d) + b.cleared (a.d+b.d)
  eval := fun _ _ hs => by
    rw [map_add,a.cleared_eval (by omega) _ hs,b.cleared_eval (by omega) _ hs,mul_add]
  cap := fun e => a.cap e + b.cap e
  prim := Primrec.nat_add.comp a.prim b.prim
  bound := fun e s hs hs' => by
    rw [map_add,a.cleared_eval (by omega) _ hs,b.cleared_eval (by omega) _ hs,Nat.cast_add]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_mul,abs_of_pos (pow_pos hs _)]
    exact add_le_add (a.scaled_bound (by omega) _ hs hs') (b.scaled_bound (by omega) _ hs hs')

def times (a b : Entry) : Entry where
  f := fun e s => a.f e s * b.f e s
  d := a.d+b.d
  p := a.p*b.p
  eval := fun _ _ hs => by
    rw [map_mul,a.eval _ _ hs,b.eval _ _ hs,pow_add]
    ring
  cap := fun e => a.cap e * b.cap e
  prim := Primrec.nat_mul.comp a.prim b.prim
  bound := fun e s hs hs' => by
    rw [map_mul,abs_mul,Nat.cast_mul]
    exact mul_le_mul (a.bound _ _ hs hs') (b.bound _ _ hs hs') (abs_nonneg _) (by positivity)

instance : Add Entry := ⟨plus⟩
instance : Mul Entry := ⟨times⟩
instance : Neg Entry := ⟨fun a => constant (-1)*a⟩
instance : Sub Entry := ⟨fun a b => a + -b⟩
instance : Pow Entry ℕ := ⟨fun a n => Nat.rec (constant 1) (fun _ x => x*a) n⟩

@[simp] theorem const_f (q : ℚ) (e : ℕ) (s : ℝ) : (constant q).f e s = q := rfl
@[simp] theorem input_f (e : ℕ) (s : ℝ) : input.f e s = e := rfl
@[simp] theorem param_f (e : ℕ) (s : ℝ) : param.f e s = s := rfl
@[simp] theorem reciprocal_f (e : ℕ) (s : ℝ) : reciprocal.f e s = s⁻¹ := rfl
@[simp] theorem add_f (a b : Entry) (e : ℕ) (s : ℝ) : (a+b).f e s = a.f e s + b.f e s := rfl
@[simp] theorem mul_f (a b : Entry) (e : ℕ) (s : ℝ) : (a*b).f e s = a.f e s * b.f e s := rfl
@[simp] theorem neg_f (a : Entry) (e : ℕ) (s : ℝ) : (-a).f e s = -a.f e s := by
  change (constant (-1)*a).f e s = _
  simp
@[simp] theorem sub_f (a b : Entry) (e : ℕ) (s : ℝ) : (a-b).f e s = a.f e s - b.f e s := by
  change (a + -b).f e s = _
  simp [sub_eq_add_neg]
@[simp] theorem pow_f (a : Entry) (n e : ℕ) (s : ℝ) : (a^n).f e s = a.f e s ^ n := by
  induction n with
  | zero => change ((1:ℚ):ℝ) = _; simp
  | succ n ih => change (a^n*a).f e s = _; rw [mul_f,ih,pow_succ]

end Entry
end Stability.Isolation.Offsets
