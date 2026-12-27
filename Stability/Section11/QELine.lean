import Stability.Section11.QEBranch

/-! Univariate polynomials with polynomial parameters. The exponent
bound used to bound all loops is computed before specialization. -/
noncomputable section
namespace Stability.QE
open Scalar.Numeric PlanarHgas.Sturm

open Polynomial
abbrev Part := ℕ × Row
abbrev Line := List Part

namespace Line

def part (ρ : Env) (a : Part) : ℝ[X] := C (read ρ a.2) * X ^ a.1
def poly (ρ : Env) (p : Line) : ℝ[X] := (p.map (part ρ)).sum
def product (a b : Part) : Part := (a.1 + b.1, mul a.2 b.2)
def times (p q : Line) : Line := p.flatMap fun a => q.map (product a)
def single (d : ℕ) (p : Row) : Line := [(d,p)]
def one : Line := single 0 QE.one
def diffTerm (a : Part) : Part := (a.1 - 1,mul a.2 (unit (natQ a.1)))
def diff (p : Line) : Line := p.map diffTerm
def height (p : Line) := p.foldr (fun a k => max a.1 k) 0
def row (p : Line) (k : ℕ) : Row :=
  p.flatMap fun a => if k = a.1 then a.2 else []

variable (ρ : Env)

@[simp] theorem poly_nil : poly ρ [] = 0 := by simp [poly]
@[simp] theorem poly_cons (a : Part) (p : Line) :
    poly ρ (a::p) = part ρ a + poly ρ p := by simp [poly]
@[simp] theorem poly_add (p q : Line) :
    poly ρ (p ++ q) = poly ρ p + poly ρ q := by simp [poly]

theorem part_mul (a b : Part) :
    part ρ (product a b) = part ρ a * part ρ b := by
  simp [part,product,pow_add]
  ring

@[simp] theorem poly_times (p q : Line) : poly ρ (times p q) = poly ρ p * poly ρ q := by
  have he (a : Part) : poly ρ (q.map (product a)) = part ρ a * poly ρ q := by
    simp only [poly,List.map_map,Function.comp_def,part_mul,List.sum_map_mul_left]
  induction p with
  | nil => simp [times]
  | cons a l ih =>
    change poly ρ (q.map _ ++ times l q) = _
    rw [poly_add,he,ih,poly_cons,add_mul]

@[simp] theorem poly_single (d : ℕ) (p : Row) :
    poly ρ (single d p) = C (read ρ p) * X ^ d := by simp [single,part]
@[simp] theorem poly_one : poly ρ one = 1 := by simp [one]

@[simp] theorem poly_diff (p : Line) : poly ρ (diff p) = derivative (poly ρ p) := by
  induction p with
  | nil => simp [diff]
  | cons a l ih =>
    change poly ρ (diffTerm a :: diff l) = _
    rw [poly_cons,ih,poly_cons,map_add]
    rw [part,part,derivative_C_mul_X_pow]
    simp [diffTerm]

theorem height_bound (p : Line) : (poly ρ p).natDegree ≤ height p := by
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [poly_cons]
    exact natDegree_add_le _ _ |>.trans (max_le_max (natDegree_C_mul_X_pow_le ..) ih)

@[simp] theorem row_spec (p : Line) (k : ℕ) :
    read ρ (row p k) = (poly ρ p).coeff k := by
  induction p with
  | nil => simp [row,read_nil]
  | cons a p ih =>
    change read ρ ((if k = a.1 then a.2 else []) ++ row p k) = _
    rw [read_add,ih,poly_cons,coeff_add,part,coeff_C_mul_X_pow]
    split <;> simp [read_nil]

theorem product_pr : Primrec₂ product :=
  ((Primrec.nat_add.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd)).pair
    (mul_pr.comp (Primrec.snd.comp .fst) (Primrec.snd.comp .snd))).to₂

theorem times_pr : Primrec₂ times :=
  Primrec.list_flatMap (g := fun z : Line × Line => fun a => z.2.map (product a)) .fst
    (Primrec.list_map (g := fun z => product z.2) (Primrec.snd.comp .fst)
      (product_pr.comp (Primrec.snd.comp .fst) .snd).to₂).to₂

theorem single_pr : Primrec₂ single := (Primrec.list_cons.comp .id (.const [])).to₂

theorem diffTerm_pr : Primrec diffTerm :=
  (Primrec.nat_sub.comp .fst (.const 1)).pair
    (mul_pr.comp .snd (unit_pr.comp (natQ_pr.comp .fst)))

theorem diff_pr : Primrec diff :=
  Primrec.list_map (g := fun _ => diffTerm) .id (diffTerm_pr.comp .snd).to₂

theorem height_pr : Primrec height :=
  Primrec.list_foldr (h := fun (_ : Line) (z : Part × ℕ) => max z.1.1 z.2)
    .id (.const 0) (Primrec.nat_max.comp (Primrec.fst.comp (Primrec.fst.comp .snd))
      (Primrec.snd.comp .snd)).to₂

theorem row_pr : Primrec₂ row :=
  Primrec.list_flatMap (g := fun z : Line × ℕ => fun a : Part =>
    if z.2 = a.1 then a.2 else []) .fst
      (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp .fst) (Primrec.fst.comp .snd))
        (Primrec.snd.comp .snd) (.const [])).to₂

end Line

end Stability.QE
