import Stability.Section07.AngleMarks
import Stability.Section02.Polynomial

/-! A primitive recursive rational choice for the varying inspection
parameter. If X = (3+2√2)^j, then X+1/X is an integer. Its reciprocal
approximates 1/X with relative error at most 1/X². -/
noncomputable section
namespace Stability.Radial.Parameter
open Scalar Numeric Real

def base := 3+2*sqrt 2
def advance (p : ℕ × ℕ) := (3*p.1+4*p.2,2*p.1+3*p.2)
def pair (j : ℕ) := advance^[j] (1,0)

theorem pair_pr : Primrec pair := by
  have h : Primrec advance :=
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 3) .fst)
      (Primrec.nat_mul.comp (.const 4) .snd)).pair
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) .fst)
      (Primrec.nat_mul.comp (.const 3) .snd))
  exact Primrec.nat_iterate (h := fun _ : ℕ => advance) .id (.const (1,0))
    (h.comp .snd).to₂

theorem base_pos : 0 < base := by unfold base; positivity

theorem base_inv : base⁻¹ = 3 - 2*sqrt 2 := by
  have h := base_pos
  rw [inv_eq_of_mul_eq_one_right]
  unfold base
  nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem pair_eq (j : ℕ) :
    base^j = ((pair j).1:ℝ)+(pair j).2*sqrt 2 ∧
    (base^j)⁻¹ = ((pair j).1:ℝ)-(pair j).2*sqrt 2 := by
  induction j with
  | zero => simp [pair]
  | succ j ih =>
    have he : pair (j+1) = advance (pair j) := Function.iterate_succ_apply' _ _ _
    rw [he,pow_succ,mul_inv,ih.2,base_inv,ih.1]
    unfold advance base
    push_cast
    constructor <;> nlinarith [congrArg (fun z : ℝ => (pair j).2 * z)
      (sq_sqrt (show (0:ℝ) ≤ 2 by norm_num))]

theorem trace (j : ℕ) : (2:ℝ)*(pair j).1 = base^j + (base^j)⁻¹ := by
  linarith [(pair_eq j).1,(pair_eq j).2]

def code (m e : ℕ) : QCode := (1,0,2*(pair (m*(e+1))).1-1)

theorem code_pr (m : ℕ) : Primrec (code m) :=
  (Primrec.const 1).pair ((Primrec.const 0).pair
    (Primrec.nat_sub.comp (Primrec.nat_mul.comp (.const 2)
      (Primrec.fst.comp (pair_pr.comp (Primrec.nat_mul.comp (.const m) Primrec.succ))))
        (.const 1)))

theorem value (m e : ℕ) :
    val (code m e) = 1 / ((base^m)^(e+1)+((base^m)^(e+1))⁻¹) := by
  rw [← pow_mul,← trace]
  have hh : 0 < (2:ℝ)*(pair (m*(e+1))).1 := by
    rw [trace]
    have := base_pos
    positivity
  have hp : 1 ≤ 2*(pair (m*(e+1))).1 := by exact_mod_cast hh
  simp only [code,val,Nat.cast_sub hp,Nat.cast_mul,Nat.cast_zero,Nat.cast_ofNat,
    Nat.cast_one,sub_zero,sub_add_cancel]

theorem relative {m : ℕ} (h : 1000 < base ^ m) (e : ℕ) :
    |val (code m e) / Angle.scale 1 (base ^ m) e - 1| ≤ 1/(base ^ m)^2 := by
  let y := (base^m)^(e+1)
  have he : 0 < base ^ m := by linarith
  have hy : base ^ m ≤ y := le_self_pow₀ (by linarith) (by omega)
  have hp := he.trans_le hy
  rw [value,Angle.scale]
  change |1/(y+y⁻¹)/(1/y)-1| ≤ _
  rw [show 1/(y+y⁻¹)/(1/y)-1 = -(1/(y^2+1)) by field_simp; ring,abs_neg,
    abs_of_pos (by positivity)]
  exact one_div_le_one_div_of_le (by positivity)
    ((pow_le_pow_left₀ he.le hy 2).trans (le_add_of_nonneg_right zero_le_one))

theorem admissible {m : ℕ} (h : 1000 < base ^ m) (e : ℕ) :
    Angle.scale 1 (base ^ m) e ≤ 1.01 * val (code m e) ∧
      val (code m e) ≤ 1.01 * Angle.scale 1 (base ^ m) e := by
  have he : 0 < base ^ m := by linarith
  have hp := Angle.scale_pos zero_lt_one he e
  have hb : 1/(base^m)^2 ≤ 1/1000 := one_div_le_one_div_of_le (by norm_num)
    (by nlinarith)
  obtain ⟨hl,hu⟩ := abs_le.mp ((relative h e).trans hb)
  have hh : 0.999 ≤ val (code m e) / Angle.scale 1 (base ^ m) e := by linarith
  constructor
  · linarith [(le_div_iff₀ hp).mp hh]
  exact (div_le_iff₀ hp).mp (by linarith)

end Stability.Radial.Parameter
