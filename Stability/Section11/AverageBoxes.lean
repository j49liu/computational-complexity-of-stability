import Stability.Section11.AverageSlopeCode

/-! The max norm in the Lean decoder is an attained coordinate norm.
Thus an even power lower bound is a finite conjunction of sign tests. -/
noncomputable section
namespace Stability.Average.Words
open Plane Pad Power
variable {n : ℕ}

open QE (Row DNF Env mul atom ind neg holds opposite meet)

def radius (n : ℕ) := ind (n+3)
def margin (n : ℕ) := ind (n+2)
def power (p : Row) (k : ℕ) := (mul p)^[k] QE.one

def inside (n : ℕ) : DNF :=
  QE.allOf ((Finset.univ : Finset (Letter n)).toList.map fun i =>
    meet (atom (radius n ++ ind i.val) 1) (atom (radius n ++ neg (ind i.val)) 1))

def lower (n : ℕ) (w : Prefix) (p : Row) : DNF :=
  QE.allOf ((Finset.univ : Finset (Letter n)).toList.map fun i =>
    opposite (atom (mul (margin n) (power (ind i.val) (order w)) ++ neg p) 1))

theorem power_spec (ρ : Env) (p : Row) (k : ℕ) :
    QE.read ρ (power p k) = (QE.read ρ p) ^ k := by
  induction k with
  | zero => exact (QE.read_one ρ).trans (pow_zero _).symm
  | succ k ih =>
    have he : power p (k+1) = QE.mul p (power p k) := Function.iterate_succ_apply' _ _ _
    rw [he,QE.read_mul,ih,pow_succ']

theorem coord_le (x : Space n) (i : Letter n) : |coord i x| ≤ ‖x‖ := by
  rw [coord_apply,← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ _).trans_eq ((sep n).symm.norm_map _)

theorem coord_max (x : Space n) : ∃ i : Letter n, |coord i x| = ‖x‖ := by
  obtain ⟨i,hi⟩ := Finite.exists_max (fun j => |coord j x|)
  refine ⟨i,le_antisymm (coord_le x i) ?_⟩
  rw [← (sep n).symm.norm_map x,pi_norm_le_iff_of_nonneg (abs_nonneg _)]
  intro j
  rw [Real.norm_eq_abs]
  exact hi j

theorem inside_spec (n : ℕ) (ρ : Env) : holds ρ (inside n) ↔ ‖state n ρ‖ < ρ (n+3) := by
  have h (i : Letter n) :
      0 < ρ (n+3) + ρ i.val ∧ 0 < ρ (n+3) + -ρ i.val ↔
      |coord i (state n ρ)| < ρ (n+3) := by
    rw [coord_state,abs_lt]
    constructor <;> intro ha <;> constructor <;> linarith
  simp only [inside,QE.holds_allOf,List.forall_mem_map,Finset.mem_toList,Finset.mem_univ,
    forall_const,QE.holds_meet,QE.holds_atom,QE.read_add,radius,QE.read_ind,QE.read_neg,
    QE.sign_pos,h]
  constructor
  · intro ha
    obtain ⟨i,hi⟩ := coord_max (state n ρ)
    exact hi ▸ ha i
  exact fun ha i => (coord_le _ i).trans_lt ha

theorem lower_spec (n : ℕ) (ρ : Env) (w : Prefix) (p : Row) (ha : 0 < ρ (n+2)) :
    holds ρ (lower n w p) ↔ ρ (n+2) * ‖state n ρ‖ ^ order w ≤ QE.read ρ p := by
  have h (i : Letter n) :
      ρ i.val ^ order w = |coord i (state n ρ)| ^ order w := by
    rw [coord_state,order,pow_mul,pow_mul,sq_abs]
  simp only [lower,QE.holds_allOf,List.forall_mem_map,Finset.mem_toList,Finset.mem_univ,
    forall_const,QE.holds_opposite,QE.holds_atom,QE.read_add,QE.read_mul,QE.read_neg,
    power_spec,margin,QE.read_ind,QE.sign_pos,← sub_eq_add_neg,sub_pos,not_lt]
  constructor
  · intro hb
    obtain ⟨i,hi⟩ := coord_max (state n ρ)
    rw [← hi,← h i]
    exact hb i
  intro hb i
  rw [h i]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (coord_le _ i) _) ha.le).trans hb

end Stability.Average.Words
