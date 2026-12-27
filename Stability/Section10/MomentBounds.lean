import Stability.Section10.CenteredCoordinates

/-! # Growth of the centered perturbation

For R ≥ 1 a moment of order k contributes at most R^(k-2) times
the size of the errors. The two missing powers come from the vanishing
orders zero and one. The word recursion accounts for all multiplicities. -/
noncomputable section
namespace Stability.Moments
variable {ι : Type} {D : ℕ}

theorem shift_growth (x : ι → ℝ) {R : ℝ} (hr : 1 ≤ R) (hx : ∀ i, |x i| ≤ R)
    (Y : Data ι) (w : List ι) {A : ℝ}
    (hy : ∀ v : List ι, v.length ≤ w.length → |Y v| * R^2 ≤ A*R^v.length) :
    |shift x Y w| * R^2 ≤ 2^w.length * A * R^w.length := by
  induction w generalizing Y A with
  | nil => simpa [shift] using hy [] le_rfl
  | cons i w ih =>
    have h₁ : |shift x (front Y i) w| * R^2 ≤ 2^w.length * (A*R) * R^w.length := by
      apply ih
      intro v hv
      have hh := hy (i::v) (by simpa using hv)
      rw [List.length_cons,pow_succ R v.length] at hh
      rw [front]
      convert hh using 1
      ring
    have h₂ := ih Y (fun v hv => hy v (hv.trans (by simp)))
    rw [shift,List.length_cons]
    refine (mul_le_mul_of_nonneg_right (abs_add_le ..) (sq_nonneg R)).trans ?_
    rw [add_mul,abs_mul,mul_assoc (|x i|)]
    refine (add_le_add h₁ (mul_le_mul (hx i) h₂ (by positivity) (by linarith))).trans_eq ?_
    rw [pow_succ,pow_succ]
    ring

variable [Fintype ι] [DecidableEq ι]

theorem tail_growth (x : ι → ℝ) (E : Higher ι D → ℝ) (w : List ι) (hw : w.length ≤ D) :
    |shift x (words (tailData E)) w| ≤ 2^D * ‖E‖ * (1 + ‖x‖^(D-2)) := by
  let R := max 1 ‖x‖
  have hr : 1 ≤ R := le_max_left _ _
  have hx (i) : |x i| ≤ R := (norm_le_pi_norm x i).trans (le_max_right _ _)
  have he (v : List ι) (_ : v.length ≤ w.length) :
      |words (tailData E) v| * R^2 ≤ ‖E‖ * R^v.length := by
    unfold words tailData
    split_ifs with h
    · exact mul_le_mul (norm_le_pi_norm E _) (pow_le_pow_right₀ hr h.1)
        (sq_nonneg R) (norm_nonneg _)
    simp only [abs_zero,zero_mul]
    have : 0 ≤ R := by linarith
    positivity
  have hb := shift_growth x hr hx _ w he
  have hp : 0 < R := by linarith
  have hm : R^(D-2) ≤ 1 + ‖x‖^(D-2) := by
    unfold R
    rcases le_total 1 ‖x‖ with h|h
    · rw [max_eq_right h]; linarith
    rw [max_eq_left h,one_pow]
    have : 0 ≤ ‖x‖^(D-2) := by positivity
    linarith
  apply le_of_mul_le_mul_right _ (show 0 < R^2 by positivity)
  refine hb.trans ?_
  rw [mul_assoc (2^D * ‖E‖)]
  have h₁ : 2^w.length * ‖E‖ ≤ 2^D * ‖E‖ := by gcongr; norm_num
  refine mul_le_mul h₁ ?_ (by positivity) (by positivity)
  refine (pow_le_pow_right₀ hr (show w.length ≤ D-2+2 by omega)).trans ?_
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right hm (sq_nonneg _)

theorem deviation (p : Space ι D) (m : Coord ι D) :
    |unpack p m - graph D p.1 m| ≤ 2^D * ‖p.2‖ * (1 + ‖p.1‖^(D-2)) := by
  rw [unpack,datum,shift_add,zero_center,monomial,Multiset.prod_map_toList,graph,
    add_sub_cancel_left]
  exact tail_growth _ _ _ (by rw [Multiset.length_toList]; exact m.val.bound)

namespace Polynomial
open MvPolynomial

def mass (f : Poly ι) := ∑ α ∈ f.support, |(f.coeff α : ℝ)|

omit [Fintype ι] [DecidableEq ι] in
theorem mass_nonneg (p : Poly ι) : 0 ≤ mass p :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem perturbation (p : Space ι D) (f : Poly ι) (hf : f.totalDegree ≤ D) :
    |read (unpack p) (linear D f) - read p.1 f| ≤
      mass f * (2^D * ‖p.2‖ * (1 + ‖p.1‖^(D-2))) := by
  rw [← graph_value p.1 hf,linear,map_sum,map_sum,← Finset.sum_sub_distrib,mass,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  apply Finset.sum_le_sum
  intro α _
  rw [map_mul,map_mul,read_variable,read_variable]
  have he (x : State ι D) : read x (C (f.coeff α)) = (f.coeff α : ℝ) := by simp [read]
  rw [he,he,← mul_sub,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold extend
  split_ifs with h₀ hd
  · rw [sub_self,abs_zero]; positivity
  · exact deviation p (coord _ hd h₀)
  rw [sub_self,abs_zero]
  positivity

end Polynomial
end Stability.Moments
