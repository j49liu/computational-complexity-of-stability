import Stability.AppendixC.SlitVariables

/-! # Multiplication of a named family by the first-coordinate exponential

Group the product series by its resulting multi-index. Each coefficient
is a finite sum along the first coordinate. The same regrouping of the
absolute majorant multiplies the uniform mass bound by at most `3^R`. -/

noncomputable section
namespace Stability.Slit
open Plane Pad Power Scalar Numeric Finset

namespace Exp
variable {n : ℕ}

/-- Subtract a contribution to the exponent of the first coordinate. -/
def lower (k : Multi n) (j : ℕ) : Multi n := ((k.1.1-j,k.1.2),k.2)

theorem lower_pr (n : ℕ) : Primrec₂ (lower (n := n)) :=
  (((Primrec.nat_sub.comp (Primrec.fst.comp (Primrec.fst.comp .fst)) .snd).pair
    (Primrec.snd.comp (Primrec.fst.comp .fst))).pair (Primrec.snd.comp .fst)).to₂

theorem lower_shift (k : Multi n) (j : ℕ) : lower (ExpList.shift k j) j = k := by
  simp [lower,ExpList.shift]

theorem shift_lower {k : Multi n} {j : ℕ} (hj : j ≤ k.1.1) :
    ExpList.shift (lower k j) j = k := by
  simp [lower,ExpList.shift,Nat.sub_add_cancel hj]

theorem lower_degree {k : Multi n} {j : ℕ} (hj : j ≤ k.1.1) :
    degree k = j + degree (lower k j) := by
  simp only [degree,lower]
  omega

theorem lower_monomial (x : Space n) {k : Multi n} {j : ℕ} (hj : j ≤ k.1.1) :
    monomial x k = x.1 0 ^ j * monomial x (lower k j) := by
  change x.1 0 ^ k.1.1 * x.1 1 ^ k.1.2 * _ = _
  rw [show x.1 0 ^ k.1.1 = x.1 0 ^ j * x.1 0 ^ (k.1.1-j) by
    rw [← pow_add, Nat.add_sub_of_le hj]]
  simp only [monomial,lower,mul_assoc]

/-- Inject the double series into the product of a multi-index and a
natural number. The nonzero entries of every fiber lie in a finite range. -/
theorem regroup {u : ℕ × Multi n → ℝ} {s : ℝ} (h : HasSum u s) :
    HasSum (fun k : Multi n => ∑ j ∈ range (k.1.1+1), u (j,lower k j)) s := by
  let place (z : ℕ × Multi n) := (ExpList.shift z.2 z.1,z.1)
  let v (z : Multi n × ℕ) := if z.2 ≤ z.1.1.1 then u (z.2,lower z.1 z.2) else 0
  have hi : Function.Injective place := by
    have hl : Function.LeftInverse (fun z => (z.2,lower z.1 z.2)) place := by
      rintro ⟨j,k⟩
      exact Prod.ext rfl (lower_shift k j)
    exact hl.injective
  have hv : HasSum v s := by
    apply (hi.hasSum_iff _).mp
    · apply h.congr_fun
      rintro ⟨j,k⟩
      simp only [Function.comp_apply,v,place,lower_shift]
      rw [ite_eq_left (show j ≤ (ExpList.shift k j).1.1 from Nat.le_add_left ..)]
    rintro ⟨k,j⟩ hx
    have hn : ¬ j ≤ k.1.1 := fun hj => hx ⟨(j,lower k j),Prod.ext (shift_lower hj) rfl⟩
    simp [v,hn]
  apply hv.prod_fiberwise
  intro k
  have he : (∑ j ∈ range (k.1.1+1), u (j,lower k j)) =
      ∑ j ∈ range (k.1.1+1), v (k,j) := by
    apply sum_congr rfl
    exact fun j hj => (ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hj))).symm
  rw [he]
  refine hasSum_sum_of_ne_finset_zero ?_
  intro j hj
  have hn : ¬ j ≤ k.1.1 := fun h' => hj (mem_range.mpr (Nat.lt_succ_of_le h'))
  simp [v,hn]

variable (a : ℕ → Multi n → QCode)

def accumulate (e : ℕ) (k : Multi n) (m : ℕ) : QCode :=
  Nat.rec (motive := fun _ => QCode) (natQ 0) (fun j q =>
    addQ q (mulQ (invQ (natQ j.factorial)) (a e (lower k j)))) m

def coeff (e : ℕ) (k : Multi n) : QCode := accumulate a e k (k.1.1+1)

theorem coeff_val (e : ℕ) (k : Multi n) :
    val (coeff a e k) = ∑ j ∈ range (k.1.1+1), (j.factorial:ℝ)⁻¹ * val (a e (lower k j)) := by
  unfold coeff
  generalize k.1.1 + 1 = m
  induction m with
  | zero => simp [accumulate]
  | succ m ih =>
    change val (addQ (accumulate a e k m) _) = _
    rw [add_val,ih,sum_range_succ,mul_val,inv_val]
    simp

theorem coeff_comp (ha : Computable₂ a) : Computable₂ (coeff a) := by
  let term (z : ℕ × Multi n) (p : ℕ × QCode) :=
    addQ p.2 (mulQ (invQ (natQ p.1.factorial)) (a z.1 (lower z.2 p.1)))
  have ht : Computable₂ term := by
    have hj : Primrec (fun z : (ℕ × Multi n) × ℕ × QCode => z.2.1) := Primrec.fst.comp .snd
    exact (addQ_pr.to_comp.comp (Computable.snd.comp .snd)
      (mulQ_pr.to_comp.comp (invQ_pr.comp (natQ_pr.comp
        (Plane.Taylor.factorial_pr.comp hj))).to_comp (ha.comp (Computable.fst.comp .fst)
          ((lower_pr n).comp (Primrec.snd.comp .fst) hj).to_comp))).to₂
  exact (Computable.nat_rec (h := term)
    (Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp .snd))).to_comp (.const (natQ 0)) ht).to₂

theorem represents (e : ℕ) (x : Space n) {s : ℝ}
    (h : HasSum (fun r => monomial x r * val (a e r)) s) :
    HasSum (fun r => monomial x r * val (coeff a e r)) (Real.exp (x.1 0) * s) := by
  apply (regroup (Five.Program.mul_sums (ExpList.series (x.1 0)) h)).congr_fun
  intro k
  rw [coeff_val,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [lower_monomial x (Nat.le_of_lt_succ (mem_range.mp hj))]
  ring

theorem mass (e R : ℕ) {M : ℕ}
    (h : ∀ s : Finset (Multi n), ∑ k ∈ s, (R:ℝ)^degree k * |val (a e k)| ≤ M)
    (s : Finset (Multi n)) :
    ∑ k ∈ s, (R:ℝ)^degree k * |val (coeff a e k)| ≤ ((3^R * M:ℕ):ℝ) := by
  let b (k : Multi n) := (R:ℝ)^degree k * |val (a e k)|
  have hn : 0 ≤ b := fun k => by unfold b; positivity
  have hb : Summable b := summable_of_sum_le hn h
  have hm : (∑' k, b k) ≤ M := Real.tsum_le_of_sum_le hn h
  have ht := regroup (Five.Program.mul_sums (ExpList.series (R:ℝ)) hb.hasSum)
  have he : Real.exp (R:ℝ) ≤ (3:ℝ)^R := by
    rw [show (R:ℝ) = (R:ℝ)*1 by ring,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  refine le_trans ?_ (mul_le_mul he hm (tsum_nonneg hn) (by positivity))
  refine le_trans ?_ ((ht.summable.sum_le_tsum s ?_).trans_eq ht.tsum_eq)
  · apply sum_le_sum
    intro k _
    rw [coeff_val]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by positivity)).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    simp only [b,lower_degree hj',pow_add,abs_mul,abs_inv,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j.factorial)]
    apply le_of_eq
    ring
  · exact fun k _ => sum_nonneg fun j _ => mul_nonneg (by positivity) (hn _)

end Exp

theorem Named.exp_first {n : ℕ} {f : ℕ → Space n → ℝ} (h : Named f) :
    Named (fun e x => Real.exp (x.1 0) * f e x) := by
  obtain ⟨a,M,ha,hM,hs,hb⟩ := h
  refine ⟨Exp.coeff a,fun R => 3^R * M R,Exp.coeff_comp a ha,?_,
    fun e x => Exp.represents a e x (hs e x),fun e R => Exp.mass a e R (hb e R)⟩
  exact Primrec.nat_mul.to_comp.comp (Five.Program.power_pr.comp (.const 3) .id).to_comp hM

end Stability.Slit

