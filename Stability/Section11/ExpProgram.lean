import Stability.Section11.ExpList
import Stability.Section11.WeightBound

/-! ## A uniform tail algorithm for the one-coordinate speed change

The mass bound at twice the requested radius controls every finite
partial sum. It absorbs the lack of any bound on input coefficients. -/
noncomputable section
namespace Stability.ExpList
open Plane Pad Power Euler Scalar Numeric Rates Finset
variable {n : ℕ}

theorem absolute (l : Poly.Table n) (s : Finset (Multi n)) (R : ℕ) :
    ∑ k ∈ s, (R:ℝ)^degree k * ‖Power.read (coeff l k)‖ ≤ mass l R := by
  induction l with
  | nil => simp [coeff,mass_nil]
  | cons p l ih =>
    have h := term_norm p R
    refine le_trans ?_ (mass_cons p l R)
    refine le_trans ?_ (add_le_add ((h.summable.sum_le_tsum s
      (fun _ _ => by positivity)).trans_eq h.tsum_eq) ih)
    rw [← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    change _ * ‖Power.read (Poly.plus (term p k) (coeff l k))‖ ≤ _
    rw [Poly.read_plus,← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le ..) (by positivity)

theorem tail (l : Poly.Table n) (R d : ℕ) :
    AbsoluteTail (fun k => Power.read (coeff l k)) R d (mass l (2*R)+d) := by
  intro s hs
  let M := mass l (2*R)
  have hM : (M:ℝ) ≤ (2:ℝ)^M := by exact_mod_cast (Nat.lt_two_pow_self (n := M)).le
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^M)
  rw [mul_one]
  refine le_trans ?_ ((absolute l s (2*R)).trans hM)
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun k hk => ?_
  calc
    _ = (2:ℝ)^(M+d) * ((R:ℝ)^degree k * ‖Power.read (coeff l k)‖) := by rw [pow_add]; ring
    _ ≤ (2:ℝ)^degree k * ((R:ℝ)^degree k * ‖Power.read (coeff l k)‖) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hs k hk)) (by positivity)
    _ = _ := by push_cast; rw [mul_pow,mul_assoc]

def program (n : ℕ) : Program n where
  coeff e k v := coeff (Poly.decode n e) k = v
  cutoff e R d N := mass (Poly.decode n e) (2*R)+d = N
  coeff_re := (Primrec.eq.comp ((coeff_pr n).comp ((Poly.decode_pr n).comp .fst)
    (Primrec.fst.comp .snd)) (Primrec.snd.comp .snd)).computablePred.to_re
  cutoff_re := (Primrec.eq.comp (Primrec.nat_add.comp
    ((mass_pr n).comp ((Poly.decode_pr n).comp .fst)
      (Primrec.nat_mul.comp (.const 2) (Primrec.fst.comp .snd)))
    (Primrec.fst.comp (Primrec.snd.comp .snd)))
    (Primrec.snd.comp (Primrec.snd.comp .snd))).computablePred.to_re

theorem name (n e : ℕ) : ExactName (program n) e
    (fun k => Power.read (coeff (Poly.decode n e) k)) (transform (Poly.field n e)) := by
  refine ⟨represents _,fun _ => ⟨_,rfl⟩,fun _ _ h => congrArg Power.read (Eq.symm h),
    fun _ _ _ => ⟨_,rfl⟩,?_⟩
  intro R d _ N h
  exact h ▸ tail (Poly.decode n e) R d

theorem compile (n : ℕ) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ e, Poly.field n e 0 = 0 →
      Accepts (f e) (transform (Poly.field n e)) := by
  obtain ⟨f,hf,h⟩ := Power.index (program n)
  exact ⟨f,hf,fun e hz => ⟨by simp [transform,hz],_,h _ _ _ (name n e)⟩⟩

end Stability.ExpList
