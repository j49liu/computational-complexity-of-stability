import Stability.Section11.GaussianSeries
import Stability.Section11.WeightBound

/-! # Uniform Taylor compiler for Gaussian damping

At radius R the absolute sum of the Gaussian alone is exp((n+2)R²).
We reuse the integer bound for a single exponential at a radius large
enough to dominate both R and (n+2)R². -/
noncomputable section
namespace Stability.Gaussian
open Plane Pad Power Scalar Numeric Finset
variable {n : ℕ}

def large (n R : ℕ) := R+(n+2)*(R*R)

theorem large_pr (n : ℕ) : Primrec (large n) :=
  Primrec.nat_add.comp .id (Primrec.nat_mul.comp (.const (n+2)) (Primrec.nat_mul.comp .id .id))

def bound (l : Poly.Table n) (R : ℕ) := ExpList.mass l (large n R)

theorem bound_pr (n : ℕ) : Primrec₂ (bound (n := n)) :=
  (ExpList.mass_pr n).comp .fst ((large_pr n).comp .snd)

theorem majorize (p : Multi n × VectorCode n) (l : Poly.Table n) (R : ℕ) :
    (R:ℝ)^degree p.1 * ‖Power.read p.2‖ * Real.exp (↑(n+2) * (R:ℝ)^2) +
      ↑(bound l R) ≤ ↑(bound (p::l) R) := by
  have hR : (R:ℝ) ≤ large n R := by exact_mod_cast Nat.le_add_right R ((n+2)*(R*R))
  have he : ↑(n+2) * (R:ℝ)^2 ≤ large n R := by
    rw [sq]
    exact_mod_cast Nat.le_add_left ((n+2)*(R*R)) R
  refine le_trans ?_ (ExpList.mass_cons p l (large n R))
  apply add_le_add_left
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hR _) (norm_nonneg _))
    (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by positivity)

theorem absolute (l : Poly.Table n) (s : Finset (Multi n)) (R : ℕ) :
    ∑ k ∈ s, (R:ℝ)^degree k * ‖Power.read (coeff l k)‖ ≤ bound l R := by
  induction l with
  | nil => simp [coeff,bound,ExpList.mass_nil]
  | cons p l ih =>
    have h := term_norm p R
    refine le_trans ?_ (majorize p l R)
    refine le_trans ?_ (add_le_add ((h.summable.sum_le_tsum s
      (fun _ _ => by positivity)).trans_eq h.tsum_eq) ih)
    rw [← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    change _ * ‖Power.read (Poly.plus (term p k) (coeff l k))‖ ≤ _
    rw [Poly.read_plus,← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le ..) (by positivity)

theorem tail (l : Poly.Table n) (R d : ℕ) :
    AbsoluteTail (fun k => Power.read (coeff l k)) R d (bound l (2*R)+d) := by
  intro s hs
  let M := bound l (2*R)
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
  cutoff e R d N := bound (Poly.decode n e) (2*R)+d = N
  coeff_re := (Primrec.eq.comp ((coeff_pr n).comp ((Poly.decode_pr n).comp .fst)
    (Primrec.fst.comp .snd)) (Primrec.snd.comp .snd)).computablePred.to_re
  cutoff_re := (Primrec.eq.comp (Primrec.nat_add.comp
    ((bound_pr n).comp ((Poly.decode_pr n).comp .fst)
      (Primrec.nat_mul.comp (.const 2) (Primrec.fst.comp .snd)))
    (Primrec.fst.comp (Primrec.snd.comp .snd)))
    (Primrec.snd.comp (Primrec.snd.comp .snd))).computablePred.to_re

theorem name (n e : ℕ) : ExactName (program n) e
    (fun k => Power.read (coeff (Poly.decode n e) k)) (Damping.damp (Poly.field n e)) := by
  refine ⟨represents _,fun _ => ⟨_,rfl⟩,fun _ _ h => congrArg Power.read (Eq.symm h),
    fun _ _ _ => ⟨_,rfl⟩,?_⟩
  intro R d _ N h
  exact h ▸ tail (Poly.decode n e) R d

theorem compile (n : ℕ) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ e, Poly.field n e 0 = 0 →
      Accepts (f e) (Damping.damp (Poly.field n e)) := by
  obtain ⟨f,hf,h⟩ := Power.index (program n)
  exact ⟨f,hf,fun e hz => ⟨by simp [Damping.damp,hz],_,h _ _ _ (name n e)⟩⟩

end Stability.Gaussian
