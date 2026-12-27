import Stability.AppendixB.FiveProgramAtoms
import Stability.Section01.Padding

/-! # The two rotators and their scalar output in real coordinates -/
noncomputable section
namespace Stability.Five.Program
open Plane Pad Power Complex Finset
open Plane.Escape (coords)
open scoped ComplexConjugate

def output (k e : ℕ) (z w : ℂ) (y : ℝ) :=
  ∑' n, amplitude k e n * (z^n * (conj w)^2).re * Real.cos ((row n:ℝ)*y)

def field (k e : ℕ) (p : (ℂ × ℂ) × ℝ) : (ℂ × ℂ) × ℝ :=
  ((I * ↑(‖p.1.1‖^2) * p.1.1,(I - ↑(‖p.1.2‖^2)) * p.1.2),
    output k e p.1.1 p.1.2 p.2)

def line : ℝ ≃L[ℝ] Extra 1 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y _ => y
      invFun := fun x => x 0
      left_inv := fun _ => rfl
      right_inv := by intro y; funext i; fin_cases i; rfl
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

def chart : ((ℂ × ℂ) × ℝ) ≃L[ℝ] Space 3 :=
  (Resonance.Compiler.chart.prodCongr line).trans (Padding.split 2).symm

def oscillator (k e : ℕ) (p : Space 3) := chart (field k e (chart.symm p))

theorem conjugate (k e : ℕ) (p : (ℂ × ℂ) × ℝ) :
    chart (field k e p) = oscillator k e (chart p) := by
  rw [oscillator,chart.symm_apply_apply]


theorem cos_sum (j : ℕ) (y : ℝ) :
    HasSum (fun l : ℕ => (I^l).re * ((j:ℝ)*y)^l / l.factorial)
      (Real.cos ((j:ℝ)*y)) := by
  have ht : ∀ x : ℝ, HasSum (fun l : ℕ => (I^l).re * x^l / l.factorial)
      (Real.cos x) := by
    intro x
    have hs := (NormedSpace.expSeries_div_hasSum_exp ((x:ℂ)*I)).mapL Complex.reCLM
    rw [← Complex.exp_eq_exp_ℂ] at hs
    simp only [Complex.reCLM_apply,Complex.exp_re,Complex.re_ofReal_mul,Complex.im_ofReal_mul,
      I_re,I_im,mul_zero,mul_one,Real.exp_zero,one_mul] at hs
    apply hs.congr_fun
    intro l
    rw [mul_pow,← ofReal_pow,← ofReal_natCast,Complex.div_ofReal_re,Complex.re_ofReal_mul,mul_comm]
  exact ht _

def bin (a b : ℝ) (v : ℂ) (n i : ℕ) : ℂ :=
  ((n.choose i:ℝ) * a^i * b^(n-i) : ℝ) * v^(n-i)

theorem bin_sum (a b : ℝ) (v : ℂ) (n : ℕ) :
    ∑ i : Fin (n+1), bin a b v n i = ((a:ℂ)+b*v)^n := by
  rw [Fin.sum_univ_eq_sum_range,add_pow]
  apply sum_congr rfl
  intro i _
  simp only [bin,ofReal_mul,ofReal_pow,ofReal_natCast,mul_pow]
  ring

def realPair (k e n : ℕ) (z w : ℂ) (p : Pair n) :=
  amplitude k e n *
    (bin z.re z.im I n p.1 * bin w.re w.im (-I) 2 p.2).re

theorem pair_sum (k e n : ℕ) (z w : ℂ) :
    HasSum (realPair k e n z w) (amplitude k e n * (z^n*(conj w)^2).re) := by
  have hz := bin_sum z.re z.im I n
  have hw := bin_sum w.re w.im (-I) 2
  rw [re_add_im] at hz
  rw [show (w.re:ℂ)+w.im*(-I) = conj w by apply Complex.ext <;> simp] at hw
  convert hasSum_fintype (realPair k e n z w) using 1
  rw [← hz,← hw,sum_mul_sum,Complex.re_sum,Fintype.sum_prod_type]
  simp only [Complex.re_sum,mul_sum,realPair]

def scalar (k e : ℕ) (x : Space 3) (r : Multi 3) := monomial x r * factor k e r

theorem scalars (k e : ℕ) (x : Space 3) : Summable (scalar k e x) := by
  obtain ⟨R,hR⟩ := exists_nat_gt ‖x‖
  apply Summable.of_norm_bounded (weighted k e R).1
  intro r
  rw [scalar,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_mono r hR.le) (abs_nonneg _)

theorem mono_place (z w : ℂ) (y : ℝ) (n : ℕ) (i : Fin (n+1)) (j : Fin 3) (l : ℕ) :
    monomial (chart ((z,w),y)) (place ⟨n,(i,j),l⟩) =
      z.re^i.val * z.im^(n-i.val) * (y^l * w.re^j.val * w.im^(2-j.val)) := by
  change monomial (coords z,Fin.cases y (coords w)) _ = _
  simp [monomial,place,Fin.prod_univ_succ,mul_assoc]

theorem scalar_place (k e : ℕ) (z w : ℂ) (y : ℝ) (n : ℕ)
    (i : Fin (n+1)) (j : Fin 3) (l : ℕ) :
    scalar k e (chart ((z,w),y)) (place ⟨n,(i,j),l⟩) =
      realPair k e n z w (i,j) * ((I^l).re * ((row n:ℝ)*y)^l / l.factorial) := by
  rw [scalar,mono_place,value,pow_add,pow_mul,show I^3 = -I by rw [pow_succ,I_sq,neg_one_mul]]
  simp only [realPair,bin,mul_pow]
  rw [show ∀ a b : ℝ, ∀ u v : ℂ, (a*u*(b*v)).re = a*b*(u*v).re from
    fun a b u v => by rw [show (a:ℂ)*u*(b*v) = (↑(a*b):ℂ)*(u*v) by push_cast; ring,Complex.re_ofReal_mul]]
  ring


theorem scalar_sum (k e : ℕ) (z w : ℂ) (y : ℝ) :
    HasSum (scalar k e (chart ((z,w),y))) (output k e z w y) := by
  let f := scalar k e (chart ((z,w),y))
  have h := (scalars k e (chart ((z,w),y))).comp_injective place_inj
  have ht (n : ℕ) : HasSum (fun s : Pair n × ℕ => f (place ⟨n,s⟩))
      (amplitude k e n * (z^n*(conj w)^2).re * Real.cos ((row n:ℝ)*y)) := by
    apply (mul_sums (pair_sum k e n z w) (cos_sum (row n) y)).congr_fun
    rintro ⟨⟨i,j⟩,l⟩
    exact scalar_place k e z w y n i j l
  apply (place_inj.hasSum_iff ?_).mp
  · have hs := h.hasSum.sigma ht
    exact hs.summable.hasSum.sigma_of_hasSum ht h
  · intro r hr
    simp [scalar,other k e hr]

end Stability.Five.Program
