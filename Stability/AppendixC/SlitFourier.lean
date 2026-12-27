import Stability.AppendixC.SlitInteger

/-! # Fourier extraction on the logarithmic cover

The integral of a single mode is computed by an explicit primitive.
An absolutely summable Taylor series on the unit circle can therefore
be integrated term by term. -/
noncomputable section
namespace Stability.Slit
open Real Set Filter Topology MeasureTheory
open Complex (I)

def wave (n : ℕ) (x : ℝ) := Complex.exp (-((n:ℂ)*logPoint 0 x))

theorem norm_wave (n : ℕ) (x : ℝ) : ‖wave n x‖ = 1 := by
  rw [wave,Complex.exp_neg,Complex.exp_nat_mul,norm_inv,norm_pow]
  simp [logPoint,Complex.norm_exp_ofReal_mul_I]

theorem wave_cont (n : ℕ) : Continuous (wave n) := by unfold wave logPoint; fun_prop

theorem integral_mode (m n : ℕ) :
    (∫ x in (0:ℝ)..2*π, wave n x * (Complex.exp (logPoint 0 x))^m) =
      if m = n then (2*(π:ℂ)) else 0 := by
  let a : ℂ := (m:ℂ)-n
  let g := fun x => Complex.exp (a*logPoint 0 x)
  have h : (fun x => wave n x * (Complex.exp (logPoint 0 x))^m) = g := by
    funext x
    rw [wave,← Complex.exp_nat_mul,← Complex.exp_add]
    unfold g a
    congr 1
    ring
  rw [h]
  by_cases hm : m = n
  · simp [hm,g,a,intervalIntegral.integral_const,Complex.real_smul]
  simp only [hm,↓reduceIte]
  have ha : a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hm)
  have hd (x : ℝ) : HasDerivAt (fun u => g u / (a*I)) (g x) x := by
    convert! (((logPoint_deriv 0 x).const_mul a).cexp.div_const (a*I)) using 1
    unfold g
    field_simp
  have hc : Continuous g := by unfold g logPoint; fun_prop
  have he : g (2*π) = 1 := by
    apply Complex.exp_eq_one_iff.mpr
    refine ⟨(m:ℤ)-n,?_⟩
    simp [a,logPoint,mul_assoc]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable _ _),he]
  simp [g,logPoint]

theorem sum_integral {f : ℕ → ℝ → ℂ} {g : ℝ → ℂ} {b : ℕ → ℝ}
    (hc : ∀ n, Continuous (f n)) (hb : Summable b)
    (h : ∀ n x, ‖f n x‖ ≤ b n) (hg : ∀ x, HasSum (fun n => f n x) (g x)) :
    HasSum (fun n => ∫ x in (0:ℝ)..2*π, f n x) (∫ x in (0:ℝ)..2*π, g x) := by
  apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => b n)
    (fun n => (hc n).aestronglyMeasurable)
  · exact fun n => Eventually.of_forall fun t _ => h n t
  · exact Eventually.of_forall fun _ _ => hb
  · exact intervalIntegrable_const
  exact Eventually.of_forall fun t _ => hg t

def Fourier (n : ℕ) (F : ℂ → ℂ) :=
  ∫ x in (0:ℝ)..2*π, wave n x * F (Complex.exp (logPoint 0 x))

theorem Fourier_series {a : ℕ → ℂ} {F : ℂ → ℂ}
    (hs : Summable (fun m => ‖a m‖))
    (hf : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun m => a m * z^m) (F z)) (n : ℕ) :
    Fourier n F = 2*(π:ℂ)*a n := by
  let f := fun m x => a m * (wave n x * (Complex.exp (logPoint 0 x))^m)
  have h₁ (m) : Continuous (f m) := by unfold f wave logPoint; fun_prop
  have h₂ (m x) : ‖f m x‖ ≤ ‖a m‖ := by
    simp [f,norm_wave,logPoint,Complex.norm_exp_ofReal_mul_I]
  have h₃ (x : ℝ) : HasSum (fun m => f m x)
      (wave n x * F (Complex.exp (logPoint 0 x))) := by
    convert! (hf (Complex.exp (logPoint 0 x)) (by simp [logPoint,
      Complex.norm_exp_ofReal_mul_I])).mul_left (wave n x) using 1
    funext m
    unfold f
    ring
  have hh := sum_integral h₁ hs h₂ h₃
  have he (m) : (∫ x in (0:ℝ)..2*π, f m x) = if m = n then 2*(π:ℂ)*a n else 0 := by
    unfold f
    rw [intervalIntegral.integral_const_mul,integral_mode]
    split <;> simp_all [mul_comm]
  simp only [he] at hh
  exact hh.unique (hasSum_ite_eq _ _)

end Stability.Slit
