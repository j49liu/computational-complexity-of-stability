import Stability.AppendixD.Clock.Grid

/-! # The half-angle chart and its derivative

Expressing the derivative as a sum of positive fractions avoids a
separate argument at t = π, where tan(t/2) is singular. -/

noncomputable section
namespace Stability.Isolation.Clock
open Real Set Filter Topology
variable {m : ℕ}

def factor (a t : ℝ) := sin (t/2) - a*cos (t/2)

def bundle (a : Fin m → ℝ) (s : Finset (Fin m)) (t : ℝ) :=
  product a s (sin (t/2)) (cos (t/2))

def chart (a b : Fin m → ℝ) (t : ℝ) := bundle b .univ t / bundle a .univ t

theorem factor_cont (a : ℝ) : Continuous (factor a) := by unfold factor; fun_prop

theorem bundle_cont (a : Fin m → ℝ) (s : Finset (Fin m)) :
    Continuous (bundle a s) := by unfold bundle product; fun_prop

theorem factor_angle (a t : ℝ) :
    sin ((t-angle a)/2) = factor a t * cos (arctan a) := by
  have h : sin (arctan a) = a * cos (arctan a) := by
    rw [sin_arctan,cos_arctan]
    ring
  rw [show (t-angle a)/2 = t/2-arctan a by unfold angle; ring,sin_sub,h,factor]
  ring

theorem factor_at (a : ℝ) : factor a (angle a) = 0 := by
  apply (mul_eq_zero.mp _).resolve_right (cos_arctan_pos a).ne'
  simp [← factor_angle]

theorem factor_ne {a t : ℝ} (hl : angle a - 2*π < t) (hr : t < angle a + 2*π)
    (hne : t ≠ angle a) : factor a t ≠ 0 := by
  intro h
  have hz := factor_angle a t
  rw [h,zero_mul] at hz
  rcases hne.lt_or_gt with ht|ht
  · have hs := sin_pos_of_pos_of_lt_pi (x := -((t-angle a)/2)) (by linarith) (by linarith)
    rw [sin_neg,hz] at hs
    linarith
  exact (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne' hz

theorem factor_shift (a t : ℝ) : factor a (t+2*π) = -factor a t := by
  rw [factor,factor,show (t+2*π)/2 = t/2+π by ring,sin_add_pi,cos_add_pi]
  ring

theorem bundle_ne {a : Fin m → ℝ} {t : ℝ} (h : ∀ i, factor (a i) t ≠ 0) :
    bundle a .univ t ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i (_ : i ∈ Finset.univ) => h i)

theorem bundle_zero {a : Fin m → ℝ} {t : ℝ} {i : Fin m} (h : factor (a i) t = 0) :
    bundle a .univ t = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h

theorem bundle_shift (a : Fin m → ℝ) (s : Finset (Fin m)) (t : ℝ) :
    bundle a s (t+2*π) = (-1)^s.card * bundle a s t := by
  change (∏ i ∈ s, factor (a i) (t+2*π)) = _ * ∏ i ∈ s, factor (a i) t
  simp only [factor_shift,Finset.prod_neg]

def piece (a t : ℝ) := cos (t/2)/factor a t

theorem piece_formula {a t : ℝ} (h : factor a t ≠ 0) :
    piece a t = (cotHalf (t - angle a) - a)/(1+a^2) := by
  have hp := cos_arctan_pos a
  have hs : sin (arctan a) = a * cos (arctan a) := by
    rw [sin_arctan,cos_arctan]
    ring
  rw [piece,cotHalf,factor_angle,show (t-angle a)/2 = t/2-arctan a by unfold angle; ring,
    cos_sub,hs]
  have hc : 0 < 1+a^2 := by positivity
  field_simp
  unfold factor
  ring

theorem piece_deriv {a t : ℝ} (h : factor a t ≠ 0) :
    HasDerivAt (piece a) (-1/(2*factor a t ^ 2)) t := by
  have hd := (hasDerivAt_id' t).div_const 2
  apply (hd.cos.div (hd.sin.sub (hd.cos.const_mul a)) h).congr_deriv
  change (-sin (t/2)*(1/2)*factor a t -
      cos (t/2)*(cos (t/2)*(1/2)-a*(-sin (t/2)*(1/2)))) / factor a t ^ 2 = _
  field_simp
  unfold factor
  linear_combination -(sin_sq_add_cos_sq (t/2))

theorem chart_formula {a b : Fin m → ℝ} {t : ℝ} (ha : Function.Injective a)
    (h : ∀ i, factor (a i) t ≠ 0) :
    chart a b t = 1 + ∑ i, residue a b i * piece (a i) t :=
  fraction_sum a b ha _ _ h

def slope (a b : Fin m → ℝ) (t : ℝ) :=
  ∑ i, (-residue a b i)/(2*factor (a i) t ^ 2)

theorem chart_deriv {a b : Fin m → ℝ} {t : ℝ} (ha : Function.Injective a)
    (h : ∀ i, factor (a i) t ≠ 0) : HasDerivAt (chart a b) (slope a b t) t := by
  have he : ∀ᶠ u in 𝓝 t, ∀ i, factor (a i) u ≠ 0 :=
    eventually_all.mpr fun i => (factor_cont _).continuousAt.eventually_ne (h i)
  have hh := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun i u => residue a b i * piece (a i) u)
    (fun i _ => (piece_deriv (h i)).const_mul (residue a b i))
  apply ((hh.const_add 1).congr_of_eventuallyEq (he.mono fun _ hu => chart_formula ha hu)).congr_deriv
  unfold slope
  apply Finset.sum_congr rfl
  intro i _
  ring

end Stability.Isolation.Clock
