import Stability.Section08.Fourier
import Stability.Section08.Integral

/-! The dichotomy for nondegenerate ratio orbits. The integer data
are values on the natural grid. The estimate on short segments is
the polynomial approximation step of the argument. -/
noncomputable section
namespace Stability.Uniform
open Filter Set Real

variable {k D : ℕ} {α B P K : ℝ} {p : Fin k → ℝ} {z : ℂ} {y : Fin k → ℂ}
    {U : Fin k → ℝ → ℝ} {A : ℝ → ℝ}

theorem test [Nonempty (Fin k)] (Z : (Fin k → ℕ) → ℤ)
    (r : ∀ i, Ratio α B (α^D*P) D (observe (y i) z α (p i)) (U i) A)
    (hy : ∀ i, ‖y i‖ ≤ 1) (hz : ‖z‖ ≤ 1/2) (hk : 1 ≤ K)
    (approx : ∀ m : Fin k → ℕ, (∀ i, |(m i:ℝ)-p i| < α^D/(4*K)) →
      |P - Z m| ≤ α/4) :
    (∃ m : Fin k → ℕ, Z m = 0 ∧ ∀ i, |(m i:ℝ)-p i| < 1/4) ∨
    (MeasureTheory.Integrable A ∧ (∫ t, A t) ≤ 16*K+π) := by
  obtain ⟨i⟩ := ‹Nonempty (Fin k)›
  have ha := (r i).alpha
  have ha' := (r i).small
  by_cases h : ∃ m : Fin k → ℕ, ∀ i, |(m i:ℝ)-p i| < α^D/(4*K)
  · obtain ⟨m,hm⟩ := h
    by_cases he : Z m = 0
    · refine .inl ⟨m,he,fun j => (hm j).trans_le ?_⟩
      rw [div_le_iff₀ (by linarith)]
      linarith [(show α^D ≤ 1 from pow_le_one₀ ha.le ha')]
    have hi : 1 ≤ |(Z m:ℝ)| := by
      exact_mod_cast (show 1 ≤ |Z m| by have := abs_pos.mpr he; omega)
    have hp : 1/2 ≤ |P| := by
      have hu := abs_sub_abs_le_abs_sub (Z m:ℝ) P
      rw [abs_sub_comm (Z m:ℝ) P] at hu
      linarith [approx m hm]
    have hp' : α^D/2 ≤ |α^D*P| := by
      rw [abs_mul,abs_of_pos (pow_pos ha D)]
      linarith [mul_le_mul_of_nonneg_left hp (pow_pos ha D).le]
    obtain ⟨h₁,h₂⟩ := (r i).near hp' (observe_le (hy i) hz _ _)
    exact .inr ⟨h₁,h₂.trans (by linarith [pi_pos])⟩
  right
  have hg : ∃ j, ∀ n : ℕ, α^D/(4*K) ≤ |(n:ℝ)-p j| := by
    by_contra! hh
    choose m hm using hh
    exact h ⟨m,hm⟩
  obtain ⟨j,hj⟩ := hg
  have hk' : 0 < K := by linarith
  exact (r j).far hk (gap_primitive (hy j) hz ha (by positivity) hj (r j).input)

/-- At a resonant frequency the chosen phase cancels the drift.
This gives a uniform bound on the projected coordinate. -/
theorem resonant {m : ℕ} {Y : ℂ} {u : ℝ → ℝ}
    (r : Ratio α B 0 D (observe Y z α m) u A)
    (hy : ‖Y‖ ≤ 1) (hz : ‖z‖ ≤ 1/2) (he : (Y*z^m).re = B) (t : ℝ) :
    |u t| ≤ |u 0| + B*α^(2*D)*(2/α) := by
  have ha := r.alpha
  have hb := r.pos
  have hp := resonant_primitive hy hz ha m r.input t
  rw [he,intervalIntegral.integral_sub (r.input.intervalIntegrable _ _)
    intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hp
  have hh : u t - u 0 =
      B*α^(2*D)*((∫ x in (0:ℝ)..t, observe Y z α m x)-t*B) := by
    linarith [r.primitive t]
  have hn := abs_sub_abs_le_abs_sub (u t) (u 0)
  rw [hh,abs_mul,abs_of_pos (by positivity : 0 < B*α^(2*D))] at hn
  linarith [mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ B*α^(2*D))]

end Stability.Uniform

namespace Stability.Uniform
open Filter Set

/-- The exact ratio identity supplies the positive lower bound,
uniform in all forward times. -/
theorem divergent {k D : ℕ} [Nonempty (Fin k)] {α B : ℝ} {z : ℂ} {y : Fin k → ℂ}
    {U : Fin k → ℝ → ℝ} {A : ℝ → ℝ} {m : Fin k → ℕ}
    (r : ∀ i, Ratio α B 0 D (observe (y i) z α (m i)) (U i) A)
    (hy : ∀ i, ‖y i‖ ≤ 1) (hz : ‖z‖ ≤ 1/2) (he : ∀ i, (y i*z^(m i)).re = B)
    (hA : ∀ t, A t = α^(2*D)*B^2/(1+∑ i, U i t ^ 2)) :
    Tendsto (fun t => ∫ u in (0:ℝ)..t, A u) atTop atTop := by
  obtain ⟨i⟩ := ‹Nonempty (Fin k)›
  have ha := (r i).alpha
  have hb := (r i).pos
  let L (j : Fin k) := |U j 0| + B*α^(2*D)*(2/α)
  let c := α^(2*D)*B^2/(1+∑ j, L j ^ 2)
  have hc : 0 < c := by unfold c; positivity
  have hlo (t : ℝ) : c ≤ A t := by
    rw [hA]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity)
      (add_le_add_right (Finset.sum_le_sum ?_) _)
    intro j _
    have hh := pow_le_pow_left₀ (abs_nonneg _) (resonant (r j) (hy j) hz (he j) t) 2
    rwa [sq_abs] at hh
  refine tendsto_atTop_mono' _ ?_ (tendsto_id.const_mul_atTop hc)
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ht (f := fun _ => c) intervalIntegrable_const
    ((r i).output.intervalIntegrable _ _) (fun x _ => hlo x)
  simpa [mul_comm] using hi

end Stability.Uniform

namespace Stability.Uniform

/-- The differential identity for one coordinate in the projection
equations. The common scalar M represents the inner product with h. -/
theorem ratio_deriv {u w : ℝ → ℝ} {B M h t : ℝ}
    (hu : HasDerivAt u (B*w t*h - u t*w t*M) t)
    (hw : HasDerivAt w (-(w t)^2 * M) t) (hn : w t ≠ 0) :
    HasDerivAt (fun t => u t / w t) (B*h) t := by
  convert hu.div hw hn using 1
  field_simp
  ring

theorem output_eq {k : ℕ} {u : Fin k → ℝ} {w B a : ℝ}
    (hb : B = (∑ i, u i ^ 2) + w^2) (hn : w ≠ 0) :
    a*B*w^2 = a*B^2/(1+∑ i, (u i/w)^2) := by
  have hd : 0 < 1 + ∑ i, (u i/w)^2 := by positivity
  rw [eq_div_iff hd.ne']
  simp_rw [div_pow]
  rw [← Finset.sum_div,hb]
  field_simp
  ring

theorem output_le {k : ℕ} {u : Fin k → ℝ} {w B a : ℝ}
    (ha : 0 ≤ a) (hb : B = (∑ i, u i ^ 2) + w^2) (hn : w ≠ 0) (i : Fin k) :
    a*B*w^2 ≤ a*B^2 * (1+(u i/w)^2)⁻¹ := by
  rw [output_eq hb hn,← div_eq_mul_inv]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) (add_le_add_right ?_ _)
  exact Finset.single_le_sum (f := fun j => (u j/w)^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

end Stability.Uniform

namespace Stability.Uniform
open Complex

/-- Phase selection for a positive integer resonance. Here X = αm and
z = α/2. The strict hypotheses leave the choice of B to the caller. -/
theorem select_phase {X z B : ℝ} {m : ℕ} (hz : 0 < z) (hb : 0 < B) (hB : B < X*z^m) :
    ∃ Y : ℂ, ‖Y‖^2 = X ∧ ((star Y)^2 * (z:ℂ)^m).re = B := by
  let r := B/z^m
  have hr : 0 < r := by unfold r; positivity
  have h : r < X := (div_lt_iff₀ (pow_pos hz m)).mpr hB
  let a := Real.sqrt ((X+r)/2)
  let b := Real.sqrt ((X-r)/2)
  have ha : a^2 = (X+r)/2 := Real.sq_sqrt (by linarith)
  have hb' : b^2 = (X-r)/2 := Real.sq_sqrt (by linarith)
  have he : (a^2-b^2)*z^m = B := by
    rw [show a^2-b^2 = r by linarith]
    exact div_mul_cancel₀ _ (pow_pos hz m).ne'
  refine ⟨⟨a,b⟩,?_,?_⟩
  · rw [Complex.sq_norm,Complex.normSq_apply]
    dsimp
    linarith
  rw [← Complex.ofReal_pow,pow_two]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  simp
  linarith

end Stability.Uniform
