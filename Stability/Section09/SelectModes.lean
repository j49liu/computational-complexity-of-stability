import Stability.Section09.SLL.HGAS.Analysis.CesaroExponentialSeriesArbitraryHorizon
import Mathlib.Analysis.Calculus.SmoothSeries

/-! # The moving Fourier coefficient used to select a positive integer -/
noncomputable section
namespace Stability.Reward.Select
open Complex Filter Topology
open scoped ComplexConjugate
open HGAS.Analysis

abbrev wave := realFrequencyExponential

def coefficient (x y : ℂ) (j : ℕ) := conj y * (x/2)^j

def frequency (p : ℝ) (j : ℕ) : ℝ := j - p

def ratio (x y : ℂ) (p t : ℝ) :=
  (1 - x * wave 1 t / 2)⁻¹ * conj (y * wave p t)

theorem wave_derivative (ω t : ℝ) :
    HasDerivAt (wave ω) ((ω : ℂ) * I * wave ω t) t := by
  unfold wave realFrequencyExponential
  convert (((hasDerivAt_id' t).ofReal_comp.const_mul ((ω:ℂ)*I)).cexp) using 1
  simp [mul_comm]

theorem wave_norm (p t : ℝ) : ‖wave p t‖ = 1 := norm_realFrequencyExponential p t

theorem wave_sub (p t : ℝ) (j : ℕ) :
    wave (frequency p j) t = wave 1 t ^ j * conj (wave p t) := by
  unfold wave realFrequencyExponential frequency
  rw [← exp_nat_mul,← exp_conj,← exp_add]
  congr 1
  simp only [map_mul,conj_ofReal,conj_I]
  push_cast
  ring

variable {x y : ℂ}

theorem coefficient_norm (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (j : ℕ) :
    ‖coefficient x y j‖ = (1/2:ℝ)^j := by
  simp [coefficient,norm_pow,hx,hy]

theorem summable (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    Summable fun j => ‖coefficient x y j‖ := by
  simp only [coefficient_norm hx hy]
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

theorem expansion (hx : ‖x‖ = 1) (y : ℂ) (p t : ℝ) :
    HasSum (fun j => coefficient x y j * wave (frequency p j) t) (ratio x y p t) := by
  have h : ‖x * wave 1 t / 2‖ < 1 := by rw [norm_div,norm_mul,wave_norm,hx]; norm_num
  convert (hasSum_geometric_of_norm_lt_one h).mul_right (conj (y * wave p t)) using 1
  funext j
  rw [coefficient,wave_sub,map_mul,mul_div_right_comm,mul_pow]
  ring
  rfl

theorem averages (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (p : ℝ) :
    Tendsto (fun n : ℕ => cesaroMeanAt (ratio x y p) n) atTop
      (𝓝 (∑' j, if frequency p j = 0 then coefficient x y j else 0)) := by
  have h : ratio x y p = exponentialSeries (coefficient x y) (frequency p) :=
    funext fun t => (expansion hx y p t).tsum_eq.symm
  rw [h]
  exact cesaroMeanAt_exponentialSeries_tendsto _ _ (summable hx hy) tendsto_natCast_atTop_atTop

theorem integer {p b : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hp : 1 ≤ p) (hb : 0 < b)
    (h : Tendsto (cesaroMeanAt (ratio x y p)) atTop (𝓝 (b : ℂ))) :
    ∃ j : ℕ, p = j+1 ∧ b = (1/2:ℝ)^(j+1) := by
  have he := tendsto_nhds_unique (averages hx hy p) (h.comp tendsto_natCast_atTop_atTop)
  obtain ⟨n,hn⟩ : ∃ n, frequency p n = 0 := by
    by_contra! hall
    simp [hall] at he
    exact (ofReal_ne_zero.mpr hb.ne') he.symm
  have hn' : (n : ℝ) = p := sub_eq_zero.mp hn
  rw [tsum_eq_single n,ite_eq_left hn] at he
  · have hi : 1 ≤ n := by exact_mod_cast (hp.trans_eq hn'.symm)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    refine ⟨j,by simpa using hn'.symm,?_⟩
    rw [← coefficient_norm hx hy,he,norm_real,Real.norm_eq_abs,abs_of_pos hb]
  · intro k hk
    apply ite_eq_right
    exact fun h => hk (Nat.cast_injective (R := ℝ) ((sub_eq_zero.mp h).trans hn'.symm))

end Stability.Reward.Select
