import Stability.Section09.SelectCoordinates

/-! # The integer selector in real coordinates -/
noncomputable section
namespace Stability.Reward.Select
open Complex Filter Topology
open scoped ComplexConjugate
open HGAS.Analysis

def residual (z : Vec (Fin 6)) :=
  (normSq (X z) - 1)^2 + (normSq (Y z) - 1)^2 + normSq (defect (X z) (U z))

def output (b : ℝ) (z : Vec (Fin 6)) : Vec (Fin 3) :=
  ![residual z,(test b (Y z) (U z)).re,(test b (Y z) (U z)).im]

theorem residual_nonneg (z : Vec (Fin 6)) : 0 ≤ residual z :=
  add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (normSq_nonneg _)

theorem residual_eq (z : Vec (Fin 6)) :
    residual z = 0 ↔ ‖X z‖ = 1 ∧ ‖Y z‖ = 1 ∧ defect (X z) (U z) = 0 := by
  unfold residual
  rw [add_eq_zero_iff_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (normSq_nonneg _),
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),normSq_eq_zero,
    sq_eq_zero_iff,sq_eq_zero_iff,sub_eq_zero,sub_eq_zero,normSq_eq_norm_sq,
    normSq_eq_norm_sq,and_assoc]
  have h (u : ℂ) : ‖u‖^2 = 1 ↔ ‖u‖ = 1 := by
    constructor
    · intro hu
      nlinarith [norm_nonneg u]
    · intro hu
      rw [hu,one_pow]
  rw [h,h]

theorem force {p b : ℝ} (hp : 1 ≤ p) (hb : 0 < b) {z : ℝ → Vec (Fin 6)}
    (hz : ∀ t, HasDerivAt z (field p (z t)) t) (hr : ∀ t, residual (z t) = 0)
    (ht : ∀ i, MeanZero fun t => output b (z t) i) :
    ∃ j : ℕ, p = j+1 ∧ b = (1/2:ℝ)^(j+1) := by
  have h t := (residual_eq _).mp (hr t)
  exact (to_motion hz).force ⟨fun t => (h t).1,fun t => (h t).2.1,fun t => (h t).2.2⟩
    hp hb (ht 1) (ht 2)

def orbit (p t : ℝ) := triple (wave 1 t) (wave p t) (reciprocal t)

theorem orbit_deriv (p t : ℝ) : HasDerivAt (orbit p) (field p (orbit p t)) t := by
  simp only [field,orbit,X_triple,Y_triple,U_triple]
  exact triple_deriv ((oscillator p).dx _) ((oscillator p).dy _) ((oscillator p).du _)

theorem orbit_valid (p t : ℝ) : residual (orbit p t) = 0 := by
  rw [residual_eq,orbit,X_triple,Y_triple,U_triple]
  exact ⟨wave_norm _ _,wave_norm _ _,(normalized p).reciprocal t⟩

theorem orbit_bound (p t : ℝ) : size (orbit p t) ≤ 6 := by
  rw [orbit,triple_size,wave_norm,wave_norm]
  nlinarith [sq_le_sq₀ (norm_nonneg (reciprocal t)) (by norm_num : (0:ℝ) ≤ 2) |>.mpr
    (reciprocal_bound t)]

theorem orbit_primitive (n : ℕ) :
    ∃ P : ℝ → Vec (Fin 3), ∀ t, size (P t) ≤ 4 ∧
      HasDerivAt P (output ((1/2:ℝ)^n) (orbit n t)) t := by
  obtain ⟨A,hA⟩ := oscillator_primitive n
  refine ⟨fun t => ![0,(A t).re,(A t).im],fun t => ⟨?_,?_⟩⟩
  · have h := pow_le_pow_left₀ (norm_nonneg _) (hA t).1 2
    rw [Complex.sq_norm,normSq_apply] at h
    simp [size_sum,Fin.sum_univ_three]
    nlinarith
  · rw [output,orbit_valid]
    simp only [orbit,Y_triple,U_triple]
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasDerivAt_const t (0:ℝ)
    · exact re_deriv (hA t).2
    · exact im_deriv (hA t).2

end Stability.Reward.Select

