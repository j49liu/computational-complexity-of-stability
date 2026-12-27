import Stability.Section09.SphereMean
import Stability.Section09.NoCycle
import Stability.Section09.Cutoff

/-! # Attaching the squared radius to every angular orbit -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open Tests.Data Rates.Universal
namespace Angular
variable {N H : ℕ}

namespace Rotor
variable (A : Rotor N H)

structure Bound (C : ℝ) : Prop where
  lower : 4 ≤ C
  upper : ∀ v, size v = 5 → A.observe v ≤ C

theorem bound : ∃ C, A.Bound C := by
  obtain ⟨C,hC⟩ := sphere_compact.exists_bound_of_continuousOn
    A.observe_form.contDiff.continuous.continuousOn
  exact ⟨max 4 C,le_max_left _ _,fun v hv =>
    (le_abs_self _).trans ((hC v hv).trans (le_max_right _ _))⟩

def speed (q : ℝ) (p : Point N H × ℝ) :=
  2 * rate q (weight p.1) (A.observe p.1) p.2

theorem speed_smooth (q : ℝ) : ContDiff ℝ 1 (A.speed q) := by
  have h₁ := A.observe_form.contDiff
  have h₂ := weight_form (N := N) (H := H) |>.contDiff
  unfold speed rate
  fun_prop

variable {A : Rotor N H} {C : ℝ}

theorem Bound.inward (h : A.Bound C) {q L : ℝ} (hq : 0 ≤ q) (hl : 0 < L)
    (hL : C*q < L) (v : Point N H) (hv : size v = 5) : A.speed q (v,L) < 0 := by
  have hw := weight_nonneg v
  have hw' := weight_le hv
  have hc : 0 ≤ C := by linarith [h.lower]
  have hr : weight v ^ 2 * A.observe v ≤ C :=
    (mul_le_mul_of_nonneg_left (h.upper _ hv) (sq_nonneg _)).trans
      (mul_le_of_le_one_left hc (pow_le_one₀ hw hw'))
  have ht := mul_lt_mul_of_pos_right
    ((mul_le_mul_of_nonneg_right hr hq).trans_lt hL) hl
  change 2 * (-(weight v ^ 2 * q ^ 2) + weight v ^ 2 * q * A.observe v * L - L ^ 2) < 0
  linarith [mul_nonneg (sq_nonneg (weight v)) (sq_nonneg q)]

variable {e : ℕ} {v : ℝ → Point N H}

def Radial (A : Rotor N H) (v : ℝ → Point N H) (C : ℝ) (s : ℝ → ℝ) :=
  Track (ratio (v 0)) C (weight ∘ v) (A.observe ∘ v) s ∧
    ∀ t, 0 ≤ t → HasDerivAt s (A.speed (ratio (v 0)) (v t,s t) * s t) t

theorem radius (h : A.Bound C) (hv : A.Path e v) {a : ℝ} (ha : 0 < a) :
    ∃ s, s 0 = a ∧ A.Radial v C s := by
  let q := ratio (v 0)
  let L := max a (C*q+1)
  have hi : a ≤ L := le_max_left _ _
  have hl : C*q < L := lt_of_lt_of_le (by linarith : C*q < C*q+1) (le_max_right _ _)
  obtain ⟨s,hs,hd⟩ := scalar_over (A.smooth e (A.core.β e)) (A.speed_smooth q)
    (A.prod_field _ _) excess_form.contDiff.continuous hv.deriv (hv.unit 0) ha hi
    (h.inward (ratio_nonneg _) (ha.trans_le hi) hl)
  refine ⟨s,hs,⟨ratio_nonneg _,h.lower,
    (weight_form.contDiff.continuous.comp hv.cont).continuousOn,
    (A.observe_form.contDiff.continuous.comp hv.cont).continuousOn,
    fun t _ => pow_le_one₀ (weight_nonneg _) (weight_le (hv.unit t)),
    fun t _ => h.upper _ (hv.unit t),ha.trans_eq hs.symm,?_⟩,hd⟩
  intro t ht
  apply (hd t ht).hasDerivWithinAt.congr_deriv
  simp only [speed,Function.comp_apply,q]
  ring

end Rotor

end Angular
end Stability.Reward

