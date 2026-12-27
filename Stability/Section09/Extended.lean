import Stability.Section09.SelectVerified
import Stability.Section09.RewardModel

/-! # Combining the two tests in the original affine time -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

def Moment [Fintype ι] (x : ℝ → Vec ι) (m : ℕ) :=
  ∃ B : ℝ, ∀ᶠ T : ℝ in atTop, T⁻¹ * (∫ t in (0:ℝ)..T, size (x t)^m) ≤ B

theorem fst_continuous : Continuous (fst (ι := ι) (κ := κ)) :=
  continuous_pi fun i => continuous_apply (Sum.inl i)

theorem snd_continuous : Continuous (snd (ι := ι) (κ := κ)) :=
  continuous_pi fun i => continuous_apply (Sum.inr i)

theorem project {N : ℕ} [Fintype ι] {x : ℝ → Vec (Fin N ⊕ ι)} {m : ℕ}
    (hx : Continuous x) (h : Moment x m) :
    ∃ B : ℝ, ∀ᶠ T : ℝ in atTop,
      T⁻¹ * (∫ t in (0:ℝ)..T, Real.sqrt (HGAS.normSq (fst (x t))) ^ (2*(m:ℝ))) ≤ B := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ),hB] with T hT h
  apply le_trans _ h
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have he (t : ℝ) : Real.sqrt (HGAS.normSq (fst (x t))) ^ (2*(m:ℝ)) =
      size (fst (x t))^m := by
    rw [← finite_size,Real.rpow_mul_natCast (by positivity),
      Real.rpow_two,Real.sq_sqrt (size_nonneg _)]
  simp_rw [he]
  refine intervalIntegral.integral_mono_on hT
    (((size_continuous.comp (fst_continuous.comp hx)).pow m).intervalIntegrable _ _)
    (((size_continuous.comp hx).pow m).intervalIntegrable _ _) ?_
  intro t _
  apply pow_le_pow_left₀ (size_nonneg _)
  exact le_trans (le_add_of_nonneg_right (size_nonneg _)) (size_split _).ge

open Rates.Universal
namespace Tests.Data
variable {N H : ℕ} (D : Data N H)

abbrev Extra (N : ℕ) := Fin N ⊕ Fin 6
abbrev Out (H : ℕ) := Fin H ⊕ Fin 3

def dynamics (e p : ℝ) (x : Vec (Extra N)) :=
  cat (D.field e p (fst x)) (Select.field p (snd x))

def output (b : ℝ) (x : Vec (Extra N)) :=
  cat (D.h (fst x)) (Select.output b (snd x))

def residuals (x : Vec (Extra N)) : ℝ :=
  D.h (fst x) D.residual + Select.residual (snd x)

theorem residuals_nonneg (h : D.Specification) (x : Vec (Extra N)) : 0 ≤ D.residuals x :=
  add_nonneg (h.nonnegative _) (Select.residual_nonneg _)

theorem residuals_eq (h : D.Specification) (x : Vec (Extra N)) :
    D.residuals x = 0 ↔ D.h (fst x) D.residual = 0 ∧ Select.residual (snd x) = 0 :=
  add_eq_zero_iff_of_nonneg (h.nonnegative _) (Select.residual_nonneg _)

theorem split_motion {e p : ℝ} {x : ℝ → Vec (Extra N)}
    (hx : ∀ t, HasDerivAt x (D.dynamics e p (x t)) t) :
    (∀ t, HasDerivAt (fst ∘ x) (D.field e p (fst (x t))) t) ∧
    ∀ t, HasDerivAt (snd ∘ x) (Select.field p (snd (x t))) t :=
  ⟨fun t => hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mp (hx t) (.inl i),
   fun t => hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mp (hx t) (.inr i)⟩

theorem classify (h : D.Specification) {e : ℕ} {a b : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b)
    {x : ℝ → Vec (Extra N)} (hx : ∀ t, HasDerivAt x (D.dynamics e a⁻¹ (x t)) t)
    (hr : HGAS.ForwardRecurrentAt x 0) (hv : ∀ t, D.residuals (x t) = 0)
    (ht : ∀ i, Select.MeanZero (fun t => D.output b (x t) i))
    {m : ℕ} (hm : 1 ≤ m) (hM : Moment x m) :
    ∃ j : ℕ, ¬U e j ∧ a*b = scale j := by
  obtain ⟨h₁,h₂⟩ := D.split_motion hx
  have hd t := (D.residuals_eq h _).mp (hv t)
  obtain ⟨j,hj,rfl⟩ := Select.force (one_le_inv₀ ha |>.mpr ha') hb h₂
    (fun t => (hd t).2) (fun i => ht (.inr i))
  have hc : Continuous x := continuous_iff_continuousAt.mpr fun t => (hx t).continuousAt
  refine ⟨j,h.sound e j (fst ∘ x) ?_ (hr.map fst_continuous) (fun t => (hd t).1)
    (2*m) ?_ (project hc hM) (fun i => ht (.inl i)),?_⟩
  · intro t
    rw [hj] at h₁
    exact h₁ t
  · have h' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    linarith
  · unfold scale
    rw [← hj,div_inv_eq_mul,mul_comm]

end Tests.Data
end Stability.Reward
