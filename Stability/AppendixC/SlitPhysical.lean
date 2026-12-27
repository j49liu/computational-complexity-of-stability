import Stability.AppendixC.SlitTime

/-! Reparametrize a full auxiliary trajectory by physical time. The
time derivative is multiplied by s³D¹², without changing the image,
the growth bound, or convergence at positive infinity. -/
noncomputable section
namespace Stability.Slit
open Real Set Filter Topology
open scoped ComplexConjugate
variable {X : Path} {C t : ℝ} {F : ℂ → ℂ}


def Path.multiplier (X : Path) (t : ℝ) := X.s t ^ 3 * X.D t ^ 12

def Path.run (X : Path) (τ : ℝ → ℝ) : Path :=
  ⟨X.z ∘ τ,X.Y ∘ τ,X.T ∘ τ⟩

structure Physical (C : ℝ) (F : ℂ → ℂ) (X : Path) : Prop where
  pos : ∀ t, 0 ≤ t → 0 < X.s t
  z : ∀ t, 0 ≤ t → HasDerivAt X.z (X.multiplier t • (X.v C t / 2 * X.z t)) t
  Y : ∀ t, 0 ≤ t → HasDerivAt X.Y
    (X.multiplier t • (X.μ C F t • X.Y t + X.A t • X.M C F t)) t
  T : ∀ t, 0 ≤ t → HasDerivAt X.T (X.multiplier t * (X.μ C F t * X.T t)) t

theorem parameter {K : ℝ} (hk : 1 < K) :
    ∃ C : ℚ, 2 < (C:ℝ) ∧ (C:ℝ) < 2+1/1000 ∧ (C:ℝ) < K+1/K := by
  have hp : 0 < K := by linarith
  have h : 2 < K+1/K := by
    rw [add_comm K,← sub_lt_iff_lt_add,lt_div_iff₀ hp]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hk.ne')]
  obtain ⟨c,hc,hc'⟩ := exists_rat_btwn (lt_min (by norm_num : (2:ℝ) < 2+1/1000) h)
  exact ⟨c,hc,lt_min_iff.mp hc'⟩

namespace Orbit
variable (h : Orbit C F X)
include h

theorem physical {K : ℝ} (hk : 1 < K) (hc : 0 < C) (hu : C < K+1/K) :
    ∃ τ : ℝ ≃o ℝ, τ 0 = 0 ∧ Physical C F (X.run τ) ∧
      (∀ t, 0 ≤ t → (X.run τ).s t ≤ K^2 * X.s 0) ∧
      (Tendsto (X.run τ).s atTop (𝓝 0) ↔ Tendsto X.s atTop (𝓝 0)) := by
  let R := K^2 * X.s 0
  have hm : ContinuousOn X.multiplier (Ici 0) := by
    have hs : ContinuousOn X.s (Ici 0) := HasDerivAt.continuousOn (fun _ ht => h.s_deriv ht)
    have hL : ContinuousOn X.L (Ici 0) := HasDerivAt.continuousOn (fun _ ht => h.L_deriv ht)
    have hA : ContinuousOn X.A (Ici 0) := HasDerivAt.continuousOn (fun _ ht => h.A_deriv ht)
    exact (hs.pow 3).mul ((hA.add (hs.mul hL)).pow 12)
  have hp (t : ℝ) (ht : 0 ≤ t) : 0 < X.multiplier t :=
    mul_pos (pow_pos (h.pos t ht) _) (pow_pos (h.Dpos ht) _)
  have hb (t : ℝ) (ht : 0 ≤ t) : X.multiplier t ≤ R^3 * (R + R*R)^12 := by
    have hs : X.s t ≤ R := h.excursion hk hc hu ht
    have hA : X.A t ≤ R := (le_add_of_nonneg_left (X.L_nonneg t)).trans hs
    have hL : X.L t ≤ R := (le_add_of_nonneg_right (X.A_nonneg t)).trans hs
    have hr := (h.pos t ht).trans_le hs
    have hd : X.D t ≤ R + R*R := add_le_add hA (mul_le_mul hs hL (X.L_nonneg _) hr.le)
    exact mul_le_mul (pow_le_pow_left₀ (h.pos _ ht).le hs _)
      (pow_le_pow_left₀ (h.Dpos ht).le hd _) (by positivity) (by positivity)
  obtain ⟨τ,h₀,hd⟩ := time_change hm hp hb
  have he (t : ℝ) (ht : 0 ≤ t) : 0 ≤ τ t := h₀ ▸ τ.monotone ht
  refine ⟨τ,h₀,⟨fun t ht => h.pos _ (he t ht),fun t ht => ?_,fun t ht => ?_,
    fun t ht => ?_⟩,fun t ht => h.excursion hk hc hu (he t ht),?_⟩
  · exact (h.z _ (he t ht)).scomp t (hd t ht)
  · exact (h.Y _ (he t ht)).scomp t (hd t ht)
  · exact (h.T _ (he t ht)).scomp t (hd t ht)
  change Tendsto (X.s ∘ τ) atTop (𝓝 0) ↔ _
  exact ⟨fun h => by simpa [Function.comp_def] using h.comp τ.symm.tendsto_atTop,
    fun h => h.comp τ.tendsto_atTop⟩

end Orbit
end Stability.Slit
