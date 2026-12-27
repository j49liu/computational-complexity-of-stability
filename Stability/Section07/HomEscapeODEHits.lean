import Stability.Section07.HomEscapeODE
import Stability.Section07.HomOrbit

/-! # Instability from a single angular witness

The first result uses unit directions on forward angular time. The
orbit version permits the product norm and an arbitrary initial
logarithmic radius. -/
namespace Stability.Homogeneous
open Plane Real Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {u : E} {B b θ g : ℝ → ℝ} {y : ℝ → E} {k : ℕ}
    {τ : ℕ → ℝ} {K a T : ℝ}

/-- The same forward angular trajectory gives finite escape from
every positive radius on the indicated ray. -/
theorem escape_of_directional_growth (hf : LocallyLipschitz F)
    (hom : Homogeneous (k+1) F) (hk : 0 < k)
    (h : HitGrowth B τ a T)
    (hang : ∀ t : ℝ, 0 ≤ t → ‖y t‖ = 1 ∧ HasDerivAt B (b t) t ∧
      HasDerivAt y (F (y t) - b t • y t) t) :
    (∀ r : ℝ, 0 < r → Escapes F (r • y 0)) ∧ ¬ ODE.LS F ∧ ¬ ODE.LAS F ∧ ¬ ODE.GAS F := by
  have escape (r : ℝ) (hr : 0 < r) : Escapes F (r • y 0) := by
    have hn : ‖r • y 0‖ = r := by
      rw [norm_smul,(hang 0 le_rfl).1,Real.norm_of_nonneg hr.le,mul_one]
    have hx : r • y 0 ≠ 0 := norm_pos_iff.mp (hn.symm ▸ hr)
    have p := AngularPath.of_direction (fun c _ => hom c) hx (by rw [hn]) h.initial hang
    exact p.escape h (by exact_mod_cast hk) hx
  exact ⟨escape,(escape 1 zero_lt_one).unstable hf hom⟩

namespace Orbit

theorem escape (p : Orbit F K u y B) (hom : Homogeneous (k+1) F)
    (hk : 0 < k) (hK : 0 < K) (h : HitGrowth (fun t => B t - B 0) τ a T) :
    Escapes F u := by
  apply h.escape (show 0 < (k:ℝ) by exact_mod_cast hk) (exp_pos (-(k:ℝ)*B 0))
    (mul_pos hK (exp_pos (B 0))) (y := fun t => exp (B t) • y t) p.start
  · intro t _
    rw [← exp_add,show -(k:ℝ)*B 0 + -(k:ℝ)*(B t-B 0) = -((k:ℝ)*B t) by ring,
      exp_neg,exp_nat_mul]
    exact p.transport hom _
  intro t _
  rw [norm_smul,Real.norm_of_nonneg (exp_pos _).le,mul_assoc,← exp_add,
    add_sub_cancel,mul_comm K]
  exact mul_le_mul_of_nonneg_left (p.lower t) (exp_pos _).le

/-- The damping and the hit-spacing bound are those of Theorem
7.3(ii). No hypothesis about the physical lifetime is needed. -/
theorem unstable_of_hits (p : Orbit F K u y B) (hf : LocallyLipschitz F)
    (hom : Homogeneous (k+1) F) (hk : 0 < k) (hK : 0 < K)
    (hθ : ∀ t ∈ Ici 0, HasDerivAt θ (g t) t)
    (hb : ∀ t ∈ Ici 0, HasDerivAt B (g t - 1/(1+T)) t)
    (hp : ∀ t ∈ Ici 0, (∃ j : ℤ, θ t = (j:ℝ)*(2*π)) → 0 < g t)
    (ht : StrictMono τ) (hz : τ 0 = 0) (hg : ∀ n, τ (n+1) - τ n ≤ T)
    (hh : ∀ n, ∃ j : ℤ, θ (τ n) = (j:ℝ)*(2*π)) :
    Escapes F u ∧ ¬ ODE.LS F ∧ ¬ ODE.LAS F ∧ ¬ ODE.GAS F := by
  have hT : 0 < T := (sub_pos.mpr (ht (Nat.lt_succ_self 0))).trans_le (hg 0)
  have hδ : 1/(1+T)*T ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  have h := HitGrowth.of_phase (B := fun t => B t - B 0) hθ
    (fun t ht => (hb t ht).sub_const (B 0)) (sub_self _) (by linarith [pi_gt_three] : 1 < 2*π)
    (by positivity) hδ hp ht hz hg hh
  have he := p.escape hom hk hK h
  exact ⟨he,he.unstable hf hom⟩

end Orbit
end Stability.Homogeneous
