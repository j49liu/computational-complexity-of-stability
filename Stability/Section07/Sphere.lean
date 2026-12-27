import Stability.Section07.Jet

/-! The projection and parity choice in the physical polynomial field.
Here P is the ambient, unprojected tangent input, evaluated at
(x/r,r²), with zero final component. -/
noncomputable section
namespace Stability.Radial
open Plane Pad Power Euler Set Filter Topology Real

variable {n : ℕ}

theorem coord_le (x : Space n) (i : Fin (n+2)) : |coord x i| ≤ ‖x‖ := by
  simpa [coord] using norm_le_pi_norm (coord x) i

theorem dot_le (x p : Space n) :
    |dot x p| ≤ ((n:ℝ)+2) * ‖x‖ * ‖p‖ := by
  unfold dot
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin (n+2), ‖x‖ * ‖p‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (coord_le _ _) (coord_le _ _) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]

theorem project_bound (x p : Space n) :
    ‖project x p‖ ≤ ((n:ℝ)+3)*radius x*‖p‖ := by
  have hr := norm_le_radius x
  have hp : 0 ≤ radius x := (norm_nonneg _).trans hr
  unfold project
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hp,
    abs_div,abs_of_nonneg hp]
  have hu : |dot x p|/radius x * ‖x‖ ≤ |dot x p| :=
    (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ |dot x p|/radius x)).trans
      (by rcases hp.eq_or_lt with he | he
          · rw [← he,mul_zero]; exact abs_nonneg _
          · rw [div_mul_cancel₀ _ he.ne'])
  have hh : ((n:ℝ)+2)*‖x‖*‖p‖ ≤ ((n:ℝ)+2)*radius x*‖p‖ := by gcongr
  linarith [dot_le x p]

theorem project_cont {P : Space n → Space n} {C : ℝ}
    (hb : ∀ x, radius x ≤ 1 → ‖P x‖ ≤ C) :
    ContinuousAt (fun x => project x (P x)) 0 := by
  have hh : Tendsto (fun x : Space n => ((n:ℝ)+3)*radius x*C) (𝓝 0) (𝓝 0) := by
    simpa only [radius_zero,mul_zero,zero_mul] using
      ((radius_cont.continuousAt (x := (0:Space n))).tendsto.const_mul
        ((n:ℝ)+3)).mul_const C
  have he : project (0:Space n) (P 0) = 0 := by simp [project,radius_zero]
  rw [ContinuousAt,he,tendsto_iff_dist_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (.of_forall fun _ => dist_nonneg)
  filter_upwards [(radius_cont.continuousAt (x := (0:Space n))).eventually
    (gt_mem_nhds (by rw [radius_zero]; norm_num : radius (0:Space n) < 1))] with x hx
  rw [dist_zero_right]
  exact (project_bound _ _).trans (mul_le_mul_of_nonneg_left (hb _ hx.le)
    (mul_nonneg (by positivity) (sqrt_nonneg _)))

theorem project_zero {x p : Space n} {j : Fin (n+2)}
    (hp : coord p j = 0) (hx : coord x j ≠ 0) (ht : project x p = 0) : p = 0 := by
  have hn : x ≠ 0 := by
    intro he
    apply hx
    simp [he,coord]
  have hh := congrArg (fun y => coord y j) ht
  simp only [project,coord,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    map_zero,Pi.zero_apply] at hh
  change radius x * coord p j - dot x p / radius x * coord x j = 0 at hh
  rw [hp,mul_zero,zero_sub,neg_eq_zero] at hh
  rw [project,(mul_eq_zero.mp hh).resolve_right hx,zero_smul,sub_zero] at ht
  exact (smul_eq_zero.mp ht).resolve_left (radius_pos hn).ne'

def parity (k J : ℕ) (i : Option (Fin (n+2))) (x : Space n) :=
  match i with
  | none => (1:ℝ)
  | some j => 1 + coord x j ^ (2*k+1-8*J) / 100

theorem parity_cont (k J : ℕ) (i : Option (Fin (n+2))) :
    Continuous (parity (n := n) k J i) := by
  cases i with
  | none => exact continuous_const
  | some j =>
    have hc := (continuous_apply j).comp (sep n).symm.continuous
    exact continuous_const.add ((hc.pow _).div_const _)

theorem parity_small {k J : ℕ} (hk : 4*J ≤ k) (i : Option (Fin (n+2))) (x : Space n)
    (hx : radius x ≤ 1) :
    |parity k J i x - 1| ≤ (radius x ^ 2) ^ (k - 4*J)/100 := by
  cases i with
  | none => simp [parity]; positivity
  | some j =>
    have he := pow_le_pow_left₀ (abs_nonneg _) ((coord_le x j).trans (norm_le_radius x)) 2
    rw [sq_abs] at he
    exact Barrier.parity_bound hk he (pow_le_one₀ (sqrt_nonneg _) hx)

structure Sphere (n : ℕ) where
  d : ℕ
  k : ℕ
  J : ℕ
  w : Fin (n+2)
  i : Option (Fin (n+2))
  high : 2 ≤ d
  order : 4*J ≤ k
  γ : ℝ
  damp : 0 < γ
  P : Space n → Space n
  β : Space n → ℝ
  last : ∀ x, coord (P x) w = 0
  equator : ∀ x, coord x w = 0 → β x = 0
  fixed : ∀ x, P x = 0 → β x = 0
  bounded : ∀ x, |β x| ≤ γ/2 * max 1 ((radius x ^ 2)^(4*J))
  local_bound : ∃ C : ℝ, ∀ x, radius x ≤ 1 → ‖P x‖ ≤ C

namespace Sphere
variable (V : Sphere n)

def field (x : Space n) :=
  radius x^V.d •
    (parity V.k V.J V.i x • project x (V.P x) +
      (V.β x - V.γ*((radius x ^ 2)^(V.k-4*V.J) + (radius x ^ 2)^V.k)) • x)

def law : Law V.field where
  J := V.J
  k := V.k
  d := V.d
  γ := V.γ
  T x := project x (V.P x)
  β := V.β
  χ := parity V.k V.J V.i
  damping := V.damp
  order := V.order
  zero := by simp [field,radius_zero,zero_pow (by have := V.high; omega : V.d ≠ 0)]
  tangent := fun x => project_tangent x _
  stationary x ht := by
    by_cases he : coord x V.w = 0
    · exact V.equator x he
    exact V.fixed x (project_zero (V.last x) he ht)
  parity := parity_small V.order V.i
  bounded := V.bounded
  equation _ _ := rfl

theorem regular : ContinuousAt V.law.T 0 := by
  obtain ⟨C,hC⟩ := V.local_bound
  exact project_cont hC

theorem linearization : HasFDerivAt (𝕜 := ℝ) V.field 0 0 :=
  V.law.linearization V.high V.regular

end Sphere
end Stability.Radial
