import Stability.Section08.TensorMajorant

/-! # One polynomial choice of damping for all inputs -/
noncomputable section
namespace Stability.Uniform.Tensor
open Set Filter Topology Real
open scoped BigOperators ContDiff
variable {ι J : Type} [Fintype ι] [Fintype J] {n k : ℕ}

namespace Dynamics
variable (G : Dynamics n k)

structure Damped (e : ℕ) (d : ℝ) where
  b : ℝ
  η : ℝ
  bounds : G.Majorant e b
  depth : 0 < η
  small : η ≤ 1/4
  pos : 0 < d
  outside : ∀ y, sq y = 1 → η ≤ penalty y → G.P e y ≤ d * penalty y
  decrease : ∀ y, sq y = 1 → penalty y ≤ η →
    fderiv ℝ penalty y (angularField sq (G.field e d) y) ≤ -2*(2*b)*penalty y

theorem damp :
    ∃ d : ℕ → ℝ, RatForm (ι := Axis n k) (fun e _ => d e) ∧
      ∀ e, Nonempty (G.Damped e (d e)) := by
  obtain ⟨η,c,hη,hη',hc,hn⟩ := coercive n k
  obtain ⟨b,hb,hm⟩ := G.majorize
  obtain ⟨m,hmax⟩ := exists_nat_gt (max (1/η) (5/c))
  have h₁ := (div_lt_iff₀ hη).mp ((le_max_left _ _).trans_lt hmax)
  have h₂ := (div_lt_iff₀ hc).mp ((le_max_right _ _).trans_lt hmax)
  have hm₀ : 0 < (m:ℝ) := (by positivity : (0:ℝ) < 1/η).trans ((le_max_left _ _).trans_lt hmax)
  refine ⟨fun e => m * b e,(RatForm.nat m).mul hb,fun e => ?_⟩
  have hb₀ := lt_of_lt_of_le zero_lt_one (hm e).one
  refine ⟨⟨b e,η,hm e,hη,hη',by positivity,?_,?_⟩⟩
  · intro y hy hw
    apply ((le_abs_self _).trans ((hm e).rate.2.1 y (unit_norm hy))).trans
    have h : 1 ≤ (m:ℝ) * penalty y :=
      h₁.le.trans (mul_le_mul_of_nonneg_left hw hm₀.le)
    convert mul_le_mul_of_nonneg_right h hb₀.le using 1 <;> ring
  intro y hy hw
  rw [G.angular e _ hy,map_sub,map_smul,smul_eq_mul]
  have hD := (hm e).drift y hy (hw.trans hη')
  have hN := mul_le_mul_of_nonneg_left (hn y hy hw)
    (show 0 ≤ (m:ℝ) * b e by positivity)
  have hL := mul_le_mul_of_nonneg_right h₂.le (mul_nonneg hb₀.le (penalty_nonneg y))
  linarith

theorem reward_cont (e : ℕ) (d : ℝ) :
    Continuous (Balance.reward sq (G.field e d) (loss d)) := by
  have hP := (G.polyP.smooth e).continuous
  have hs := (sq_cont (ι := Axis n k)).continuous
  have hl : Continuous (loss (n := n) (k := k) d) :=
    continuous_const.mul penalty_cont.continuous
  unfold Balance.reward
  simp_rw [G.radial]
  exact continuous_const.max ((continuous_const.mul ((hP.mul hs).sub hl)).add hl)

variable {G} {e : ℕ} {d : ℝ}

theorem Damped.nonzero (H : G.Damped e d) (hn : 0 < n) :
    ∃ y, G.field e d y ≠ 0 := by
  let i : Fin n := ⟨0,hn⟩
  let y : State n k := Sum.elim (Pi.single i 1) 0
  have hc : sq (core y) = 1 := by
    change sq (Pi.single i 1 : V (Fin n)) = 1
    simp [sq,Pi.single_apply]
  have hb : sq (block y) = 0 := by
    change sq (0 : V (Word n k)) = 0
    simp [sq]
  have hy : sq y = 1 := by rw [sq_parts,hc,hb,add_zero]
  have hw : 1 ≤ penalty y := by
    have h := single_sq (rel y) none
    rw [rel,hc,hb,sub_zero,one_pow] at h
    exact h
  have ho := H.outside y hy (H.small.trans (by linarith))
  refine ⟨y,fun hz => ?_⟩
  have hr := G.radial e d y
  rw [hy,mul_one,radialRate,hz,map_zero,loss] at hr
  nlinarith [mul_pos H.pos (by linarith : 0 < penalty y)]

end Dynamics

end Stability.Uniform.Tensor
