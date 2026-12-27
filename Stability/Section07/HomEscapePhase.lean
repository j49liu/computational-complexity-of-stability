import Stability.Section07.HomEscape
import Stability.Section07.HomUp
import Stability.Section05.Calculus

/-! # Escape from a sequence of upward phase crossings

On the selected path the logarithmic radius and the argument have
derivatives differing by the constant damping. The argument cannot
drop below the level of the last upward crossing. -/

namespace Stability.Homogeneous
open Set Real Filter Topology MeasureTheory

variable {θ g B : ℝ → ℝ} {τ : ℕ → ℝ} {T w δ : ℝ}

theorem HitGrowth.of_phase
    (hθ : ∀ t ∈ Ici 0, HasDerivAt θ (g t) t)
    (hb : ∀ t ∈ Ici 0, HasDerivAt B (g t - δ) t) (h₀ : B 0 = 0)
    (hw : 1 < w) (hδ : 0 ≤ δ) (hT : δ*T ≤ 1)
    (hp : ∀ t ∈ Ici 0, (∃ j : ℤ, θ t = (j:ℝ)*w) → 0 < g t)
    (ht : StrictMono τ) (hz : τ 0 = 0) (hg : ∀ n, τ (n+1) - τ n ≤ T)
    (hh : ∀ n, ∃ j : ℤ, θ (τ n) = (j:ℝ)*w) :
    HitGrowth B τ (w-1) T := by
  have hs (n) : 0 ≤ τ n := hz.symm.trans_le (ht.monotone (Nat.zero_le n))
  have eq (n : ℕ) (t) (h : t ∈ Icc (τ n) (τ (n+1))) :
      B t - B (τ n) = θ t - θ (τ n) - δ*(t-τ n) := by
    have he := Angle.endpoints (f := fun u => B u - (θ u - δ*u)) h.1 (by
      intro u hu
      have hu' : u ∈ Ici (0:ℝ) := (hs n).trans hu.1
      have hd := (hb u hu').fun_sub ((hθ u hu').fun_sub ((hasDerivAt_id' u).const_mul δ))
      simpa only [mul_one,sub_self] using hd)
    linarith
  have small (n : ℕ) (t) (h : t ≤ τ (n+1)) : δ*(t-τ n) ≤ 1 :=
    (mul_le_mul_of_nonneg_left ((sub_le_sub_right h _).trans (hg n)) hδ).trans hT
  refine ⟨fun t ht => (hb t ht).continuousAt.continuousWithinAt,h₀,hz,ht,sub_pos.mpr hw,hg,?_,?_⟩
  · intro n
    have hn := ht (Nat.lt_succ_self n)
    have hm : Icc (τ n) (τ (n+1)) ⊆ Ici 0 := fun _ h => (hs n).trans h.1
    have advance := phase_progress (M := 1) (a := τ n) (b := τ (n+1))
      (fun t h => hθ t (hm h)) (zero_lt_one.trans hw)
      (fun t h => hp t (hm h)) ![τ n,τ (n+1)]
      (by rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i; exact hn)
      (by
        intro i
        fin_cases i
        · exact ⟨left_mem_Icc.mpr hn.le,hh n⟩
        · exact ⟨right_mem_Icc.mpr hn.le,hh (n+1)⟩)
      rfl rfl
    rw [eq n _ (right_mem_Icc.mpr hn.le)]
    rw [Nat.cast_one,one_mul] at advance
    linarith [small n _ le_rfl]
  intro n t h
  have hm : Icc (τ n) t ⊆ Ici 0 := fun _ hi => (hs n).trans hi.1
  have hlow : θ (τ n) ≤ θ t := by
    apply neg_le_neg_iff.mp
    exact image_le_of_deriv_right_lt_deriv_boundary (a := τ n) (b := t)
      (f := fun u => -θ u) (f' := fun u => -g u) (B := fun _ => -θ (τ n)) (B' := fun _ => 0)
      (fun u hu => (hθ u (hm hu)).neg.continuousAt.continuousWithinAt)
      (fun u hu => (hθ u (hm (Ico_subset_Icc_self hu))).neg.hasDerivWithinAt)
      le_rfl (fun _ => hasDerivAt_const _ _) (fun u hu he => neg_neg_of_pos
        (hp u (hm (Ico_subset_Icc_self hu)) (by rw [neg_inj.mp he]; exact hh n)))
      (right_mem_Icc.mpr h.1)
  linarith [eq n t h,small n t h.2]

/-- The damping chosen in the paper gives the stated series with
exponent d−1 for every degree d greater than one. -/
theorem escape_of_hits {d : ℕ} (hd : 1 < d)
    (hθ : ∀ t ∈ Ici 0, HasDerivAt θ (g t) t)
    (hb : ∀ t ∈ Ici 0, HasDerivAt B (g t - 1/(1+T)) t) (h₀ : B 0 = 0)
    (hp : ∀ t ∈ Ici 0, (∃ j : ℤ, θ t = (j:ℝ)*(2*π)) → 0 < g t)
    (ht : StrictMono τ) (hz : τ 0 = 0) (hg : ∀ n, τ (n+1) - τ n ≤ T)
    (hh : ∀ n, ∃ j : ℤ, θ (τ n) = (j:ℝ)*(2*π)) :
    Tendsto B atTop atTop ∧
    IntegrableOn (fun t => exp ((1-d:ℝ) * B t)) (Ici 0) ∧
    ∃ L : ℝ, 0 < L ∧ L ≤ T * exp (d-1:ℝ) * ∑' j : ℕ, exp (-(d-1:ℝ)*(2*π-1))^j ∧
      Tendsto (fun u => ∫ t in (0:ℝ)..u, exp ((1-d:ℝ) * B t)) atTop (𝓝 L) ∧
      Tendsto (fun u => exp (B u)) atTop atTop := by
  have hT : 0 < T := (sub_pos.mpr (ht (Nat.lt_succ_self 0))).trans_le (hg 0)
  have hδ : 1/(1+T)*T ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  have h := HitGrowth.of_phase hθ hb h₀ (by linarith [pi_gt_three] : 1 < 2*π)
    (by positivity) hδ hp ht hz hg hh
  have hk : 0 < (d:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hd)
  simp only [show (1-d:ℝ) = -(d-1:ℝ) by ring]
  exact ⟨h.tendsto,(integrableOn_Ici_iff_integrableOn_Ioi).mpr (h.integrable hk),h.physical hk⟩

end Stability.Homogeneous
