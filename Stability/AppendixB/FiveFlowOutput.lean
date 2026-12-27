import Stability.AppendixB.FiveFlow

/-! Exact initialAngle and output equation, including trajectories on the axes. -/
noncomputable section
namespace Stability.Five.Program
open Plane Complex Set Filter
open scoped ComplexConjugate

def initialAngle (p : PhaseSpace) (n : ℕ) := (n:ℝ)*arg p.1.1 - 2*arg p.1.2

def turn (a : ℝ) := exp ((a:ℂ)*I)

theorem turn_add (a b : ℝ) : turn (a+b) = turn a * turn b := by
  rw [turn,ofReal_add,add_mul,exp_add]; rfl

theorem turn_power (a : ℝ) (n : ℕ) : turn a ^ n = turn ((n:ℝ)*a) := by
  rw [turn,← Complex.exp_nat_mul,turn,ofReal_mul,ofReal_natCast,mul_assoc]

theorem conj_turn (a : ℝ) : conj (turn a) = turn (-a) := by
  simp [turn,← exp_conj]

theorem first_polar (z : ℂ) (t : ℝ) :
    first z t = (‖z‖:ℂ) * turn (‖z‖^2*t+arg z) := by
  rw [turn_add,mul_left_comm,show (‖z‖:ℂ)*turn (arg z) = z from norm_mul_exp_arg_mul_I z]
  rfl

theorem second_polar (w : ℂ) (t : ℝ) :
    second w t = ((‖w‖ / scale w t:ℝ):ℂ) * turn (t+arg w) := by
  rw [turn_add,ofReal_div,div_mul_eq_mul_div,mul_left_comm,
    show (‖w‖:ℂ)*turn (arg w) = w from norm_mul_exp_arg_mul_I w]
  rfl

theorem mode_polar (p : PhaseSpace) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (first p.1.1 t)^n * (conj (second p.1.2 t))^2 =
      ((‖p.1.1‖^n * g (‖p.1.2‖^2) t:ℝ):ℂ) *
        turn (ω ‖p.1.1‖ n*t + initialAngle p n) := by
  rw [first_polar,second_polar,map_mul,conj_ofReal,conj_turn,mul_pow,mul_pow,
    turn_power,turn_power,mul_mul_mul_comm,← turn_add]
  congr 1
  · rw [← second_sq p.1.2 ht,second_norm _ ht]
    push_cast
    rfl
  · congr 1
    unfold ω initialAngle
    push_cast
    ring

theorem mode_value (p : PhaseSpace) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ((first p.1.1 t)^n * (conj (second p.1.2 t))^2).re =
      ‖p.1.1‖^n * g (‖p.1.2‖^2) t * Real.cos (ω ‖p.1.1‖ n*t + initialAngle p n) := by
  rw [mode_polar p ht n]
  rw [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]; simp [turn,exp_re]

variable {k e : ℕ} {t : ℝ} {p : PhaseSpace} {γ : ℝ → PhaseSpace}

theorem output_eq (h : ODE.Solves (field k e) p γ) (ht : 0 ≤ t) :
    output k e (γ t).1.1 (γ t).1.2 (γ t).2 =
      g (‖p.1.2‖^2) t * ∑' n : ℕ, amplitude k e n * ‖p.1.1‖^n *
        Real.cos (ω ‖p.1.1‖ n*t + initialAngle p n) * Real.cos ((row n:ℝ)*(γ t).2) := by
  rw [pair_eq h ht,output,← tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [pair,mode_value p ht n]
  ring

theorem scalar_deriv (h : ODE.Solves (field k e) p γ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => (γ s).2)
      (output k e (γ t).1.1 (γ t).1.2 (γ t).2) (Ici 0) t :=
  (ContinuousLinearMap.snd ℝ (ℂ × ℂ) ℝ).hasFDerivAt.comp_hasDerivWithinAt t (h.2 t ht)

theorem output_deriv (h : ODE.Solves (field k e) p γ) :
    ∀ t > 0, HasDerivAt (fun s => (γ s).2)
      (g (‖p.1.2‖^2) t * ∑' n : ℕ, amplitude k e n * ‖p.1.1‖^n *
        Real.cos (ω ‖p.1.1‖ n*t + initialAngle p n) * Real.cos ((row n:ℝ)*(γ t).2)) t := by
  intro t ht
  rw [← output_eq h ht.le]
  exact (scalar_deriv h ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem wave_deriv (h : ODE.Solves (field k e) p γ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => (γ s).2) (∑' n : ℕ,
      amplitude k e n * ‖p.1.1‖^n * wave (‖p.1.2‖^2) (row n)
        (ω ‖p.1.1‖ n) (initialAngle p n) (fun s => (γ s).2) t) (Ici 0) t := by
  have hs := scalar_deriv h ht
  rw [output_eq h ht,← tsum_mul_left] at hs
  convert! hs using 1
  apply tsum_congr
  intro n
  unfold wave amp
  ring

theorem phase_real {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (y : ℝ) (n : ℕ) :
    initialAngle ((a,b),y) n = 0 := by
  simp [initialAngle,arg_ofReal_of_nonneg ha,arg_ofReal_of_nonneg hb]

theorem output_axis (k e : ℕ) {z w : ℂ} (y : ℝ) (h : z = 0 ∨ w = 0) :
    output k e z w y = 0 := by
  unfold output
  refine Eq.trans (tsum_congr ?_) (show (∑' _ : ℕ, (0:ℝ)) = 0 by simp)
  intro n
  rcases h with rfl|rfl
  · cases n with
    | zero => simp [amplitude,active]
    | succ n => simp
  · simp

theorem constant_axis (h : ODE.Solves (field k e) p γ)
    (hzero : ‖p.1.1‖ * ‖p.1.2‖^2 = 0) (ht : 0 ≤ t) :
    (γ t).2 = p.2 := by
  have hd : ∀ s ∈ Icc (0:ℝ) t, HasDerivWithinAt (fun s => (γ s).2) 0 (Icc 0 t) s := by
    intro s hs
    have he : (γ s).1.1 = 0 ∨ (γ s).1.2 = 0 := by
      rcases mul_eq_zero.mp hzero with h₁|h₂
      · exact Or.inl (norm_eq_zero.mp ((radius h hs.1).trans h₁))
      · have hw := sq_eq_zero_iff.mp h₂
        exact Or.inr (norm_eq_zero.mp (le_antisymm ((radius_le h hs.1).trans hw.le)
          (norm_nonneg _)))
    have hv := scalar_deriv h hs.1
    rw [output_axis k e _ he] at hv
    exact hv.mono Icc_subset_Ici_self
  have hh := norm_image_sub_le_of_norm_deriv_le_segment' hd
    (C := (0:ℝ)) (fun _ _ => by simp) t (right_mem_Icc.mpr ht)
  simpa [h.1,sub_eq_zero] using hh

end Stability.Five.Program
