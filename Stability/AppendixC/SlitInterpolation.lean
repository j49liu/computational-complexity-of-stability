import Stability.AppendixC.SlitStages
import Stability.AppendixC.SlitCoefficient

/-! # Rational interpolation of an arbitrary unbounded set of nonzero rows

The diagonal sequence of the stabilized coefficient array has the required
Laurent values. Domination by an exponential series permits passage to the
limit. The argument here gives existence, without a computability assertion. -/
noncomputable section
namespace Stability.Slit.Interpolation
open Filter Topology Finset

def cap (m : ℕ) : ℚ := 1 / (3 * m.factorial)

theorem cap_pos (m : ℕ) : 0 < cap m := by
  have hm : (0:ℚ) < m.factorial := by exact_mod_cast Nat.factorial_pos _
  unfold cap
  positivity

theorem cap_le (m : ℕ) : cap m ≤ 1 := by
  have hm : (1:ℚ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos _
  unfold cap
  exact div_le_self (by norm_num) (by linarith)

theorem interpolate {A : Set ℕ} (hA : ∀ N, ∃ j ≥ N, j ∈ A) (k : ℕ) :
    ∃ a : ℕ → ℚ, (∀ m, |a m| ≤ cap m) ∧ (∀ m ≤ k, a m = 0) ∧
      ∀ j : ℕ, 0 < j → (laurent j (1/(1+j)) (fun m => (a m : ℂ)) ≠ 0 ↔ j ∈ A) := by
  obtain ⟨P,hP,hstab,hrow⟩ := stages hA cap_pos k
  let a (m : ℕ) := P m m
  refine ⟨a,fun m => (hP m).1 m,fun m hm => (hP m).2.1 m hm,?_⟩
  intro j hj
  let q : ℝ := 1/(1+j)
  let w (m : ℕ) := weight (strength q) m
  let f (n m : ℕ) := w m * (P n (j+m) : ℂ)
  let g (m : ℕ) := w m * (a (j+m) : ℂ)
  have ht : Tendsto (fun n => ∑' m, f n m) atTop (𝓝 (∑' m, g m)) := by
    refine tendsto_tsum_of_dominated_convergence (exp_sum (strength q)).summable.norm ?_ ?_
    · intro m
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (j+m)] with n hn
      simp [g,f,a,hstab _ _ hn]
    refine .of_forall ?_
    intro n m
    have hb : |(P n (j+m) : ℝ)| ≤ 1 := by
      exact_mod_cast ((hP n).1 (j+m)).trans (cap_le _)
    unfold f
    rw [norm_mul,Complex.norm_ratCast]
    exact mul_le_of_le_one_right (norm_nonneg _) hb
  have he : (∑' m, g m) = (row j (P j) : ℂ) := by
    apply tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds
    filter_upwards [eventually_ge_atTop j] with n hn
    exact (laurent_row j (P n)).trans (by rw [hrow j n hj hn])
  change (∑' m, g m) ≠ 0 ↔ _
  rw [he,Rat.cast_ne_zero]
  exact ⟨fun h => by_contra fun h' => h ((hP j).2.2.1 j hj h'),
    fun h => (hP j).2.2.2 j hj le_rfl h⟩

end Stability.Slit.Interpolation

