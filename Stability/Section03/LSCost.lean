import Stability.Section03.LSJoin

/-! Uniform choice of the pulse concentration exponent. -/
noncomputable section
namespace Stability.Pulses.Word
open Filter Topology Stability.Pulses.Lie Real Set

def cost (n K L N : ℕ) (A T : ℝ) :=
  (4+exp 1+T^L)*(((T^N)⁻¹+n*(A/T^N*T^K))*c + A/T^N*T^K)

def loss (n K L : ℕ) (A T : ℝ) :=
  n*(4+exp 1+T^L)^n * ((4+exp 1+T^L)*((1+n*(A*T^K))*c+A*T^K))

theorem PolyBound.power {f : Law} (h : PolyBound f) (n : ℕ) : PolyBound (f^n) := by
  induction n with
  | zero => rw [pow_zero]; exact PolyBound.const 1
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem loss_bound (n K L : ℕ) (A : ℝ) :
    ∃ d : ℕ, ∀ᶠ T : ℝ in atTop, loss n K L A T ≤ T^d := by
  have hT (k : ℕ) : PolyBound (fun p _ => p.T^k) :=
    ⟨k,Eventually.of_forall fun z => (abs_of_nonneg (pow_nonneg z.1.pos.le k)).le⟩
  have h₀ := PolyBound.const (n:ℝ)
  have h₁ := (PolyBound.const (4+exp 1)).add (hT L)
  have h₂ := (PolyBound.const A).mul (hT K)
  have h₃ := (PolyBound.const 1).add (h₀.mul h₂)
  have h₄ := (h₀.mul (h₁.power n)).mul (h₁.mul ((h₃.mul (PolyBound.const c)).add h₂))
  obtain ⟨d,m,hm⟩ := h₄
  refine ⟨d,?_⟩
  filter_upwards [eventually_ge_atTop ((m:ℝ)+2)] with T h
  have hp : 0 < T := by linarith
  let p : Input := ⟨0,⟨T,hp⟩,0⟩
  have hz : Zone m (p,0) := by
    refine ⟨h,?_,?_,?_⟩
    · simpa [p,Input.T] using hp.le
    · simpa [p,Input.T] using hp.le
    · simp only [p,Input.T,abs_zero]; positivity
  exact (le_abs_self _).trans (hm _ hz)

theorem choose_concentration (n K L J : ℕ) (A : ℝ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ᶠ T : ℝ in atTop,
      n * (4+exp 1+T^L)^n * cost n K L N A T ≤ (T^J)⁻¹ := by
  obtain ⟨d,hd⟩ := loss_bound n K L A
  refine ⟨d+J+2,by omega,?_⟩
  filter_upwards [hd,eventually_ge_atTop (1:ℝ)] with T h ht
  have hp : 0 < T := zero_lt_one.trans_le ht
  calc
    _ = loss n K L A T / T^(d+J+2) := by
      unfold loss cost
      simp only [div_eq_mul_inv]
      ring
    _ ≤ T^d/T^(d+J+2) := div_le_div_of_nonneg_right h (by positivity)
    _ ≤ (T^J)⁻¹ := by
      rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
      exact pow_le_pow_right₀ ht (by omega)

end Stability.Pulses.Word
