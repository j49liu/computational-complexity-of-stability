import Stability.AppendixC.ReturnTest

/-! Rounding a hypothetical return upwards leaves at most one Euler
step after the exact return, starting at the initial state itself. -/
namespace Stability.Period
open Plane Euler Set
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {f : Evolution E} {F : E → E} {g : Grid E} {p : Routines} {e j m : ℕ}

theorem round_up {t : ℝ} (ht : t ∈ Icc (1:ℝ) (m+1)) {d : ℕ} (hd : 0 < d) :
    ∃ l : ℕ, l < m*d+1 ∧ ((d+l:ℕ):ℝ)*(1/d)-t ∈ Icc (0:ℝ) (1/d) := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have hn : 0 ≤ (t-1)*d := mul_nonneg (sub_nonneg.mpr ht.1) hp.le
  refine ⟨⌈(t-1)*d⌉₊,Nat.lt_succ_of_le (Nat.ceil_le.mpr ?_),?_⟩
  · push_cast
    exact mul_le_mul_of_nonneg_right (by linarith [ht.2]) hp.le
  rw [Nat.cast_add,← mul_div_assoc,mul_one]
  constructor
  · rw [sub_nonneg,le_div_iff₀ hp]
    linarith [Nat.le_ceil ((t-1)*d)]
  rw [sub_le_iff_le_add,← sub_le_iff_le_add',← sub_div,div_le_iff₀ hp]
  linarith [Nat.ceil_lt_add_one hn]

theorem sound (hr : Traces f F) (hv : Valid g p e F)
    (hc : Check g p e j m) : Excludes f j m := by
  obtain ⟨R,M,d,hb,hd,hm,he,h⟩ := hc
  intro x hx hx' t ht hret
  obtain ⟨i,hi,hi'⟩ := g.cover 1 (j+1) d (by omega) hd x (by simpa using hx')
  let a := g.net 1 (j+1) d i
  rcases h i hi with hh|hh
  · have hle := norm_le_norm_sub_add x (g.pt a)
    dsimp [a] at hle
    linarith
  obtain ⟨l,hl,hl'⟩ := round_up ht hd
  obtain ⟨k,hk,hgap⟩ := hh l hl
  have hL : d+l ≤ (m+1)*d := by rw [add_mul,one_mul]; omega
  obtain ⟨hlive,herr⟩ := check_trial hr hv hb hd hm he hL hi' hk
  let u := ((d+l:ℕ):ℝ)*(1/d)-t
  have h₀ : ‖x‖ ≤ ((R+1:ℕ):ℝ)+1/4 := by
    have h1 : (1:ℝ)/(j+1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    push_cast
    linarith
  have hv' := (segment hr (hv.bounds _ _ hb) (small_mesh hd hm he) h₀).2 u hl'
  have hf : f.run x (((d+l:ℕ):ℝ)*(1/d)) = f.run x u := by
    have heq : ((d+l:ℕ):ℝ)*(1/d) = t+u := by unfold u; ring
    rw [heq] at hlive ⊢
    rw [f.evolve _ _ _ (by linarith [ht.1]) hl'.1 hlive,hret]
  rw [hf,norm_sub_rev] at herr
  have hstep := hv'.trans (mul_le_mul_of_nonneg_left hl'.2 (Nat.cast_nonneg M))
  rw [← mul_div_assoc,mul_one] at hstep
  have tri (a b c : E) : ‖a-c‖ ≤ ‖a-b‖+‖b-c‖ := by
    simpa [dist_eq_norm] using dist_triangle a b c
  have hdist := (tri (g.pt k) (f.run x u) (g.pt a)).trans
    (add_le_add herr ((tri (f.run x u) x (g.pt a)).trans (add_le_add hstep hi')))
  apply hgap.not_ge
  simpa only [Nat.cast_add,Nat.cast_one,add_div,add_assoc] using hdist

end Stability.Period
