import Stability.AppendixC.ReturnTest

/-! # Completeness of the finite return test

The minimum is taken on the entire closed ball. An inner-radius
deficit keeps the objective positive even at grid points just
inside the inner boundary of the annulus. A single mesh works for
all starting points and all tested times. -/
namespace Stability.Period
open Plane Euler Metric Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {f : Evolution E} {F : E → E} {g : Grid E} {p : Routines} {e j m : ℕ}

omit [NormedSpace ℝ E] in
private theorem uniform_gap (hl : ∀ x t, 0 ≤ t → f.live x t) (he : Excludes f j m) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : E, ‖x‖ ≤ (1:ℝ)/(j+1) → ∀ t ∈ Icc (1:ℝ) (m+1),
      ε ≤ max ((1:ℝ)/(m+1) - ‖x‖) ‖f.run x t-x‖ := by
  let S := closedBall (0:E) ((1:ℝ)/(j+1)) ×ˢ Icc (1:ℝ) (m+1)
  let b := fun y : E × ℝ => max ((1:ℝ)/(m+1)-‖y.1‖) ‖f.run y.1 y.2-y.1‖
  have hc : IsCompact S := (isCompact_closedBall _ _).prod isCompact_Icc
  have hn : S.Nonempty :=
    ⟨(0,1),mem_closedBall_self (by positivity),left_mem_Icc.mpr
      (le_add_of_nonneg_left (Nat.cast_nonneg _))⟩
  have hs : S ⊆ {y | f.live y.1 y.2} := by
    intro y hy
    exact hl _ _ (zero_le_one.trans hy.2.1)
  have hb : ContinuousOn b S :=
    (continuousOn_const.sub continuousOn_fst.norm).sup
      (((f.continuous.mono hs).sub continuousOn_fst).norm)
  obtain ⟨y,hy,hm⟩ := hc.exists_isMinOn hn hb
  refine ⟨b y,?_,fun x hx t ht => hm (show (x,t) ∈ S from
    ⟨mem_closedBall_zero_iff.mpr hx,ht⟩)⟩
  rcases lt_or_ge ‖y.1‖ ((1:ℝ)/(m+1)) with h|h
  · exact lt_max_of_lt_left (sub_pos.mpr h)
  have hne := he y.1 h (mem_closedBall_zero_iff.mp hy.1) y.2 hy.2
  exact lt_max_of_lt_right (norm_pos_iff.mpr (sub_ne_zero.mpr hne))

private theorem choose_mesh (M H : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, 0 < d ∧ 4*M ≤ d ∧ 4*B M H ≤ d ∧ (1:ℝ)/d < ε ∧
      ((B M H + M + 1:ℕ):ℝ)/d + (B M H:ℝ)/d < ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((((B M H + M + 1:ℕ):ℝ) + B M H) / ε)
  let d := n + 4*M + 4*B M H + 1
  have hd : 0 < d := by unfold d; omega
  have hnd : (n:ℝ) ≤ d := by exact_mod_cast (show n ≤ d by unfold d; omega)
  have he : ((B M H + M + 1:ℕ):ℝ) + B M H < ε * d := by
    rw [mul_comm,← div_lt_iff₀ hε]
    exact hn.trans_le hnd
  refine ⟨d,hd,by unfold d; omega,by unfold d; omega,?_,?_⟩
  · rw [div_lt_iff₀ (by positivity)]
    push_cast at he
    linarith [Nat.cast_nonneg (α := ℝ) (B M H),Nat.cast_nonneg (α := ℝ) M]
  rwa [← add_div,div_lt_iff₀ (by positivity)]

theorem complete (hr : Traces f F) (hv : Valid g p e F)
    (hl : ∀ x t, 0 ≤ t → f.live x t) (he : Excludes f j m) :
    Check g p e j m := by
  obtain ⟨ε,hε,hgap⟩ := uniform_gap hl he
  obtain ⟨R,hR⟩ := cylinder (isCompact_closedBall (0:E) ((1:ℝ)/(j+1)))
    (T := (m:ℝ)+1) (f := f) (fun x _ => hl _ _ (by positivity))
  obtain ⟨M,hM⟩ := hv.get (R+1)
  obtain ⟨d,hd,hm,hb,h₁,h₂⟩ := choose_mesh M (m+1) hε
  refine ⟨R,M,d,hM,hd,hm,hb,fun i hi => ?_⟩
  let a := g.net 1 (j+1) d i
  have hx : ‖g.pt a‖ ≤ (1:ℝ)/(j+1) := by
    simpa only [Nat.cast_add,Nat.cast_one] using g.inside 1 (j+1) d (by omega) hd i hi
  by_cases hsmall : ‖g.pt a‖ + (1:ℝ)/d < (1:ℝ)/(m+1)
  · exact Or.inl hsmall
  refine Or.inr (fun l hl' => ?_)
  have hL : d+l ≤ (m+1)*d := by rw [add_mul,one_mul]; omega
  let t : ℝ := ((d+l:ℕ):ℝ)*(1/d)
  have ht : t ∈ Icc (1:ℝ) (m+1) := by
    constructor
    · unfold t
      rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
      exact_mod_cast (show d ≤ d+l by omega)
    simpa only [t,Nat.cast_add,Nat.cast_one] using within hd hL
  have hsep : ε ≤ ‖f.run (g.pt a) t - g.pt a‖ := by
    rcases le_max_iff.mp (hgap _ hx t ht) with h|h
    · exfalso
      linarith
    exact h
  obtain ⟨k,hk,herr⟩ := make_trial hr hv hM hd hm hb hL (i := a)
    (fun y hy => hR _ (mem_closedBall_zero_iff.mpr hx) y ⟨hy.1,hy.2.trans ht.2⟩)
  refine ⟨k,hk,?_⟩
  have htri := dist_triangle (f.run (g.pt a) t) (g.pt k) (g.pt a)
  simp only [dist_eq_norm] at htri
  change ‖f.run (g.pt a) t - g.pt k‖ ≤ _ at herr
  change _ < ‖g.pt k - g.pt a‖
  linarith

end Stability.Period
