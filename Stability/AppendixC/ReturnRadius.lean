import Stability.AppendixC.ReturnTest

/-! Nonconstant returns of an autonomous flow. -/
namespace Stability.Period
open Plane Euler Set
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Evolution E} {F : E → E} {g : Grid E} {p : Routines} {e j m : ℕ}
open Filter Topology

def Free (F : E → E) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ¬ ∃ (γ : ℝ → E) (d : ℝ), ODE.Solves F (γ 0) γ ∧ 0 < d ∧
    (∃ u ∈ Ioo 0 d, γ u ≠ γ 0) ∧
    ∀ t, 0 ≤ t → γ (t+d) = γ t ∧ ‖γ t‖ < r

def Near (f : Evolution E) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x : E, x ≠ 0 → ‖x‖ < δ → ∀ d : ℝ, 0 < d → f.run x d ≠ x

omit [NormedSpace ℝ E] in
theorem multiple (hl : ∀ x t, 0 ≤ t → f.live x t) {x : E}
    {d : ℝ} (hd : 0 < d) (hret : f.run x d = x) :
    ∃ t : ℝ, 1 ≤ t ∧ f.run x t = x := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/d)
  refine ⟨n*d,((div_lt_iff₀ hd).mp hn).le,?_⟩
  clear hn
  induction n with
  | zero => simp [f.start]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,f.evolve _ _ _ (by positivity) hd.le
      (hl _ _ (by positivity)),ih,hret]

omit [NormedSpace ℝ E] in
theorem near_iff (hl : ∀ x t, 0 ≤ t → f.live x t) :
    Near f ↔ ∃ j, ∀ m, Excludes f j m := by
  constructor
  · rintro ⟨δ,hδ,h⟩
    obtain ⟨j,hj⟩ := exists_nat_one_div_lt hδ
    refine ⟨j,fun m x hx hx' t ht =>
      h x (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hx)) (hx'.trans_lt hj) t ?_⟩
    linarith [ht.1]
  rintro ⟨j,h⟩
  refine ⟨1/(j+1),by positivity,fun x hx hx' d hd hret => ?_⟩
  obtain ⟨t,ht,hxret⟩ := multiple hl hd hret
  obtain ⟨m,hm⟩ := exists_nat_gt (max (1 / ‖x‖) t)
  have hp := norm_pos_iff.mpr hx
  rw [max_lt_iff] at hm
  apply h m x _ hx'.le t ⟨ht,by linarith [hm.2]⟩ hxret
  rw [div_le_iff₀ (by positivity)]
  nlinarith [(div_lt_iff₀ hp).mp hm.1]

end Stability.Period
