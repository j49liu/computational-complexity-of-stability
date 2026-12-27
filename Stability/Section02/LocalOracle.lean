import Stability.Section02.LocalBounds

/-! # Uniform Euler routines on local names

The scale in the Lipschitz bound compensates for the chart map. The
Euler update itself takes place in the original coordinates. -/
noncomputable section
namespace Stability.LocalTaylor
open Plane Pad Power Euler
variable {n e d i : ℕ} {A : Multi n → Space n} {F : Space n → Space n}
    {p : Program n} {V : Args → ℕ}

def oracle (p : Program n) (hv : Primrec V) : Net.Oracle where
  bound e _ M := ∃ m : ℕ, cap (unitProgram p) e 0 m ∧ m * factor e = M
  value e d i j := Power.sample (unitProgram p) V e d (chartIndex n e i) j
  bound_re := by
    apply enum_exists
    have hp := Primrec.fst (α := ℕ × ℕ × ℕ) (β := ℕ)
    have he := Primrec.fst.comp hp
    have hm := Primrec.snd.comp (Primrec.snd.comp hp)
    have hc := pre (cap_re (unitProgram p)) (he.pair ((Primrec.const 0).pair .snd))
    exact both hc (Primrec.eq.comp (Primrec.nat_mul.comp .snd
      (factor_pr.comp he)) hm).computablePred.to_re
  value_re := by
    have he := Primrec.fst (α := ℕ) (β := ℕ × ℕ × ℕ)
    have hi := (chartIndex_pr n).comp he (Primrec.fst.comp (Primrec.snd.comp .snd))
    have h := pre (sample_re (unitProgram p) hv)
      (he.pair ((Primrec.fst.comp .snd).pair (hi.pair
        (Primrec.snd.comp (Primrec.snd.comp .snd)))))
    exact h

theorem chart_le (e : ℕ) (x : Space n) : ‖chart e x‖ ≤ 1 := clip_le _

theorem Name.bound (h : Name p e A F) {m : ℕ} (hm : cap (unitProgram p) e 0 m) (R : ℕ) :
    Bounds (extension e F) R (m * factor e) := by
  have hb := h.unit.cap.2 _ hm
  have hc (x : Space n) : ‖chart e x‖ ≤ ((0:ℕ):ℝ)+1 := by simpa using chart_le e x
  constructor
  · intro x _
    refine (hb.speed _ (hc x)).trans ?_
    exact_mod_cast Nat.le_mul_of_pos_right m (factor_pos e)
  intro x y _ _
  refine (hb.lip _ _ (hc x) (hc y)).trans ?_
  rw [Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (chart_lip e x y) (by positivity)

theorem Name.lipschitz (h : Name p e A F) : ∃ L, LipschitzWith L (extension e F) := by
  obtain ⟨m,hm⟩ := h.unit.cap.1
  refine ⟨↑(m * factor e),lipschitzWith_iff_norm_sub_le.mpr ?_⟩
  intro x y
  obtain ⟨R,hR⟩ := exists_nat_gt (max ‖x‖ ‖y‖)
  rw [NNReal.coe_natCast]
  exact (h.bound hm R).lip _ _ (by linarith [le_max_left ‖x‖ ‖y‖])
    (by linarith [le_max_right ‖x‖ ‖y‖])

theorem Name.sample (h : Name p e A F)
    (he : ∀ q, point n (V q) = total n q) (hd : 0 < d) (i : ℕ) :
    (∃ j, Power.sample (unitProgram p) V e d (chartIndex n e i) j) ∧
      ∀ j, Power.sample (unitProgram p) V e d (chartIndex n e i) j →
        ‖point n j - extension e F (point n i)‖ ≤ (1:ℝ)/d := by
  have hi : ‖point n (chartIndex n e i)‖ ≤ 1 := by rw [chart_point]; exact chart_le _ _
  simpa only [chart_point,extension,Function.comp_apply] using h.unit.sample he hd hi

theorem Name.valid (h : Name p e A F) (hv : Primrec V)
    (he : ∀ q, point n (V q) = total n q) :
    Valid (grid n) (Cube.routines (n+2) (oracle p hv)) e (extension e F) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro R
    obtain ⟨m,hm⟩ := h.unit.cap.1
    exact ⟨_,m,hm,rfl⟩
  · rintro R _ ⟨m,hm,rfl⟩
    exact h.bound hm R
  · intro d hd i
    obtain ⟨k,hk⟩ := (h.sample he hd i).1
    exact ⟨_,k,hk,rfl⟩
  rintro d hd i _ ⟨k,hk,rfl⟩
  change ‖point n (Cube.update (n+2) d i k) -
    (point n i + ((1:ℝ)/d) • extension e F (point n i))‖ ≤ _
  rw [update_point,add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_of_nonneg
    (by positivity),sq]
  exact mul_le_mul_of_nonneg_left ((h.sample he hd i).2 k hk) (by positivity)

theorem routines (p : Program n) :
    ∃ r : Routines, ∀ e A F, Name p e A F → Valid (grid n) r e (extension e F) := by
  obtain ⟨V,hv,he⟩ := prefix_eval n
  exact ⟨_,fun _ _ _ h => h.valid hv he⟩

end Stability.LocalTaylor
