import Stability.AppendixD.GeneralBounds
import Stability.AppendixD.Physical.Interface

/-! # Pointwise barriers on a bounded range of the reciprocal parameter

When s is nonzero and its reciprocal is bounded, the negative
constant and quadratic terms dominate at the two ends of the
radius range. On the cone s = 0 the radius is constant. -/

noncomputable section
namespace Stability.Isolation.ClockTime.GeneralScale
open Plane LocalFlow Physical Stability.Isolation.Geometry

theorem barriers (M : ℕ) {w : ℝ} (hw : 0 < w) (H : ℝ) :
    ∃ l u : ℝ, 0 < l ∧ ∀ p x : ℝ, 0 < p → p⁻¹ ≤ H → 0 ≤ x → x ≤ l ∨ u ≤ x →
      w*x ≤ p^M * (x^2+p) := by
  let a := (max H 1)⁻¹
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a^M*a/w,w/a^M,by positivity,fun p x hp he hx hr => ?_⟩
  have hs : a ≤ p := inv_le_comm₀ (by positivity) hp |>.mpr (he.trans (le_max_left _ _))
  have hl := pow_le_pow_left₀ ha.le hs M
  rcases hr with hl'|hu
  · exact ((le_div_iff₀' hw).mp hl').trans
      (mul_le_mul hl (hs.trans (le_add_of_nonneg_left (sq_nonneg _))) ha.le (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_right
    ((div_le_iff₀' (pow_pos ha _)).mp hu) hx)
  rw [mul_assoc,← sq]
  exact mul_le_mul hl (le_add_of_nonneg_right hp.le) (sq_nonneg _) (by positivity)

variable {m : Model} {b M r : ℕ} {w : ℝ}

def Dominated (m : Model) (b M r : ℕ) (w : ℝ) : Prop :=
  ∀ x, 0 < s m.c x → s m.c x < m.c →
    m.U x ≤ m.D x*s m.c x^r *
      (s m.c x^b*w*X x - s m.c x^(b+M)*(X x^2+s m.c x))

theorem dominant_sign (d : Data m) (h : Dominated m b M r w) (x : State)
    (he : 0 < s m.c x → w*X x ≤ s m.c x^M * (X x^2+s m.c x)) : m.A x ≤ 0 := by
  have hs : 0 ≤ s m.c x := mul_nonneg d.regular.pos.le (sq_nonneg _)
  have hu : m.U x ≤ 0 := by
    by_cases h0 : s m.c x = 0
    · exact (d.regular.cone x h0).le
    by_cases ha : Z x = 0 ∨ W x = 0
    · exact (d.regular.axes x ha).2.1.le
    push Not at ha
    have hp := hs.lt_of_ne (Ne.symm h0)
    have hi := s_lt d.regular.pos ((Z_nonneg x).lt_of_ne ha.1.symm)
      ((W_nonneg x).lt_of_ne ha.2.symm)
    have hd : 0 < m.D x := by
      have hh := d.posB x hp hi
      rw [Model.B] at hh
      exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right zero_lt_two).mp hh)
        (pow_nonneg (X_nonneg x) _)
    apply (h x hp hi).trans
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    rw [pow_add,mul_assoc,mul_assoc]
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left (he hp) (by positivity))
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (X_nonneg x) _)
      (sub_nonpos.mpr (hu.trans (pow_nonneg hs m.q)))) (by norm_num)

theorem compact (d : Data m) (hw : 0 < w) (h : Dominated m b M r w) :
    ∀ H : ℝ, ∃ l u : ℝ, 0 < l ∧ ∀ x, (s m.c x)⁻¹ ≤ H →
      ∀ t, 0 < t → Live m.field x t →
        X (run m.field x t) ≤ l ∨ u ≤ X (run m.field x t) →
        ∃ v : ℝ, HasDerivAt (X ∘ run m.field x) v t ∧ v ≤ 0 := by
  intro H
  obtain ⟨l,u,hl,he⟩ := barriers M hw H
  refine ⟨l,u,hl,fun x hx t ht hv hr => ?_⟩
  have hs : (s m.c (run m.field x t))⁻¹ ≤ H := by rwa [d.parameter ht.le hv]
  have ha := dominant_sign d h (run m.field x t) fun hp =>
    he _ _ hp hs (X_nonneg _) hr
  have hz := solves_lip d.lip hv
  have hd := X_deriv (A := m.A (run m.field x t)) (B := m.B (run m.field x t))
    (C := m.C (run m.field x t)) hz
  exact ⟨_,hd,mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) ha) (X_nonneg _)⟩

end Stability.Isolation.ClockTime.GeneralScale
