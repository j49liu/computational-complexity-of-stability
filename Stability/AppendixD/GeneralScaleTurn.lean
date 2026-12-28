import Stability.AppendixD.GeneralScale

/-! # General estimates for partial and full turns

The pointwise logarithmic derivative suffices. An upper bound on the
squared radius converts its logarithmic variation into an absolute
variation with the same factor as in the freezing estimate. -/

noncomputable section
namespace Stability.Isolation.ClockTime.GeneralScale
open Real Set Passage
variable {m r : ℕ} {A w C s a b G : ℝ} {θ p x : ℝ → ℝ}

def ratio := 2*π/κ

theorem ratio_lower : 1 ≤ ratio := by
  rw [ratio,le_div_iff₀ κ_pos]
  linarith [κ_range.2,pi_gt_three]

theorem damping_turn (m : ℕ) (s : ℝ) (ht : θ b = θ a + 2*π) :
    damping m s*(θ b-θ a) = height m s * ratio := by
  have := κ_pos
  rw [ht,add_sub_cancel_left,damping,height,ratio]
  field_simp

theorem Ready.turn {S : Signal (densityBound m s w)}
    (h : Ready m r A w C s) (ha : 0 ≤ A) (z : Small m s w C)
    (hf : Bound S 1 (height m s) (remainder m s C))
    (hg : Bound S 2 (height m s * G) (remainder m s C))
    (hp : Phase θ p a b (noise m s) S.phase) (ht : θ b = θ a + 2*π)
    (hx : Radial θ p x a b (noise m s) (s^r) A (variation m r A w s) (damping m s) s S.radial) :
    Turn (height m s) (s^r) ratio s G (p a) (p b) (x a) (x b) := by
  have hs := z.step S z.unit hp ht (by simpa using hf) h.phase h.correction
  rw [mul_one] at hs
  exact hx.turn hp h.pos ratio_lower (damping_turn m s ht) hs (V_range _).1 (V_range _).2
    ((add_le_add_left (mul_le_mul_of_nonneg_left (hg.second ht _) ha) _).trans h.radial)

private theorem log_move (A d : ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hA : u ≤ A) (hd : log u - log v ≤ d) (hp : 0 ≤ d) :
    u - v ≤ A*d := by
  have he := add_one_le_exp (log v-log u)
  rw [exp_sub,exp_log hv,exp_log hu,le_div_iff₀ hu] at he
  linarith [mul_le_mul_of_nonneg_right hd hu.le,mul_le_mul_of_nonneg_right hA hp]

structure Motion (θ p x : ℝ → ℝ) (a b s A w : ℝ) (m r : ℕ)
    (K : Wave (densityBound m s w)) : Prop where
  pos : 0 < s
  cont : ContinuousOn (log ∘ x) (Icc a b)
  range : ∀ t ∈ Icc a b, 0 < x t ∧ x t ≤ A
  deriv : ∀ t ∈ Ioo a b, ∃ q d : ℝ, HasDerivAt θ q t ∧ 0 ≤ q ∧ |d| ≤ noise m s ∧
    HasDerivAt (log ∘ x) (s^r*(x t*K.value (θ t) (p t) - damping m s*((x t)^2+s)+d)*q) t

namespace Motion
variable {K : Wave (densityBound m s w)} (h : Motion θ p x a b s A w m r K)
include h

theorem part {t : ℝ} (ht : t ∈ Icc a b) : Motion θ p x a t s A w m r K :=
  ⟨h.pos,h.cont.mono (Icc_subset_Icc_right ht.2),fun _ hr => h.range _ (Icc_subset_Icc_right ht.2 hr),
    fun _ hr => h.deriv _ ⟨hr.1,hr.2.trans_le ht.2⟩⟩

theorem bound (z : Interval θ a b) :
    |log (x b)-log (x a)| ≤ drift m r A w s := by
  have hs := h.pos
  have hB := K.nonneg
  have hA := (h.range a (left_mem_Icc.mpr z.order)).1.trans_le
    (h.range a (left_mem_Icc.mpr z.order)).2
  have hL : 0 < damping m s := by unfold damping; positivity
  have hn : 0 < noise m s := by unfold noise; positivity
  unfold drift
  rw [mul_assoc]
  apply z.drift (y := log ∘ x) _ (by positivity)
  refine ⟨h.cont,fun t ht => ?_⟩
  obtain ⟨q,d,hq,hq',hd,hv⟩ := h.deriv t ht
  obtain ⟨hx,hx'⟩ := h.range t (Ioo_subset_Icc_self ht)
  refine ⟨q,_,hq,hv,?_⟩
  rw [abs_mul,abs_of_nonneg hq',abs_mul,abs_of_nonneg (pow_nonneg hs.le _)]
  apply mul_le_mul_of_nonneg_right _ hq'
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hs.le _)
  apply (abs_add_le _ _).trans
  apply add_le_add _ hd
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos hx,abs_of_pos (by positivity : 0 < damping m s * (x t ^ 2 + s))]
  exact add_le_add (mul_le_mul hx' (K.size _ _) (abs_nonneg _) hA.le)
    (mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ hx.le hx' 2) le_rfl) hL.le)

theorem radial (z : Interval θ a b) :
    Radial θ p x a b (noise m s) (s^r) A (variation m r A w s) (damping m s) s K := by
  have hs := h.pos
  obtain ⟨hx,hx'⟩ := h.range a (left_mem_Icc.mpr z.order)
  refine ⟨pow_pos hs _,pow_nonneg hs.le _,hx,h.cont,fun t ht =>
    (abs_of_pos (h.range t ht).1).trans_le (h.range t ht).2,fun t ht => ?_,h.deriv⟩
  obtain ⟨hy,hy'⟩ := h.range t ht
  have hh := (h.part ht).bound (z.part ht)
  have hn := (abs_nonneg _).trans hh
  obtain ⟨hl,hu⟩ := abs_le.mp hh
  rw [variation_eq,abs_le]
  exact ⟨by linarith [log_move A _ hx hy hx' (show log (x a)-log (x t) ≤ _ by linarith) hn],
    log_move A _ hy hx hy' hu hn⟩

end Motion
end Stability.Isolation.ClockTime.GeneralScale
