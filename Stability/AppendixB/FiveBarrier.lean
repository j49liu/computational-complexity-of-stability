import Stability.Section03.Pulses

/-!
# The cosine barrier in the proof of Theorem B.2

The retained term may be switched off during the interval. Only its
sign up to that cutoff matters. No monotonicity of the solution is assumed.
-/

namespace Stability.Five
open Set Filter Topology Real

variable {y G : ℝ → ℝ} {j A E : ℝ}

theorem slab (hj : 0 < j) (A z : ℝ) :
    ∃ L : ℝ, z < L ∧ L + π/j ≤ z + 3*π/j ∧
      ∀ x ∈ Icc L (L+π/j), A * cos (j*x) ≤ 0 := by
  have hπ := pi_pos
  let s := if A ≤ 0 then 0 else π
  let a := (j*z + π/2 - s)/(2*π)
  let k : ℤ := ⌊a⌋ + 1
  have h₁ : j*z + π/2 - s < k * (2*π) := by
    apply (div_lt_iff₀ (by positivity : 0 < 2*π)).mp
    simpa only [k,Int.cast_add,Int.cast_one] using Int.lt_floor_add_one a
  have h₂ : (k:ℝ) * (2*π) ≤ j*z + π/2 - s + 2*π := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2*π)).mp (Int.floor_le a)
    simp only [k,Int.cast_add,Int.cast_one]
    linarith
  let L := (k * (2*π) + s - π/2)/j
  have hL : L*j = (k:ℝ) * (2*π) + s - π/2 := div_mul_cancel₀ _ hj.ne'
  have he := div_mul_cancel₀ π hj.ne'
  refine ⟨L,(mul_lt_mul_iff_left₀ hj).mp ?_,(mul_le_mul_iff_left₀ hj).mp ?_,?_⟩
  · linarith
  · rw [add_mul,add_mul,div_mul_cancel₀ (3*π) hj.ne']
    linarith
  rintro x ⟨hx,hy⟩
  have hl := mul_le_mul_of_nonneg_right hx hj.le
  have hu := mul_le_mul_of_nonneg_right hy hj.le
  let t := j*x - (k * (2*π) + s)
  have hc : 0 ≤ cos t := cos_nonneg_of_neg_pi_div_two_le_of_le
    (by unfold t; linarith) (by unfold t; linarith)
  rw [show j*x = t + s + k*(2*π) by unfold t; ring,cos_add_int_mul_two_pi]
  by_cases ha : A ≤ 0
  · simpa [s,ha] using mul_nonpos_of_nonpos_of_nonneg ha hc
  · simpa [s,ha,cos_add_pi] using mul_nonpos_of_nonneg_of_nonpos
      (le_of_not_ge ha) (neg_nonpos.mpr hc)

def IntervalEstimate (y G : ℝ → ℝ) (j A E : ℝ) : Prop :=
  ∀ a b, 0 ≤ a → a < b → ∃ c ∈ Icc a b,
    |y b - y a - A * ∫ t in a..c, G t * cos (j*y t)| ≤ E

theorem IntervalEstimate.upper (h : IntervalEstimate y G j A E)
    (hy : ContinuousOn y (Ici 0)) (hg : ∀ t, 0 ≤ t → 0 ≤ G t)
    (hj : 0 < j) (he : E < π/j) {T : ℝ} (ht : 0 ≤ T) :
    y T - y 0 < 3*π/j := by
  by_contra! hh
  obtain ⟨L,hL,hR,hs⟩ := slab hj A (y 0)
  let x := fun t => y t - L + π/j
  have hc : ContinuousOn x (Icc 0 T) :=
    ((hy.mono Icc_subset_Ici_self).sub continuousOn_const).add continuousOn_const
  have hp : 0 < π/j := by positivity
  obtain ⟨a,b,ha,hab,_,ha',hb',hm⟩ := Pulses.last_passage ht hp hc
    (by unfold x; linarith) (by unfold x; linarith)
  unfold x at ha' hb'
  have ht' : a < b := lt_of_le_of_ne hab fun h' => by subst b; linarith
  obtain ⟨c,⟨hac,hcb⟩,hc'⟩ := h a b ha ht'
  have hn : 0 ≤ ∫ t in a..c, -(A * (G t * cos (j*y t))) := by
    apply intervalIntegral.integral_nonneg hac
    intro t htc
    obtain ⟨u,v⟩ := hm (show t ∈ Icc a b from ⟨htc.1,htc.2.trans hcb⟩)
    unfold x at u v
    rw [neg_nonneg,mul_left_comm]
    exact mul_nonpos_of_nonneg_of_nonpos (hg t (ha.trans htc.1)) (hs _ ⟨by linarith,by linarith⟩)
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_const_mul] at hn
  linarith [(abs_le.mp hc').2]

theorem IntervalEstimate.barrier (h : IntervalEstimate y G j A E)
    (hy : ContinuousOn y (Ici 0)) (hg : ∀ t, 0 ≤ t → 0 ≤ G t)
    (hj : 0 < j) (he : E < π/j) {T : ℝ} (ht : 0 ≤ T) :
    |y T - y 0| < 3*π/j := by
  have hn : IntervalEstimate (fun t => -y t) G j (-A) E := by
    intro a b ha hb
    obtain ⟨c,hc,h'⟩ := h _ _ ha hb
    refine ⟨c,hc,?_⟩
    simp only [mul_neg,cos_neg]
    rw [← abs_neg]
    convert h' using 2
    ring
  exact abs_lt.mpr ⟨by linarith [hn.upper hy.neg hg hj he ht],h.upper hy hg hj he ht⟩

theorem IntervalEstimate.inactive (h : IntervalEstimate y G j 0 E)
    (he : 0 ≤ E) {T : ℝ} (ht : 0 ≤ T) : |y T - y 0| ≤ E := by
  rcases ht.eq_or_lt with rfl | ht
  · simpa
  obtain ⟨_,_,hh⟩ := h 0 _ le_rfl ht
  simpa using hh

end Stability.Five
