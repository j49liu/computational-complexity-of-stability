import Stability.Section06.PeriodPlane

/-! # Separating the two crossing types of a coordinate

The sign of b at a zero of f selects the crossing type. On each
complementary region a side is constant. At a selected crossing the
two sides change with the sign of f. -/
noncomputable section
namespace Stability.Period.Routing
open Set Filter Topology Real
variable {ι : Type} [Fintype ι] {S : Set (Point ι)} {f b : Point ι → ℝ}

/-- A consistent choice of sides for the crossings with positive
marker. Only its behavior away from the crossing matters. -/
structure Side (S : Set (Point ι)) (f b : Point ι → ℝ) (s : Point ι → ℝ) : Prop where
  on : ∀ x ∈ S, f x = 0 → 0 < b x →
    ∃ u : ℝ, u ≠ 0 ∧ |u| = 1 ∧ ∀ᶠ w in 𝓝 x, s w * |f w| = u * f w
  off : ∀ x ∈ S, (f x ≠ 0 ∨ b x < 0) → |s x| = 1 ∧ ∀ᶠ w in 𝓝 x, s w = s x

def tint (r y : ℝ) := y * (1+y^2) / (y^2+r^2)

theorem tint_pos {y : ℝ} (hy : 0 < y) : 1 < tint 0 y := by
  unfold tint
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hy.le (sq_nonneg (y-1))]

theorem tint_neg {y : ℝ} (hy : y < 0) : tint 0 y < 0 :=
  div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hy (by positivity))
    (add_pos_of_pos_of_nonneg (sq_pos_of_neg hy) (by positivity))

def weight (r y : ℝ) := smoothTransition (tint r y) * smoothTransition (2-8*r^2)
def size (r y : ℝ) := weight r y * |r| + (1-weight r y)/2

theorem weight_nonneg (r y : ℝ) : 0 ≤ weight r y :=
  mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)

theorem weight_le (r y : ℝ) : weight r y ≤ 1 :=
  (mul_le_of_le_one_right (smoothTransition.nonneg _) (smoothTransition.le_one _)).trans
    (smoothTransition.le_one _)

theorem size_bound (r y : ℝ) : size r y ∈ Icc (0:ℝ) (1/2) := by
  have hn := weight_nonneg r y
  have hu := weight_le r y
  refine ⟨add_nonneg (mul_nonneg hn (abs_nonneg _)) (by linarith),?_⟩
  by_cases h : |r| ≤ 1/2
  · unfold size
    linarith [mul_le_mul_of_nonneg_left h hn]
  have he : 2-8*r^2 ≤ 0 := by nlinarith [sq_abs r,lt_of_not_ge h]
  simp [size,weight,smoothTransition.zero_of_nonpos he]

theorem size_pos {r : ℝ} (hr : r ≠ 0) (y : ℝ) : 0 < size r y := by
  rcases (weight_le r y).eq_or_lt with h|h
  · simpa [size,h] using abs_pos.mpr hr
  exact add_pos_of_nonneg_of_pos (mul_nonneg (weight_nonneg _ _) (abs_nonneg _)) (by linarith)

variable {x : Point ι}

theorem tint_smooth (hf : ContDiffAt ℝ 1 f x) (hb : ContDiffAt ℝ 1 b x)
    (hn : f x = 0 → b x ≠ 0) :
    ContDiffAt ℝ 1 (fun w => tint (f w) (b w)) x := by
  have hd : b x ^ 2 + f x ^ 2 ≠ 0 := by
    by_cases h : f x = 0
    · have := hn h; positivity
    positivity
  unfold tint
  fun_prop (disch := exact hd)

theorem select_on (hf : ContDiffAt ℝ 1 f x) (hb : ContDiffAt ℝ 1 b x)
    (hz : f x = 0) (hy : 0 < b x) :
    ∀ᶠ w in 𝓝 x, size (f w) (b w) = |f w| := by
  have hh := (tint_smooth hf hb (fun _ => hy.ne')).continuousAt
  have hp : ContinuousAt (fun w => 2-8*(f w)^2) x := by
    have := hf.continuousAt
    fun_prop
  filter_upwards [hh.eventually_const_lt (show 1 < tint (f x) (b x) by simpa [hz] using tint_pos hy),
    hp.eventually_const_lt (show 1 < 2-8*(f x)^2 by rw [hz]; norm_num)] with w hw hw'
  simp [size,weight,smoothTransition.one_of_one_le hw.le,smoothTransition.one_of_one_le hw'.le]

theorem select_off (hf : ContDiffAt ℝ 1 f x) (hb : ContDiffAt ℝ 1 b x)
    (hz : f x = 0) (hy : b x < 0) :
    ∀ᶠ w in 𝓝 x, size (f w) (b w) = 1/2 := by
  have hh := (tint_smooth hf hb (fun _ => hy.ne)).continuousAt
  filter_upwards [hh.eventually_lt_const (show tint (f x) (b x) < 0 by simpa [hz] using tint_neg hy)] with w hw
  simp [size,weight,smoothTransition.zero_of_nonpos hw.le]

theorem size_smooth (hf : ContDiffAt ℝ 1 f x) (hb : ContDiffAt ℝ 1 b x)
    (hz : f x ≠ 0) : ContDiffAt ℝ 1 (fun w => size (f w) (b w)) x := by
  have ht := smoothTransition.contDiffAt.comp x (tint_smooth hf hb (fun he => (hz he).elim))
  have ha : ContDiffAt ℝ 1 (fun w => |f w|) x := by
    rcases lt_or_gt_of_ne hz with h|h
    · apply hf.neg.congr_of_eventuallyEq
      filter_upwards [hf.continuousAt.eventually (gt_mem_nhds h)] with w hw
      exact abs_of_neg hw
    apply hf.congr_of_eventuallyEq
    filter_upwards [hf.continuousAt.eventually (lt_mem_nhds h)] with w hw
    exact abs_of_pos hw
  have he : ContDiffAt ℝ 1 (fun w => 2-8*(f w)^2) x := by fun_prop
  have hw := ht.mul (smoothTransition.contDiffAt.comp x he)
  exact (hw.mul ha).add ((contDiffAt_const.sub hw).div_const 2)

end Stability.Period.Routing
