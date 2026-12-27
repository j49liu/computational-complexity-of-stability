import Plane.Cofinite
import Plane.Orbit

/-! Squared radii at completed epochs. The marks need not start on an
authentic tape. Only the tail, once the checked integer has stabilized,
must give a run of a single machine. -/
noncomputable section
namespace Stability.Radial
open Plane Rates.Universal Filter Topology

/-- q n is the selected squared radius for the validated length C(e,n).
The factors a and b allow error at a mark. M bounds the growth of the
squared radius between consecutive marks. -/
structure Scales where
  q : ℕ → ℝ
  a : ℝ
  b : ℝ
  M : ℝ
  pos : ∀ n, 0 < q n
  small : Tendsto q atTop (𝓝 0)
  lower : 0 < a
  upper : 0 < b
  gain : 0 < M
  decreasing : Antitone q
  gap : ∀ i j, i < j → M * (b * q j) < a * q i

variable (S : Scales)

def Mark (i : ℕ) (s : ℝ) := S.a * S.q i ≤ s ∧ s ≤ S.b * S.q i

theorem ordered {i j : ℕ} {s t : ℝ} (hi : Mark S i s) (hj : Mark S j t)
    (h : t ≤ S.M * s) : i ≤ j := by
  by_contra! hlt
  exact (S.gap _ _ hlt).not_ge
    (hj.1.trans (h.trans (mul_le_mul_of_nonneg_left hi.2 S.gain.le)))

/-- An infinite sequence of marks above a positive floor has a constant tail. -/
theorem constant_tail {f : ℕ → ℕ} {s : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hm : ∀ i, Mark S (f i) (s i)) (hl : ∀ i, c ≤ s i)
    (hg : ∀ i, s (i+1) ≤ S.M * s i) :
    ∃ n, ∀ᶠ i in atTop, f i = n := by
  have hmono : Monotone f := monotone_nat_of_le_succ fun i =>
    ordered S (hm i) (hm (i+1)) (hg i)
  have ht : Tendsto (fun i => S.b * S.q i) atTop (𝓝 0) := by
    simpa using S.small.const_mul S.b
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hc))
  have hfin : (Set.range f).Finite := (Set.finite_Iio N).subset (by
    rintro _ ⟨i,rfl⟩
    exact lt_of_not_ge fun hi => (hN _ hi).not_ge ((hl i).trans (hm i).2))
  obtain ⟨_,⟨i,rfl⟩,hmax⟩ := hfin.exists_maximalFor id _ (Set.range_nonempty f)
  exact ⟨f i,eventually_atTop.mpr ⟨i,fun j hj =>
    le_antisymm (hmax (Set.mem_range_self j) (hmono hj)) (hmono hj)⟩⟩

/-- A finite segment either has no complete marks, or has two end
pieces and a chain of successive marks. A single mark is allowed. -/
def Segment (H : ℝ) (x y : ℝ) :=
  y ≤ H * x ∨ ∃ (s : ℕ → ℝ) (f : ℕ → ℕ) (m : ℕ),
    s 0 ≤ H * x ∧ y ≤ H * s m ∧ (∀ i ≤ m, Mark S (f i) (s i)) ∧
      ∀ i < m, s (i+1) ≤ S.M * s i

theorem segment_bound {H K x y : ℝ} (hx : 0 ≤ x) (hH : 0 ≤ H) (hK : H ≤ K)
    (hr : H * S.b * H ≤ K * S.a) (h : Segment S H x y) : y ≤ K * x := by
  rcases h with h|⟨s,f,m,h₀,ht,hm,hstep⟩
  · exact h.trans (mul_le_mul_of_nonneg_right hK hx)
  have ho : ∀ i ≤ m, f 0 ≤ f i := by
    intro i
    induction i with
    | zero => exact fun _ => le_rfl
    | succ i ih =>
      intro hi
      have hi' : i < m := hi
      exact (ih hi'.le).trans (ordered S (hm i hi'.le) (hm _ hi) (hstep i hi'))
  have hq := S.decreasing (ho m le_rfl)
  apply le_of_mul_le_mul_left _ S.lower
  calc
    S.a * y ≤ S.a * (H * (S.b * S.q (f 0))) := by
      exact mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_left
        ((hm m le_rfl).2.trans (mul_le_mul_of_nonneg_left hq S.upper.le)) hH)) S.lower.le
    _ = H * S.b * (S.a * S.q (f 0)) := by ring
    _ ≤ H * S.b * (H * x) := mul_le_mul_of_nonneg_left
      ((hm 0 (Nat.zero_le _)).1.trans h₀) (mul_nonneg hH S.upper.le)
    _ = H * S.b * H * x := by ring
    _ ≤ K * S.a * x := mul_le_mul_of_nonneg_right hr hx
    _ = S.a * (K * x) := by ring

end Stability.Radial
