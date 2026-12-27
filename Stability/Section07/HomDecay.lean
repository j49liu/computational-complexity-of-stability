import Mathlib

/-! # From pointwise loss to a uniform rate of decay

Compactness supplies a common horizon T and a positive rate c such that
every direction has a step of length t ≤ T with B(x,t) + c t < 0.
On any finite horizon a maximum of the adjusted gain must occur by T.
Otherwise deleting such a first step gives a larger value. -/

namespace Stability.Homogeneous
open Set

variable {X : Type*} [TopologicalSpace X] {B : X → ℝ → ℝ}

/-- Enlarging the time horizon and decreasing the rate give an increasing
open cover. Only continuity in the initial point enters this step. -/
theorem uniform_loss_step [CompactSpace X]
    (hc : ∀ t : ℝ, 0 < t → Continuous (fun x => B x t))
    (hn : ∀ x, ∃ t : ℝ, 0 < t ∧ B x t < 0) :
    ∃ T c : ℝ, 0 < T ∧ 0 < c ∧ ∀ x, ∃ t ∈ Ioc 0 T, B x t + c*t < 0 := by
  let U (n : ℕ) := ⋃ t ∈ Ioc 0 ((n:ℝ)+1), {x | B x t + t/((n:ℝ)+1) < 0}
  have ho (n) : IsOpen (U n) :=
    isOpen_iUnion fun t => isOpen_iUnion fun ht =>
      isOpen_lt ((hc t ht.1).add continuous_const) continuous_const
  have hm : Monotone U := by
    intro n m h x hx
    obtain ⟨t,ht,hb⟩ := mem_iUnion₂.mp hx
    have hnm : (n:ℝ)+1 ≤ (m:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ h
    refine mem_iUnion₂.mpr ⟨t,⟨ht.1,ht.2.trans hnm⟩,?_⟩
    exact lt_of_le_of_lt (add_le_add_right
      (div_le_div_of_nonneg_left ht.1.le (by positivity) hnm) _) hb
  have cover : univ ⊆ ⋃ n, U n := by
    intro x _
    obtain ⟨t,ht,hb⟩ := hn x
    obtain ⟨n,hN⟩ := exists_nat_gt (max t (t / -B x t))
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hN
    refine mem_iUnion.mpr ⟨n,mem_iUnion₂.mpr ⟨t,⟨ht,by linarith⟩,?_⟩⟩
    have h : t / ((n:ℝ)+1) < -B x t := by
      rw [div_lt_iff₀ (by positivity),mul_comm]
      exact (div_lt_iff₀ (neg_pos.mpr hb)).mp (by linarith)
    change B x t + t / ((n:ℝ)+1) < 0
    linarith
  obtain ⟨n,h⟩ := isCompact_univ.elim_directed_cover U ho cover hm.directed_le
  refine ⟨(n:ℝ)+1,((n:ℝ)+1)⁻¹,by positivity,by positivity,fun x => ?_⟩
  obtain ⟨t,ht,hb⟩ := mem_iUnion₂.mp (h (mem_univ x))
  refine ⟨t,ht,?_⟩
  rw [inv_mul_eq_div]
  exact hb

variable {K : Set X} {φ : X → ℝ → X}

/-- The proof only needs forward invariance and the subadditive inequality.
In particular it applies to additive gains over a continuous semiflow. -/
theorem uniform_subadditive_decay_on (hk : IsCompact K)
    (hi : ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → φ x t ∈ K)
    (hc : ContinuousOn (fun z : X × ℝ => B z.1 z.2) (K ×ˢ Ici 0))
    (hs : ∀ x ∈ K, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → B x (s+t) ≤ B x s + B (φ x s) t)
    (hn : ∀ x ∈ K, ∃ t : ℝ, 0 < t ∧ B x t < 0) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → B x t ≤ C - c*t := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  obtain ⟨T,c,_,hpos,hstep⟩ := uniform_loss_step (B := fun x : K => B x)
    (fun t ht => hc.comp_continuous (continuous_subtype_val.prodMk continuous_const)
      (fun x => ⟨x.property,ht.le⟩))
    (fun x => hn x x.property)
  let A (z : X × ℝ) := B z.1 z.2 + c*z.2
  have hA (t : ℝ) : ContinuousOn A (K ×ˢ Icc 0 t) :=
    (hc.mono (fun _ h => ⟨h.1,h.2.1⟩)).add (continuous_const.mul continuous_snd).continuousOn
  obtain ⟨C,hC⟩ := (hk.prod isCompact_Icc).bddAbove_image (hA T)
  refine ⟨max C 1,c,lt_of_lt_of_le zero_lt_one (le_max_right ..),hpos,?_⟩
  intro x hx t ht
  have hx' : (x,t) ∈ K ×ˢ Icc 0 t := ⟨hx,ht,le_rfl⟩
  obtain ⟨⟨y,r⟩,⟨hy,hr,hrt⟩,hmax⟩ :=
    (hk.prod isCompact_Icc).exists_isMaxOn ⟨(x,t),hx'⟩ (hA t)
  have hrT : r ≤ T := by
    by_contra! hlt
    obtain ⟨s,⟨hs₀,hsT⟩,hb⟩ := hstep ⟨y,hy⟩
    have hsr := hsT.trans hlt.le
    have hz : (φ y s,r-s) ∈ K ×ˢ Icc 0 t :=
      ⟨hi y hy s hs₀.le,sub_nonneg.mpr hsr,(sub_le_self r hs₀.le).trans hrt⟩
    have hm : B (φ y s) (r-s) + c*(r-s) ≤ B y r + c*r := hmax hz
    have he := hs y hy s (r-s) hs₀.le (sub_nonneg.mpr hsr)
    rw [add_sub_cancel] at he
    change B y s + c*s < 0 at hb
    linarith
  apply le_sub_iff_add_le.mpr
  exact (hmax hx').trans ((hC (mem_image_of_mem A (show (y,r) ∈ K ×ˢ Icc 0 T
    from ⟨hy,hr,hrT⟩))).trans (le_max_left ..))

/-- The uniform logarithmic gain estimate of Theorem 7.3(ii) on a
compact invariant set. The time variable is restricted to the forward ray. -/
theorem uniform_gain_decay_on (hk : IsCompact K)
    (hi : ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → φ x t ∈ K)
    (hc : ContinuousOn (fun z : X × ℝ => B z.1 z.2) (K ×ˢ Ici 0))
    (ha : ∀ x ∈ K, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → B x (s+t) = B x s + B (φ x s) t)
    (hn : ∀ x ∈ K, ∃ t : ℝ, 0 < t ∧ B x t < 0) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → B x t ≤ C - c*t :=
  uniform_subadditive_decay_on hk hi hc (fun x hx s t h k => (ha x hx s t h k).le) hn

/-- A compact space of directions needs no separate invariance hypothesis. -/
theorem uniform_gain_decay [CompactSpace X]
    (hc : Continuous (fun z : X × ℝ => B z.1 z.2))
    (ha : ∀ x, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → B x (s+t) = B x s + B (φ x s) t)
    (hn : ∀ x, ∃ t : ℝ, 0 < t ∧ B x t < 0) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x, ∀ t : ℝ, 0 ≤ t → B x t ≤ C - c*t := by
  obtain ⟨C,c,hC,hc,h⟩ := uniform_gain_decay_on (φ := φ) isCompact_univ
    (fun _ _ _ _ => mem_univ _) hc.continuousOn (fun x _ => ha x) (fun x _ => hn x)
  exact ⟨C,c,hC,hc,fun x => h x (mem_univ _)⟩

open Filter

/-- In the halting case the pointwise argument supplies divergence to
minus infinity, with a different time threshold allowed at each direction. -/
theorem uniform_gain_decay_of_tendsto (hk : IsCompact K)
    (hi : ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → φ x t ∈ K)
    (hc : ContinuousOn (fun z : X × ℝ => B z.1 z.2) (K ×ˢ Ici 0))
    (ha : ∀ x ∈ K, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → B x (s+t) = B x s + B (φ x s) t)
    (hn : ∀ x ∈ K, Tendsto (B x) atTop atBot) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → B x t ≤ C - c*t := by
  apply uniform_gain_decay_on hk hi hc ha
  intro x hx
  exact ((eventually_gt_atTop (0:ℝ)).and ((hn x hx).eventually (eventually_lt_atBot 0))).exists

end Stability.Homogeneous
