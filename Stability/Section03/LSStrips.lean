import Stability.Section03.LSClock

/-! Strip-dependent disturbances in Lemma 3.4. A first exit argument
reduces the required bound to the strip enlarged by one. One extra
power of the clock parameter absorbs the strip-dependent constant. -/
noncomputable section
namespace Stability.Pulses.Word
open Filter Topology Stability.Pulses.Lie Real Set Rows

abbrev Perturbation := Time → ℝ → State → ℝ

def Decays (p : ℕ) (q : Perturbation) :=
  ∀ R : ℝ, 1 ≤ R → ∃ C : ℝ, ∀ᶠ T : ℝ in atTop, ∀ ht : 0 < T,
    ∀ θ (y : State), |y.1| ≤ R → |q ⟨T,ht⟩ θ y| ≤ C / T^p

structure Driven (w : List Letter) (H N e : ℕ) (t : Time) (q : Perturbation)
    (x : ℝ → State) (a b : ℝ) : Prop where
  cont : ContinuousOn (fun s => driven w center H N ⟨e,t,x s⟩ s (q t s (x s))) (Icc a b)
  deriv : ∀ s ∈ Icc a b, HasDerivAt x (driven w center H N ⟨e,t,x s⟩ s (q t s (x s))) s

variable {w : List Letter} {H N e : ℕ} {q : Perturbation} {R : ℝ}

theorem Decays.local_bound (h : Decays (N+1) q) (hr : 1 ≤ R) :
    ∀ᶠ T : ℝ in atTop, ∀ ht : 0 < T, ∀ θ (y : State), |y.1| ≤ R+1 →
    |q ⟨T,ht⟩ θ y| ≤ (T^N)⁻¹ := by
  obtain ⟨C,hC⟩ := h (R+1) (by linarith)
  filter_upwards [hC,eventually_ge_atTop C] with T hb hT
  intro ht θ y hy
  refine (hb ht θ y hy).trans ?_
  rw [pow_succ,← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hT (pow_nonneg ht.le N)]

theorem confined {a b : ℝ} {x : ℝ → State} (hx : ContinuousOn x (Icc a b))
    (hi : |(x a).1| ≤ R) (h : ∀ t ∈ Icc a b, (∀ s ∈ Icc a t, |(x s).1| ≤ R+1) →
      |(x t).1 - (x a).1| < 1) : ∀ t ∈ Icc a b, |(x t).1| ≤ R+1 := by
  intro t ht
  by_contra! he
  let S := Icc a b ∩ (fun s => |(x s).1|) ⁻¹' {R+1}
  have hk : IsClosed S := hx.fst.abs.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hit {u : ℝ} (hu : u ∈ Icc a b) (hh : R+1 ≤ |(x u).1|) :
      ∃ s ∈ S, s ≤ u := by
    obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc hu.1
      (hx.fst.abs.mono (Icc_subset_Icc_right hu.2)) ⟨by linarith,hh⟩
    exact ⟨s,⟨Icc_subset_Icc_right hu.2 hs,hs'⟩,hs.2⟩
  obtain ⟨u,hu,_⟩ := hit ht he.le
  have hm := hk.isLeast_csInf ⟨u,hu⟩ ⟨a,fun _ hs => hs.1.1⟩
  have hv : |(x (sInf S)).1| = R+1 := hm.1.2
  have hd := h _ hm.1.1 (fun s hs => by
    by_contra! h'
    obtain ⟨v,hv',hvs⟩ := hit (Icc_subset_Icc_right hm.1.1.2 hs) h'.le
    have hh := le_antisymm hs.2 ((hm.2 hv').trans hvs)
    rw [hh,hv] at h'
    exact (lt_irrefl _ h'))
  linarith [abs_sub_abs_le_abs_sub (x (sInf S)).1 (x a).1]

end Stability.Pulses.Word
