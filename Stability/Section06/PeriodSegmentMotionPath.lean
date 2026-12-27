import Stability.Section06.PeriodSegmentMotionWord

/-! The glued word is locally a single loop or a constant response.
Away from the common basepoint its clock is strictly increasing.
These descriptions include the seams and both external collars. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Tube.Motion
open Filter Topology Set Pull Routing.Cross
open Stability.Period.Section (E)
open scoped ContDiff

variable {x y : ℝ} (s : System x y) (w : List Loop)

theorem word_local (t : ℝ) :
    (∃ l, ∀ᶠ u in 𝓝 t, word s w u = stop s l) ∨
    ∃ l i r, w = l ++ i :: r ∧
      ∀ᶠ u in 𝓝 t, word s w u = play s l i (clock w l u) := by
  have hc : ContinuousAt (scale w) t := by unfold scale; fun_prop
  by_cases h₀ : scale w t < 1/4
  · refine .inl ⟨[],?_⟩
    filter_upwards [hc.eventually (gt_mem_nhds h₀)] with u hu
    exact (concatenate s w).choose_spec.1 _ hu.le
  by_cases h₁ : (w.length:ℝ)-1/4 < scale w t
  · refine .inl ⟨w,?_⟩
    filter_upwards [hc.eventually (lt_mem_nhds h₁)] with u hu
    exact (concatenate s w).choose_spec.2.1 _ hu.le
  have ht : 0 ≤ scale w t := by linarith
  let k := ⌊scale w t⌋₊
  have hk : k < w.length := (Nat.floor_lt ht).mpr (by linarith)
  have hw : w = w.take k ++ w[k] :: w.drop (k+1) := by
    rw [List.getElem_cons_drop hk,List.take_append_drop]
  have hm : scale w t ∈ Ioo (((w.take k).length:ℝ)-1/4) ((w.take k).length+1+1/4) := by
    rw [List.length_take_of_le hk.le]
    unfold k
    exact ⟨by linarith [Nat.floor_le ht],by linarith [Nat.lt_floor_add_one (scale w t)]⟩
  exact .inr ⟨_,_,_,hw,(hc.eventually (isOpen_Ioo.eventually_mem hm)).mono fun _ hu =>
    word_piece s hw hu⟩

theorem word_running {t : ℝ} (ht : (word s w t).1 ≠ basepoint x y) :
    ∃ l i r, w = l ++ i :: r ∧ clock w l t ∈ Ioo (0:ℝ) 1 ∧ 0 < deriv (clock w l) t ∧
      ∀ᶠ u in 𝓝 t, word s w u = play s l i (clock w l u) := by
  rcases word_local s w t with ⟨l,h⟩|⟨l,i,r,hw,h⟩
  · exact (ht (congrArg Prod.fst h.self_of_nhds)).elim
  have hh := clock_mem w l t
  have hi : clock w l t ∈ Ioo (0:ℝ) 1 := by
    rw [h.self_of_nhds] at ht
    exact ⟨hh.1.lt_of_ne (fun he => ht (by rw [← he,play_zero]; rfl)),
      hh.2.lt_of_ne (fun he => ht (by rw [he,play_one]; rfl))⟩
  exact ⟨l,i,r,hw,hi,clock_running hi,h⟩

theorem word_regular {k : ℕ∞ω}
    (hs : ∀ i, ∀ u ∈ Picard.I, ContDiffAt ℝ k (loop s i) u)
    (hk : k ≤ ∞) : ContDiff ℝ k (fun t => (word s w t).1) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  rcases word_local s w t with ⟨l,h⟩|⟨l,i,_,_,h⟩
  · exact (contDiffAt_const (c := basepoint x y)).congr_of_eventuallyEq
      (h.mono fun _ he => congrArg Prod.fst he)
  exact ((hs i _ (clock_mem w l t)).comp t ((clock_smooth w l).of_le hk).contDiffAt
    ).congr_of_eventuallyEq (h.mono fun _ he => congrArg Prod.fst he)

theorem word_smooth : ContDiff ℝ 1 (fun t => (word s w t).1) :=
  word_regular s w (fun i _ ht => chart_smooth (s.based i).path ht) (by simp)

theorem word_patch {ι : Box → U} {p : U → Z} {A : Box → E ≃ ℝ × ℝ}
    {z : Box} {τ : Box → ℝ} (hτ : ContDiffAt ℝ 1 τ z)
    (he : ∀ᶠ u in 𝓝 z, (p (ι u),A u) = word s w (τ u)) :
    Patch ι p A z := by
  rcases word_local s w (τ z) with ⟨l,h⟩|⟨l,i,r,hw,h⟩
  · refine Patch.prefix_constant s l (base_valid s).1 (base_valid s).2 ?_
    filter_upwards [he,hτ.continuousAt.eventually h] with u hu hu'
    exact Prod.mk.inj (hu.trans hu')
  refine Patch.prefix_loop s l i (((clock_smooth w l).of_le
    (show (1:ℕ∞ω) ≤ ∞ by simp)).contDiffAt.comp z hτ) ?_
  filter_upwards [he,hτ.continuousAt.eventually h] with u hu hu'
  exact ⟨clock_mem _ _ _,Prod.mk.inj (hu.trans hu')⟩

end Stability.Period.Routing.Chart.Tube.Motion
