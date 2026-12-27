import Stability.Section06.PeriodSegmentOval
import Stability.Section06.PeriodSegmentLevels

/-! # Even counts of transverse cuts along loops in either direction -/
namespace Stability.Period.Routing.Chart.Tube.Motion
open Set Routing

def Cuts (F : Z → ℝ) : Prop :=
  F = (fun z => z .radius₁) ∨ F = (fun z => z .radius₂) ∨ F = Factors.split

theorem Cuts.continuous {F : Z → ℝ} (h : Cuts F) : Continuous F := by
  rcases h with rfl | rfl | rfl
  · exact continuous_apply _
  · exact continuous_apply _
  · unfold Factors.split splitLeft
    fun_prop

structure SafeLoop (z : ℝ → Z) : Prop where
  smooth : ∀ t, ContDiffAt ℝ 2 z t
  disjoint : ∀ t, z t .radius₁ ≠ 0 ∨ z t .radius₂ ≠ 0
  regular : ∀ F, Cuts F → ∀ t, F (z t) = 0 →
    ∃ d, d ≠ 0 ∧ HasDerivAt (fun u => F (z u)) d t
  half : (∀ t, z (t+1/2) = z t) ∨ (∀ F, Cuts F → ∀ t, F (z t) ≠ 0)

variable {z : ℝ → Z}

theorem OvalGood.safe (h : OvalGood z) : SafeLoop z := by
  refine ⟨h.smooth,h.disjoint,?_,.inl h.repeat_half⟩
  intro F hc t ht
  have hd : deriv (fun u => F (z u)) t ≠ 0 := by
    rcases hc with rfl | rfl | rfl
    · exact h.first t ht
    · exact h.second t ht
    · exact h.ratio t ht
  exact ⟨_,hd,(differentiableAt_of_deriv_ne_zero hd).hasDerivAt⟩

theorem SafeLoop.reverse (h : SafeLoop z) : SafeLoop (fun t => z (1-t)) := by
  refine ⟨fun t => (h.smooth (1-t)).fun_comp (f := fun t => 1-t) t (by fun_prop),
    fun t => h.disjoint (1-t),?_,?_⟩
  · intro F hc t ht
    obtain ⟨d,hd,he⟩ := h.regular F hc (1-t) ht
    exact ⟨d * (-1),mul_ne_zero hd (by norm_num),
      he.comp (h := fun u => 1-u) t ((hasDerivAt_id' t).const_sub 1)⟩
  · rcases h.half with hp | hn
    · left
      intro t
      simpa only [show 1-(t+1/2)+1/2 = 1-t by ring] using (hp (1-(t+1/2))).symm
    · exact .inr fun F hc t => hn F hc (1-t)

/-- An arbitrary positive test selects the same crossings in each half. -/
theorem SafeLoop.levels (h : SafeLoop z) (F B : Z → ℝ) (hc : Cuts F)
    (h0 : F (z 0) ≠ 0) :
    ∃ L : Finset ℝ, Even L.card ∧
      ∀ t, t ∈ L ↔ t ∈ Icc (0:ℝ) 1 ∧ F (z t) = 0 ∧ 0 < B (z t) := by
  rcases h.half with hp | hn
  · have hz : Continuous z := continuous_iff_continuousAt.mpr fun t => (h.smooth t).continuousAt
    exact Segment.doubled_levels (F := fun t => F (z t)) (B := fun t => B (z t))
      (hc.continuous.comp hz).continuousOn h0 (fun t _ => h.regular F hc t)
      (fun t _ => ⟨congrArg F (hp t),congrArg B (hp t)⟩)
  · exact ⟨∅,by simp,fun t => by simp [hn F hc t]⟩

end Stability.Period.Routing.Chart.Tube.Motion

