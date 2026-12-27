import Stability.Section06.PeriodCrossings

/-! Recovering all six smooth interpolation remainders. -/
noncomputable section
namespace Stability.Period.Routing
open Set Filter Topology Real
variable {ι : Type} [Fintype ι] {S K : Set (Point ι)} {p : Point ι → Point Output}

variable {a c g : Point ι → ℝ}
namespace Crossings
variable (h : Crossings S p)
include h

theorem first_fits (w : First S p a c g) :
    ∃ u v : Point ι → ℝ, (∀ x ∈ S, ContDiffAt ℝ 1 u x) ∧ (∀ x ∈ S, ContDiffAt ℝ 1 v x) ∧
      (∀ x ∈ S, Factors.split (p x) - ((p x .radius₂)^2) = (a x)^2 * u x) ∧
      ∀ x ∈ S, Factors.split (p x) - (-((p x .radius₂)^2)) = (c x)^2 * v x := by
  obtain ⟨u,hu,hu'⟩ := coordinate_fits p S h.opened h.smooth h.curves a
    (fun x => c x * g x) w.pos.smooth (fun x hx => (w.neg.smooth x hx).mul (w.smooth x hx))
    (fun x hx => by rw [← mul_assoc]; exact w.factor x hx)
    1 (by norm_num) (fun x hx he => by
      obtain ⟨h₁,h₂⟩ := (w.pos.zero x hx).mp he
      exact (first_cut (h.curves x hx) h₁).2.1 h₂)
  obtain ⟨v,hv,hv'⟩ := coordinate_fits p S h.opened h.smooth h.curves c
    (fun x => a x * g x) w.neg.smooth (fun x hx => (w.pos.smooth x hx).mul (w.smooth x hx))
    (fun x hx => by rw [← mul_assoc,mul_comm (c x)]; exact w.factor x hx)
    (-1) (by norm_num) (fun x hx he => by
      obtain ⟨h₁,h₂⟩ := (w.neg.zero x hx).mp he
      exact (first_cut (h.curves x hx) h₁).2.2 (neg_pos.mp h₂))
  exact ⟨u,v,hu,hv,by simpa only [one_mul] using hu',by simpa only [neg_one_mul] using hv'⟩

theorem second_fits (w : Second S p a c g) :
    ∃ u v : Point ι → ℝ, (∀ x ∈ S, ContDiffAt ℝ 1 u x) ∧ (∀ x ∈ S, ContDiffAt ℝ 1 v x) ∧
      (∀ x ∈ S, Factors.split (p x) - (2*(p x .radius₁)^2) = (a x)^2 * u x) ∧
      ∀ x ∈ S, Factors.split (p x) - (-(2*(p x .radius₁)^2)) = (c x)^2 * v x := by
  obtain ⟨u,hu,hu'⟩ := coordinate_fits₂ p S h.opened h.smooth h.curves a
    (fun x => c x * g x) w.pos.smooth (fun x hx => (w.neg.smooth x hx).mul (w.smooth x hx))
    (fun x hx => by rw [← mul_assoc]; exact w.factor x hx)
    1 (by norm_num) (fun x hx he => by
      obtain ⟨h₁,h₂⟩ := (w.pos.zero x hx).mp he
      exact (second_cut (h.curves x hx) h₁).2.1 h₂)
  obtain ⟨v,hv,hv'⟩ := coordinate_fits₂ p S h.opened h.smooth h.curves c
    (fun x => a x * g x) w.neg.smooth (fun x hx => (w.pos.smooth x hx).mul (w.smooth x hx))
    (fun x hx => by rw [← mul_assoc,mul_comm (c x)]; exact w.factor x hx)
    (-1) (by norm_num) (fun x hx he => by
      obtain ⟨h₁,h₂⟩ := (w.neg.zero x hx).mp he
      exact (second_cut (h.curves x hx) h₁).2.2 (neg_pos.mp h₂))
  exact ⟨u,v,hu,hv,by simpa only [one_mul] using hu',by simpa only [neg_one_mul] using hv'⟩


theorem ratio_fits (w : Ratio S p a c g) :
    ∃ u v : Point ι → ℝ, (∀ x ∈ S, ContDiffAt ℝ 1 u x) ∧ (∀ x ∈ S, ContDiffAt ℝ 1 v x) ∧
      (∀ x ∈ S, p x .radius₂ - root a x * p x .radius₁ = a x * u x) ∧
      ∀ x ∈ S, p x .radius₂ - (-root c x) * p x .radius₁ = c x * v x := by
  obtain ⟨u,hu,hu'⟩ := ratio_fit p S h.opened h.smooth h.curves (root a)
    (fun x => c x * g x) w.pos.root_smooth (fun x hx => (w.neg.smooth x hx).mul (w.smooth x hx))
    (fun x hx => by rw [w.pos.root_eq x hx,← mul_assoc]; exact w.factor x hx)
    (fun x hx he => by
      rw [w.pos.root_eq x hx] at he
      obtain ⟨h₁,h₂⟩ := (w.pos.zero x hx).mp he
      have hh := split_cut (h.curves x hx) (h.disjoint x hx) h₁
      exact ⟨by simpa only [root,he,add_zero] using hh.2.2.2.1 h₂,hh.1⟩)
  obtain ⟨v,hv,hv'⟩ := ratio_fit p S h.opened h.smooth h.curves (fun x => -root c x)
    (fun x => a x * g x) (fun x hx => (w.neg.root_smooth x hx).neg)
    (fun x hx => (w.pos.smooth x hx).mul (w.smooth x hx))
    (fun x hx => by
      rw [neg_sq,w.neg.root_eq x hx,← mul_assoc,mul_comm (c x)]
      exact w.factor x hx)
    (fun x hx he => by
      rw [neg_sq,w.neg.root_eq x hx] at he
      obtain ⟨h₁,h₂⟩ := (w.neg.zero x hx).mp he
      have hh := split_cut (h.curves x hx) (h.disjoint x hx) h₁
      exact ⟨by simpa only [root,he,add_zero] using hh.2.2.2.2 (neg_pos.mp h₂),hh.1⟩)
  exact ⟨u,v,hu,hv,fun x hx => by simpa only [w.pos.root_eq x hx] using hu' x hx,
    fun x hx => by simpa only [neg_sq,w.neg.root_eq x hx] using hv' x hx⟩

end Crossings
end Stability.Period.Routing
