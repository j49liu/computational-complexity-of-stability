import Stability.Section11.PowerMiddle
import Stability.Section11.SturmSigns

/-! A polynomial at a much smaller scale is governed by its first
coefficient that does not vanish. We also compare the signs at two
different positive arguments smaller than every fixed power. -/
noncomputable section
namespace Stability.PowerBound
open Filter Set Topology

open PlanarHgas.Sturm

def Ready (r : Rate) (a : ℕ → ℝ) := (∃ c, Tendsto a along (𝓝 c)) ∧ Clean r a

def horner (a : ℕ → ℕ → ℝ) (d : ℕ) (s : Rate) (i : ℕ) :=
  ∑ j ∈ Finset.range d, a j i * s.val i ^ j

theorem horner_step (a : ℕ → ℕ → ℝ) (d : ℕ) (s : Rate) :
    horner a (d+1) s = fun i => a 0 i + s.val i * horner (fun j => a (j+1)) d s i := by
  funext i
  rw [horner,Finset.sum_range_succ',horner,Finset.mul_sum,pow_zero,mul_one,add_comm]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [pow_succ']; ring

variable {r s t : Rate} {a : ℕ → ℕ → ℝ} {d : ℕ}

theorem horner_limit (h : ∀ j < d, Ready r (a j)) (s : Rate) :
    ∃ c, Tendsto (horner a d s) along (𝓝 c) := by
  induction d generalizing a with
  | zero => exact ⟨0,by unfold horner; simp⟩
  | succ d ih =>
    obtain ⟨b,hb⟩ := (h 0 (by omega)).1
    obtain ⟨c,hc⟩ := ih (a := fun j => a (j+1)) (fun j hj => h _ (by omega))
    rw [horner_step]
    exact ⟨_,hb.add (s.small.mul hc)⟩

theorem horner_ready (hs : Flat r s.val) (h : ∀ j < d, Ready r (a j)) :
    Ready s (horner a d s) := by
  induction d generalizing a with
  | zero => exact ⟨horner_limit h _,fun _ => by simp [horner]⟩
  | succ d ih =>
    have ht := ih (a := fun j => a (j+1)) (fun j hj => h _ (by omega))
    obtain ⟨c,hc⟩ := ht.1
    refine ⟨horner_limit h _,fun hf => ?_⟩
    rw [horner_step] at hf ⊢
    have ha := (h 0 (by omega)).2 ((hf.faster hs).of_add (hs.times hc))
    have hv := ht.2 (Flat.div_scale (hf.congr (by
      filter_upwards [ha] with i hi
      rw [hi,zero_add])))
    filter_upwards [ha,hv] with i h₁ h₂
    rw [h₁,h₂,mul_zero,add_zero]

theorem sgn_add {x y : ℝ} (h : ‖y‖ < ‖x‖) : sgn (x+y) = sgn x := by
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at h
  rcases lt_or_ge x 0 with hx|hx
  · rw [abs_of_neg hx] at h
    rw [sgn_neg hx,sgn_neg (by linarith [le_abs_self y] : x+y < 0)]
  rw [abs_of_nonneg hx] at h
  have hp : 0 < x := (abs_nonneg _).trans_lt h
  rw [sgn_pos hp,sgn_pos (by linarith [neg_le_abs y] : 0 < x+y)]

theorem horner_sign (hs : Flat r s.val) (ht : Flat r t.val) (h : ∀ j < d, Ready r (a j)) :
    ∀ᶠ i in along, sgn (horner a d s i) = sgn (horner a d t i) := by
  induction d generalizing a with
  | zero => simp [horner]
  | succ d ih =>
    have hh : ∀ j < d, Ready r (a (j+1)) := fun _ hj => h _ (by omega)
    rw [horner_step,horner_step]
    by_cases ha : Flat r (a 0)
    · have hv := ih (a := fun j => a (j+1)) hh
      filter_upwards [(h 0 (by omega)).2 ha,hv,s.pos,t.pos] with i h₁ h₂ h₃ h₄
      rw [h₁,zero_add,zero_add,sgn_mul,sgn_mul,h₂,sgn_pos h₃,sgn_pos h₄]
    obtain ⟨_,h₁⟩ := horner_limit (a := fun j => a (j+1)) hh s
    obtain ⟨_,h₂⟩ := horner_limit (a := fun j => a (j+1)) hh t
    filter_upwards [(hs.times h₁).less ha,(ht.times h₂).less ha] with i hx hy
    exact (sgn_add hx).trans (sgn_add hy).symm

end Stability.PowerBound
