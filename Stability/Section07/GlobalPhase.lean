import Stability.Section07.UnsignedRay

/-! A two-sided lift of the argument along a reference execution.
The time between any two points in one phase interval is bounded
by the maximal gap between consecutive success visits. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric
open Set Filter Topology

namespace Transport

theorem two_sided {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (h : ∀ t, HasDerivAt f 0 t) (t : ℝ) : f t = f 0 := by
  rcases le_total t 0 with ht|ht
  · exact Angle.endpoints ht (fun _ _ => h _)
  exact (Angle.endpoints ht (fun _ _ => h _)).symm

open MeasureTheory intervalIntegral Complex

theorem phase {q y : ℝ → ℂ} (hq : Continuous q)
    (hy : ∀ t, HasDerivAt y (q t * y t) t) {r : ℝ} (hr : 0 < r)
    (h₀ : y 0 ≠ 0) (hoff : ¬ Ray (y 0)) :
    ∃ θ : ℝ → ℝ, θ 0 ∈ Ioo 0 (2 * Real.pi * r) ∧
      (∀ t, HasDerivAt θ (r * (q t).im) t) ∧
      ∀ t, Ray (y t) ↔ ∃ j : ℤ, θ t = (j:ℝ) * (2*Real.pi*r) := by
  obtain ⟨z,hz,hi⟩ := starts h₀ hr
  have hz' : 0 < z := by
    apply lt_of_le_of_ne hz.1
    intro h
    apply hoff
    exact (ray_iff_int (norm_pos_iff.mpr h₀) hi.2 hr).mpr ⟨0,by simpa using h.symm⟩
  let P (t : ℝ) := ∫ s in (0:ℝ)..t, q s
  have hz₀ : P 0 = 0 := by simp [P]
  have hd (t) : HasDerivAt P (q t) t :=
    integral_hasDerivAt_right (hq.intervalIntegrable _ _)
      (hq.stronglyMeasurableAtFilter _ _) hq.continuousAt
  have he (t) : y t = exp (P t) * y 0 := by
    have h := two_sided (f := fun s => exp (-P s) * y s) (fun s => by
      convert (hd s).neg.cexp.fun_mul (hy s) using 1
      ring) t
    rw [hz₀,neg_zero,exp_zero,one_mul] at h
    rw [← h,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]
  refine ⟨fun t => z + r*(P t).im,?_,fun t => ?_,fun t => ?_⟩
  · simpa [hz₀] using And.intro hz' hz.2
  · exact ((imCLM.hasFDerivAt.comp_hasDerivAt t (hd t)).const_mul r).const_add z
  rw [he]
  exact ray_of_factor hr hi (by ring)

variable {θ g : ℝ → ℝ} {x y z w : ℝ}

theorem upward (hd : ∀ t, HasDerivAt θ (g t) t)
    (hp : ∀ t, θ t = z → 0 < g t) (h : z ≤ θ x) (hxy : x < y) : z < θ y := by
  have h₁ {s : ℝ} (hs : x ≤ s) : z ≤ θ s := by
    apply neg_le_neg_iff.mp
    exact image_le_of_deriv_right_lt_deriv_boundary (a := x) (b := s)
      (f := fun t => -θ t) (f' := fun t => -g t) (B := fun _ => -z) (B' := fun _ => 0)
      (fun t _ => (hd t).neg.continuousAt.continuousWithinAt)
      (fun t _ => (hd t).neg.hasDerivWithinAt) (neg_le_neg h) (fun _ => hasDerivAt_const _ _)
      (fun t _ he => neg_neg_of_pos (hp t (neg_inj.mp he))) (right_mem_Icc.mpr hs)
  refine lt_of_le_of_ne (h₁ hxy.le) fun he => ?_
  obtain ⟨s,hs,hlt⟩ := earlier (hd y) (hp y he.symm) hxy
  exact hlt.not_ge (he.ge.trans (h₁ hs.1.le))

theorem window {A : ℝ → Prop} {B : ℝ}
    (hd : ∀ t, HasDerivAt θ (g t) t) (hw : 0 < w)
    (he : ∀ t, A t ↔ ∃ j : ℤ, θ t = (j:ℝ)*w) (hp : ∀ t, A t → 0 < g t)
    (hB : ∀ s, ∃ t, s < t ∧ t ≤ s+B ∧ A t)
    (i : ℕ) (hx : (i:ℝ)*w ≤ θ x) (hy : θ y ≤ (i+1:ℝ)*w) : y - x ≤ B := by
  by_contra! h
  obtain ⟨s,hs,hs',ha⟩ := hB x
  obtain ⟨j,hj⟩ := (he s).mp ha
  have hh := upward hd (fun t ht => hp t ((he t).mpr ⟨i,by simpa using ht⟩)) hx hs
  rw [hj,mul_lt_mul_iff_left₀ hw] at hh
  have hi : (i:ℤ) < j := by exact_mod_cast hh
  have hz : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast (show (i:ℤ)+1 ≤ j by omega)
  exact hy.not_gt (upward hd (fun t ht => hp t ((he t).mpr
    ⟨(i:ℤ)+1,by simpa using ht⟩)) ((mul_le_mul_of_nonneg_right hz hw.le).trans_eq hj.symm)
    (by linarith))

end Transport
end Stability.Radial.Lift
