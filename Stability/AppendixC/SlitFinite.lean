import Stability.AppendixC.SlitSegment
import Stability.AppendixC.SlitContinuation

/-! A constant upper barrier and a positive exponential lower barrier
confine every finite segment of the auxiliary field to a compact annulus. -/
noncomputable section
namespace Stability.Slit
open Real Set Filter Topology
open scoped ComplexConjugate

namespace Space
variable {C t : ℝ} {F : ℂ → ℂ} {γ : ℝ → E} {x : E}

theorem annulus (hx : x ≠ 0) (hc : 0 < C) (T : ℝ) :
    ∃ a b : ℝ, 0 < a ∧ ∀ (t : ℝ) (γ : ℝ → E), t ∈ Icc 0 T → γ 0 = x →
        Punctured.Segment (aux C F) γ 0 t → a ≤ ‖γ t‖ ∧ ‖γ t‖ ≤ b := by
  let R := energy x + C + 1
  let k := 2*(2+R^2)
  have hp := pos.mpr hx
  have hk : 0 < k := by unfold k; positivity
  refine ⟨√(exp (-k*T)*energy x / 3),√R,by positivity,?_⟩
  intro t γ ht h0 h
  let e := fun u => energy (γ u)
  let p := fun u => (const (γ u)).P C 0
  have he : e 0 = energy x := by simp [e,h0]
  have hd (u : ℝ) (hu : u ∈ Icc 0 t) : HasDerivAt e (2*p u*e u) u :=
    derivative (h _ hu).2 (h _ hu).1
  have hupp : ∀ ⦃u⦄, u ∈ Icc 0 t → e u ≤ R := by
    refine image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := t)
      (f := e) (f' := fun u => 2*p u*e u) (B := fun _ => R) (B' := fun _ => 0)
      (fun _ hu => (hd _ hu).continuousAt.continuousWithinAt)
      (fun _ hu => (hd _ (Ico_subset_Icc_self hu)).hasDerivWithinAt)
      (by dsimp [R]; linarith) (fun _ => hasDerivAt_const _ _) ?_
    intro u hu huR
    have hn := (h u (Ico_subset_Icc_self hu)).1
    have ep : 0 < e u := pos.mpr hn
    have hlt : C < e u := by rw [huR]; unfold R; linarith
    have hh : p u ≤ -e u^2+C*e u := (rate_bounds hn hc).2
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num)
      (by nlinarith [mul_lt_mul_of_pos_right hlt ep] : p u < 0)) ep
  have hlow : exp (-k*t)*energy x ≤ e t := by
    have hf (u : ℝ) : HasDerivAt (fun v => exp (-k*v)*energy x)
        (exp (-k*u) * (-k) * energy x) u := by
      simpa using (((hasDerivAt_id' u).const_mul (-k)).exp.mul_const (energy x))
    refine image_le_of_deriv_right_lt_deriv_boundary' (a := 0) (b := t)
      (f := fun u => exp (-k*u)*energy x) (f' := fun u => exp (-k*u)*(-k)*energy x)
      (B := e) (B' := fun u => 2*p u*e u) (fun _ _ => (hf _).continuousAt.continuousWithinAt)
      (fun _ _ => (hf _).hasDerivWithinAt) (by simp [he])
      (fun _ hu => (hd _ hu).continuousAt.continuousWithinAt)
      (fun _ hu => (hd _ (Ico_subset_Icc_self hu)).hasDerivWithinAt) ?_ (right_mem_Icc.mpr ht.1)
    intro u hu heu
    have hn := (h u (Ico_subset_Icc_self hu)).1
    have ep : 0 < e u := pos.mpr hn
    have hh : -1-e u^2 ≤ p u := (rate_bounds hn hc).1
    have hkp : -k < 2*p u := by
      have huR := hupp (Ico_subset_Icc_self hu)
      unfold k
      nlinarith
    calc
      _ = -k * (exp (-k*u)*energy x) := by ring
      _ = -k * e u := by rw [heu]
      _ < _ := mul_lt_mul_of_pos_right hkp ep
  refine ⟨Real.sqrt_le_iff.mpr ⟨norm_nonneg _,?_⟩,
    Real.le_sqrt_of_sq_le ((norm_bounds _).1.trans (hupp (right_mem_Icc.mpr ht.1)))⟩
  have hh := mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.2 (neg_nonpos.mpr hk.le))) hp.le
  have h3 := (hh.trans hlow).trans (norm_bounds _).2
  linarith

end Space
end Stability.Slit
