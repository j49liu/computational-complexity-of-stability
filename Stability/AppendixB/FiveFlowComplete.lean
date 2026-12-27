import Stability.AppendixB.FiveFlowOutput
import Stability.AppendixB.FiveProgram

/-! Global forward existence. The two complex coordinates stay bounded.
Their bound gives a speed bound for the real output independent of the
output itself. This excludes escape on each finite time interval. -/
noncomputable section
namespace Stability.Five.Program
open Plane Complex Set Filter
open scoped ComplexConjugate

theorem output_bound {R : ℕ} {z w : ℂ} (k e : ℕ) (y : ℝ)
    (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) : ‖output k e z w y‖ ≤ (bound R:ℝ) := by
  let f := fun n => amplitude k e n * (z^n * (conj w)^2).re * Real.cos ((row n:ℝ)*y)
  have hm (n : ℕ) : ‖f n‖ ≤ mass k e R n := by
    unfold f mass
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (amp_nonneg k e n)]
    have h₀ : |(z^n * (conj w)^2).re| ≤ (2*(R:ℝ))^n * (2*(R:ℝ))^2 := by
      apply (abs_re_le_norm _).trans
      rw [norm_mul,norm_pow,norm_pow,norm_conj]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (by linarith) n)
        (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2) (by positivity) (by positivity)
    rw [mul_assoc (amplitude k e n) ((2*(R:ℝ))^n)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h₀ (amp_nonneg _ _ _))
      ((Real.abs_cos_le_one _).trans (Real.one_le_exp_iff.mpr (by positivity)))
      (abs_nonneg _) (mul_nonneg (amp_nonneg _ _ _) (by positivity))
  obtain ⟨hs,hb⟩ := mass_sum k e R
  have hf := Summable.of_norm_bounded hs hm
  exact (hf.hasSum.norm_le_of_bounded hs.hasSum hm).trans hb

variable {p : PhaseSpace} {γ : ℝ → PhaseSpace} {k e R : ℕ} {t : ℝ}

theorem arc_bound (h : LocalFlow.Arc (field k e) p t γ) (ht : 0 ≤ t)
    (hR : ‖p‖ ≤ R) : ‖γ t‖ ≤ ‖p‖ + (bound R:ℝ)*t := by
  have hz (s : ℝ) (hs : s ∈ Icc 0 t) : ‖(γ s).1‖ ≤ ‖p‖ := by
    rw [pair_arc_eq h ht hs,pair,Prod.norm_def,first_norm]
    apply le_trans _ (norm_fst_le p)
    rw [Prod.norm_def]
    exact max_le_max le_rfl (second_le _ hs.1)
  let y := fun s => (γ s).2
  let y' := fun s => output k e (γ s).1.1 (γ s).1.2 (γ s).2
  have hd : ∀ s ∈ Icc 0 t, HasDerivWithinAt y (y' s) (Icc 0 t) s := by
    intro s hs
    have hh := h.solve s (by rwa [uIcc_of_le ht])
    exact ((ContinuousLinearMap.snd ℝ (ℂ × ℂ) ℝ).hasFDerivAt.comp_hasDerivAt s hh).hasDerivWithinAt
  have hb (s : ℝ) (hs : s ∈ Ico 0 t) : ‖y' s‖ ≤ (bound R:ℝ) := by
    have hr := (hz s (Ico_subset_Icc_self hs)).trans hR
    exact output_bound k e _ ((norm_fst_le _).trans hr) ((norm_snd_le _).trans hr)
  have hv := norm_image_sub_le_of_norm_deriv_le_segment' hd hb t (right_mem_Icc.mpr ht)
  simp only [y,h.start,sub_zero] at hv
  rw [Prod.norm_def]
  refine max_le ((hz _ (right_mem_Icc.mpr ht)).trans
    (le_add_of_nonneg_right (by positivity))) ?_
  calc
    _ ≤ ‖(γ t).2-p.2‖ + ‖p.2‖ := norm_le_norm_sub_add _ _
    _ ≤ (bound R:ℝ)*t + ‖p‖ := add_le_add hv (norm_snd_le _)
    _ = _ := add_comm _ _

@[simp] theorem field_origin (k e : ℕ) : field k e 0 = 0 := by
  simp [field,output]

theorem global_live (hl : LocallyLipschitz (field k e)) (p : PhaseSpace) (ht : 0 ≤ t) :
    LocalFlow.Live (field k e) p t := by
  let f := LocalFlow.evolution_lip hl (field_origin k e)
  obtain ⟨R,hR⟩ := exists_nat_gt ‖p‖
  change f.live p t
  apply Evolution.live_of_finite_bound (R := ‖p‖ + (bound R:ℝ)*t) ht
  intro s hs h
  obtain ⟨γ,hγ⟩ := (show LocalFlow.Live (field k e) p s from h)
  change ‖LocalFlow.run (field k e) p s‖ ≤ _
  rw [hγ.value hl]
  exact (arc_bound hγ hs.1 hR.le).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hs.2 (by positivity)))

theorem forward_complete (k e : ℕ) (p : PhaseSpace) : ∃ γ, ODE.Solves (field k e) p γ := by
  have hl := locally_lipschitz k e
  exact ⟨_,(LocalFlow.realizes_lip hl (field_origin k e)).solve p
    (fun _ ht => global_live hl p ht)⟩

end Stability.Five.Program
