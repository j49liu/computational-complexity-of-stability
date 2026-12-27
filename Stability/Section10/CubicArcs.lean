import Stability.Section10.CubicRows
import Stability.Section10.CubicWeight
import Stability.Section10.EnergyDecay
import Stability.Section10.DegreeTransfer

/-! # Trapping the nine-dimensional system on finite time intervals -/
noncomputable section
namespace Stability.Cubic
open Plane Set Filter Topology Moments Moments.Polynomial DegreePad

theorem energy : ∃ a b, Factor.Energy (original row) H a b := by
  obtain ⟨a,b,ha,hb,h⟩ := compare
  refine ⟨a,b,ha,hb,h,H_differentiable,fun x => ?_⟩
  rw [row_original,H_deriv_G]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonpos_left (norm_sq_le x) (by norm_num)) (H_nonneg x)

theorem inward (M : ℝ) (hM : 0 ≤ M) :
    ∃ R > (0:ℝ), ∀ z : Center, ‖z.2‖ ≤ M → R ≤ H z.1 →
      fderiv ℝ H z.1 (central z).1 < 0 := by
  obtain ⟨K,hK,h⟩ := growth row_degree M hM
  obtain ⟨R,hr,hR⟩ := H_negative K hK
  refine ⟨R,hr,fun z hz hh => ?_⟩
  have hu : ‖(central z).1 - G z.1‖ ≤ K * (1 + ‖z.1‖) := by
    simpa [row_original] using h z hz
  simpa only [add_sub_cancel] using hR _ _ hu hh

theorem arc_bound (M : ℝ) (hM : 0 ≤ M) :
    ∃ B : ℝ, ∀ p : Center, ‖p‖ ≤ M → ∀ t : ℝ, 0 ≤ t →
      ∀ γ, LocalFlow.Arc central p t γ → ‖γ t‖ ≤ B := by
  obtain ⟨a,b,ha,hb,h⟩ := compare
  obtain ⟨R,hr,hR⟩ := inward M hM
  let L := max R (b*M^2)
  refine ⟨max (Real.sqrt (L/a)) M,fun p hp t ht γ hg => ?_⟩
  have he (s : ℝ) (hs : s ∈ Icc 0 t) : ‖(γ s).2‖ ≤ M :=
    (arc_error hg ht hs).trans ((norm_snd_le p).trans hp)
  have h₀ : H (γ 0).1 ≤ L := by
    rw [hg.start]
    exact (h _).2.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le p).trans hp) 2) hb.le).trans
        (le_max_right _ _))
  have hd (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt (fun r => H (γ r).1)
      (fderiv ℝ H (γ s).1 (central (γ s)).1) s := by
    have hc := hg.solve s (by rwa [uIcc_of_le ht])
    have hx : HasDerivAt (fun r => (γ r).1) (central (γ s)).1 s :=
      (ContinuousLinearMap.fst ℝ Point (Higher (Fin 2) 3 → ℝ)).hasFDerivAt.comp_hasDerivAt s hc
    exact (H_differentiable _).hasFDerivAt.comp_hasDerivAt s hx
  have hu : H (γ t).1 ≤ L := by
    refine image_le_of_deriv_right_lt_deriv_boundary (B := fun _ => L) (B' := fun _ => 0)
      (a := 0) (b := t) (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
      h₀ (fun _ => hasDerivAt_const _ _) ?_ (right_mem_Icc.mpr ht)
    intro s hs hh
    exact hR _ (he _ (Ico_subset_Icc_self hs)) ((le_max_left _ _).trans_eq hh.symm)
  rw [Prod.norm_def]
  have hL : 0 < L := hr.trans_le (le_max_left _ _)
  exact max_le_max ((Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
    ((le_div_iff₀' ha).mpr ((h _).1.trans hu))) (he _ (right_mem_Icc.mpr ht))

end Stability.Cubic
