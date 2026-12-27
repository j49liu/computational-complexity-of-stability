import Stability.Section10.EuclideanGrowth
import Plane.OscMaximal

/-! # Estimates before continuation

The estimates are first proved on arbitrary finite solution arcs.
No forward existence hypothesis enters the trapping argument. -/
noncomputable section
namespace Stability.Moments
open Plane Set

variable {ι : Type} {D : ℕ}

theorem shift_smooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X → ι → ℝ} {Y : X → Data ι} (hx : ∀ i, ContDiff ℝ 1 (fun z => x z i))
    (hY : ∀ w, ContDiff ℝ 1 (fun z => Y z w)) (w : List ι) :
    ContDiff ℝ 1 (fun z => shift (x z) (Y z) w) := by
  induction w generalizing Y with
  | nil => exact hY []
  | cons i w ih =>
    simp only [shift]
    exact (ih (Y := fun z => front (Y z) i) (fun v => hY (i::v))).add ((hx i).mul (ih hY))

variable [Fintype ι] [DecidableEq ι]

theorem unpack_smooth : ContDiff ℝ 1 (unpack (ι := ι) (D := D)) := by
  refine contDiff_pi.mpr fun m => shift_smooth (x := Prod.fst)
    (Y := fun p => datum p.2) (fun i => by fun_prop) ?_ _
  intro w
  simp only [datum,Pi.add_apply,words,tailData]
  split_ifs <;> fun_prop

namespace Polynomial

theorem diagonal_smooth (f : ι → Poly ι) :
    ContDiff ℝ 1 (diagonal (D := D) (value f)) := by
  have hs := unpack_smooth (ι := ι) (D := D)
  have hv : ContDiff ℝ 1 (value (D := D) f) := by
    apply contDiff_pi.mpr
    intro i
    change ContDiff ℝ 1 (fun Y : State ι D =>
      MvPolynomial.eval₂ (algebraMap ℚ ℝ) Y (linear D (f i)))
    simp only [MvPolynomial.eval₂_eq]
    fun_prop
  exact (hv.comp hs).prodMk (contDiff_pi.mpr fun i => by fun_prop)

variable {f : ι → Poly ι} {p : Space ι D} {t : ℝ} {γ : ℝ → Space ι D}

omit [Fintype ι] in
theorem diagonal_zero (hf : ∀ i, (f i).totalDegree ≤ D) (h₀ : original f 0 = 0) :
    diagonal (D := D) (value f) 0 = 0 := by
  simpa [h₀] using! (centered hf).graph 0

theorem arc_error_of_diagonal {F : Space ι D → Space ι D}
    (hF : ∀ z i, (F z).2 i = -rate i * z.2 i)
    (h : LocalFlow.Arc F p t γ) (ht : 0 ≤ t)
    {s : ℝ} (hs : s ∈ Icc 0 t) : ‖(γ s).2‖ ≤ ‖p.2‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  let y (u : ℝ) := (γ u).2 i
  have hd (u : ℝ) (hu : u ∈ Icc 0 t) : HasDerivAt y (-rate i * y u) u := by
    have hg := h.solve u (by rwa [uIcc_of_le ht])
    rw [← show (F (γ u)).2 i = -rate i * y u from hF _ _]
    exact hasDerivAt_pi.mp ((ContinuousLinearMap.snd ℝ (ι → ℝ) (Higher ι D → ℝ)).hasFDerivAt.comp_hasDerivAt
        u hg) i
  have he (u : ℝ) (hu : u ∈ Icc 0 t) :
      HasDerivAt (fun v => y v ^ 2) (-2 * rate i * y u ^ 2) u := by
    convert! (hd u hu).pow 2 using 1
    norm_num
    ring
  have ha : AntitoneOn (fun v => y v ^ 2) (Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun u hu => (he u hu).continuousAt.continuousWithinAt)
      (fun u hu => (he u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    intro u hu
    rw [(he u (interior_subset hu)).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith [rate_ge i])) (sq_nonneg _)
  have hb := ha (left_mem_Icc.mpr ht) hs hs.1
  simp only [y,h.start] at hb
  exact (show ‖(γ s).2 i‖ ≤ ‖p.2 i‖ by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simpa only [Real.norm_eq_abs,sq_abs] using hb).trans (norm_le_pi_norm p.2 i)

theorem arc_error (h : LocalFlow.Arc (diagonal (value f)) p t γ) (ht : 0 ≤ t)
    {s : ℝ} (hs : s ∈ Icc 0 t) : ‖(γ s).2‖ ≤ ‖p.2‖ :=
  arc_error_of_diagonal (fun _ _ => rfl) h ht hs

set_option maxHeartbeats 800000 in
theorem arc_radius_deriv (h : LocalFlow.Arc (diagonal (value f)) p t γ) (ht : 0 ≤ t)
    {s : ℝ} (hs : s ∈ Icc 0 t) :
    HasDerivAt (fun u => ‖euclid (γ u).1‖^2)
      (2 * inner ℝ (euclid (γ s).1) (euclid (diagonal (value f) (γ s)).1)) s := by
  have hd := h.solve s (by rwa [uIcc_of_le ht])
  have hp : HasDerivAt (fun u => (γ u).1) (diagonal (value f) (γ s)).1 s :=
    (ContinuousLinearMap.fst ℝ (ι → ℝ) (Higher ι D → ℝ)).hasFDerivAt.comp_hasDerivAt s hd
  have hr : HasDerivAt (fun u => euclid (γ u).1) (euclid (diagonal (value f) (γ s)).1) s :=
    (euclid (ι := ι)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hp
  exact hr.norm_sq

theorem arc_bound (hd : 2 ≤ D) (hf : ∀ i, (f i).totalDegree ≤ D) (hi : Inward D f)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ B : ℝ, ∀ p : Space ι D, ‖p‖ ≤ M → ∀ t : ℝ, 0 ≤ t →
      ∀ γ, LocalFlow.Arc (diagonal (value f)) p t γ → ‖γ t‖ ≤ B := by
  obtain ⟨R,hR⟩ := inward_sphere hd hf hi M hM
  let B := max R (max M (factor ι * M))
  have hm : M ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hb := hM.trans hm
  refine ⟨B,fun p hp t ht γ hg => ?_⟩
  have he (s : ℝ) (hs : s ∈ Icc 0 t) : ‖(γ s).2‖ ≤ M :=
    (arc_error hg ht hs).trans ((norm_snd_le p).trans hp)
  have h₀ : ‖euclid (γ 0).1‖^2 ≤ B^2 := by
    rw [hg.start]
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine (length_le _).trans ?_
    exact (mul_le_mul_of_nonneg_left ((norm_fst_le p).trans hp) (factor_nonneg ι)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  rw [Prod.norm_def]
  refine max_le ((le_length _).trans (le_of_sq_le_sq ?_ hb))
    ((he _ (right_mem_Icc.mpr ht)).trans hm)
  have hder (s : ℝ) (hs : s ∈ Icc 0 t) := arc_radius_deriv hg ht hs
  refine image_le_of_deriv_right_lt_deriv_boundary (B := fun _ => B^2) (B' := fun _ => 0)
    (a := 0) (b := t) (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hder s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    h₀ (fun _ => hasDerivAt_const _ _) ?_ (right_mem_Icc.mpr ht)
  intro s hs hh
  have hr : R ≤ ‖euclid (γ s).1‖ :=
    (le_max_left R _).trans (le_of_sq_le_sq hh.ge (norm_nonneg _))
  exact mul_neg_of_pos_of_neg (by norm_num) (hR _ (he s (Ico_subset_Icc_self hs)) hr)

end Polynomial
end Stability.Moments
