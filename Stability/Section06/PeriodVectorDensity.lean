import Stability.Section06.PeriodRounded

/-! # Simultaneous approximation of the free coordinates

Each coordinate is approximated with tolerance `ε/2`. The supremum
norm on the output controls the error on values and also the operator
norm of the derivative error, with no dimension factor. -/

noncomputable section
namespace Stability.Period.Routing
open Set Filter Topology
variable {ι : Type} [Fintype ι] {K : Set (Point ι)}

theorem close_of_components {κ : Type} [Fintype κ] {f g : Point ι → Point κ}
    (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) (hg : ∀ x ∈ K, ContDiffAt ℝ 1 g x)
    {ε : ℝ} (he : 0 < ε)
    (h : ∀ i, Close K (ε/2) (fun x => f x i) (fun x => g x i)) :
    Close K ε f g := by
  intro x hx
  have hc (i : κ) := h i x hx
  simp only [jet,Prod.dist_eq,max_lt_iff] at hc ⊢
  simp only [dist_eq_norm] at hc ⊢
  refine ⟨(pi_norm_lt_iff he).mpr (fun i => (hc i).1.trans (half_lt_self he)),?_⟩
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (half_pos he).le ?_)
    (half_lt_self he)
  intro v
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (half_pos he).le (norm_nonneg v))).mpr ?_
  intro i
  have hh := (hc i).2
  rw [fderiv_apply ((hf x hx).differentiableAt one_ne_zero),
    fderiv_apply ((hg x hx).differentiableAt one_ne_zero)] at hh
  let L : Point ι →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp (fderiv ℝ f x) -
    (ContinuousLinearMap.proj i).comp (fderiv ℝ g x)
  exact (L.le_opNorm v).trans (mul_le_mul_of_nonneg_right hh.le (norm_nonneg _))

theorem dense_of_scalar (_hk : IsCompact K)
    (h : ∀ f : Point ι → ℝ, (∀ x ∈ K, ContDiffAt ℝ 1 f x) →
      ∀ ε > 0, ∃ Q : MvPolynomial ι ℚ, Close K ε f (read Q)) : Dense K := by
  intro f hf ε he
  choose Q hQ using fun i : Coord => h (fun x => f x i)
    (fun x hx => contDiffAt_pi.mp (hf x hx) i) _ (half_pos he)
  exact ⟨Q,close_of_components hf (fun x _ => contDiffAt_pi.mpr
    (fun i => read_smooth (Q i) x)) he hQ⟩

theorem dense_of_real_polynomials (hk : IsCompact K)
    (h : ∀ f : Point ι → ℝ, (∀ x ∈ K, ContDiffAt ℝ 1 f x) →
      ∀ ε > 0, ∃ P : MvPolynomial ι ℝ,
        Close K ε f (fun x => MvPolynomial.eval x P)) : Dense K := by
  apply dense_of_scalar hk
  intro f hf ε he
  obtain ⟨P,hP⟩ := h f hf _ (half_pos he)
  obtain ⟨Q,hQ⟩ := round_poly hk P (half_pos he)
  refine ⟨Q,fun x hx => ?_⟩
  exact lt_of_le_of_lt (dist_triangle _ _ _)
    (by simpa only [add_halves] using add_lt_add (hP x hx) (hQ x hx))

end Stability.Period.Routing

