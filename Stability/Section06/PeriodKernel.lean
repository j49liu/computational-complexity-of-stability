import Stability.Section06.PeriodPlane
import Mathlib.Analysis.Convolution
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! # Real polynomial kernels on compact sets

Convolving a polynomial with a continuous, compactly supported function
gives another polynomial. The induction step for multiplication by a
coordinate uses the convolutions against f(t) and tᵢ f(t). -/
noncomputable section
namespace Stability.Period.Routing
open MeasureTheory
open scoped Convolution

variable {ι : Type}

private def polynomialMap (ι : Type) : MvPolynomial ι ℝ →ₐ[ℝ] C(Point ι, ℝ) where
  toFun P := ⟨fun x => MvPolynomial.eval x P,P.continuous_eval⟩
  map_zero' := ContinuousMap.ext (fun x => map_zero (MvPolynomial.eval x))
  map_one' := ContinuousMap.ext (fun x => map_one (MvPolynomial.eval x))
  map_add' P Q := ContinuousMap.ext (fun x => map_add (MvPolynomial.eval x) P Q)
  map_mul' P Q := ContinuousMap.ext (fun x => map_mul (MvPolynomial.eval x) P Q)
  commutes' a := ContinuousMap.ext (fun _ => MvPolynomial.eval_C a)

theorem polynomial_kernel {S : Set (Point ι)} (hs : IsCompact S)
    {φ : Point ι → ℝ} (hc : Continuous φ) {ε : ℝ} (he : 0 < ε) :
    ∃ P : MvPolynomial ι ℝ, ∀ x ∈ S, |φ x - MvPolynomial.eval x P| < ε := by
  have hsep : (polynomialMap ι).range.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
    refine ⟨(polynomialMap ι (MvPolynomial.X i) : Point ι → ℝ),
      ⟨_,⟨MvPolynomial.X i,rfl⟩,rfl⟩,?_⟩
    change MvPolynomial.eval x (MvPolynomial.X i) ≠ MvPolynomial.eval y (MvPolynomial.X i)
    simpa only [MvPolynomial.eval_X] using hi
  obtain ⟨g,hg,ha⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      hsep ⟨φ,hc⟩ hs he
  obtain ⟨P,rfl⟩ := (polynomialMap ι).mem_range.mp hg
  refine ⟨P,fun x hx => ?_⟩
  rw [abs_sub_comm,← Real.norm_eq_abs]
  exact ha x hx

variable [Fintype ι]

private theorem poly_integrable (μ : Measure (Point ι)) [IsFiniteMeasureOnCompacts μ]
    (P : MvPolynomial ι ℝ) (x : Point ι)
    {f : Point ι → ℝ} (hc : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun t => MvPolynomial.eval (x-t) P * f t) μ := by
  have h : Continuous (fun t => MvPolynomial.eval (x-t) P) :=
    P.continuous_eval.comp (continuous_const.sub continuous_id)
  exact (h.mul hc).integrable_of_hasCompactSupport
    (hs.mul_left (f := fun t => MvPolynomial.eval (x-t) P))

private theorem poly_integral (μ : Measure (Point ι)) [IsFiniteMeasureOnCompacts μ]
    (P : MvPolynomial ι ℝ) {f : Point ι → ℝ} (hc : Continuous f) (hs : HasCompactSupport f) :
    ∃ Q : MvPolynomial ι ℝ, ∀ x : Point ι,
      (∫ t, MvPolynomial.eval (x-t) P * f t ∂μ) = MvPolynomial.eval x Q := by
  induction P using MvPolynomial.induction_on generalizing f with
  | C a =>
    refine ⟨MvPolynomial.C (∫ t, a * f t ∂μ),fun x => ?_⟩
    simp only [MvPolynomial.eval_C]
  | add P Q hp hq =>
    obtain ⟨A,ha⟩ := hp hc hs
    obtain ⟨B,hb⟩ := hq hc hs
    refine ⟨A+B,fun x => ?_⟩
    simp only [map_add,add_mul]
    rw [integral_add (poly_integrable μ P x hc hs) (poly_integrable μ Q x hc hs),ha,hb]
  | mul_X P i hp =>
    let g := fun t : Point ι => t i * f t
    have hg : Continuous g := (continuous_apply i).mul hc
    have hgs : HasCompactSupport g := hs.mul_left (f := fun t => t i)
    obtain ⟨A,ha⟩ := hp hc hs
    obtain ⟨B,hb⟩ := hp hg hgs
    refine ⟨MvPolynomial.X i * A - B,fun x => ?_⟩
    have h (t : Point ι) : MvPolynomial.eval (x-t) (P * MvPolynomial.X i) * f t =
        x i * (MvPolynomial.eval (x-t) P * f t) - MvPolynomial.eval (x-t) P * g t := by
      simp only [map_mul,MvPolynomial.eval_X,Pi.sub_apply,g]
      ring
    simp_rw [h]
    rw [integral_sub ((poly_integrable μ P x hc hs).const_mul (x i))
        (poly_integrable μ P x hg hgs),integral_const_mul,ha,hb,map_sub,map_mul,
      MvPolynomial.eval_X]

theorem convolution_poly (μ : Measure (Point ι)) [μ.IsAddHaarMeasure] [μ.IsNegInvariant]
    (P : MvPolynomial ι ℝ) {f : Point ι → ℝ} (hc : Continuous f) (hs : HasCompactSupport f) :
    ∃ Q : MvPolynomial ι ℝ,
      ((fun x => MvPolynomial.eval x P) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) =
        (fun x => MvPolynomial.eval x Q) := by
  obtain ⟨Q,hQ⟩ := poly_integral μ P hc hs
  refine ⟨Q,funext fun x => ?_⟩
  rw [convolution_lsmul_swap]
  exact hQ x

end Stability.Period.Routing
