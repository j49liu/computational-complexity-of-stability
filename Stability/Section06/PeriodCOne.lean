import Stability.Section06.PeriodEstimate
import Stability.Section06.PeriodKernel
import Stability.Section06.PeriodMollify
import Stability.Section06.PeriodRounded
import Stability.Section06.PeriodVectorDensity

/-! Rational polynomials are dense in C¹ on an arbitrary compact
set when the input is C¹ on a neighborhood. We approximate the
convolution kernel uniformly on the difference of two compacts.
The derivative falls on the compactly supported smooth factor. -/
noncomputable section
namespace Stability.Period.Routing
open Set Filter Topology MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped Convolution Pointwise
variable {ι : Type} [Fintype ι] {K : Set (Point ι)}

theorem approximate_scalar (hk : IsCompact K) (f : Point ι → ℝ)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) (ε : ℝ) (he : 0 < ε) :
    ∃ Q : MvPolynomial ι ℚ, Close K ε f (read Q) := by
  obtain ⟨g,hg,hs,heq⟩ := cutoff hk hf
  have h : 0 < ε/3 := by positivity
  let μ : Measure (Point ι) := Measure.addHaar
  obtain ⟨φ,hφ,h₁⟩ := mollify hk μ hg hs h
  obtain ⟨δ,hδ,hest⟩ := perturb_kernel (K := K) μ hg hs h
  have hcomp : IsCompact (K - tsupport g) := by
    have hh := (hk.prod (show IsCompact (tsupport g) from hs)).image
      (continuous_fst.sub continuous_snd)
    have he : K - tsupport g = (fun p : Point ι × Point ι => p.1-p.2) '' (K ×ˢ tsupport g) := by
      ext z
      constructor
      · rintro ⟨x,hx,y,hy,rfl⟩
        exact ⟨(x,y),⟨hx,hy⟩,rfl⟩
      rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
      exact sub_mem_sub hx hy
    rwa [he]
  obtain ⟨P,hP⟩ := polynomial_kernel hcomp hφ hδ
  have h₂ := hest φ _ hφ P.continuous_eval hP
  obtain ⟨Q,hQ⟩ := convolution_poly μ P hg.continuous hs
  rw [hQ] at h₂
  obtain ⟨R,h₃⟩ := round_poly hk Q h
  refine ⟨R,fun x hx => ?_⟩
  have hfg : jet f x = jet g x :=
    Prod.ext (heq x hx).eq_of_nhds (heq x hx).fderiv_eq
  rw [hfg]
  exact lt_of_le_of_lt (dist_triangle _ (jet (φ ⋆[lsmul ℝ ℝ, μ] g) x) _)
    (lt_of_lt_of_eq (add_lt_add (h₁ x hx)
      ((dist_triangle _ (jet (fun y => MvPolynomial.eval y Q) x) _).trans_lt
        (add_lt_add (h₂ x hx) (h₃ x hx)))) (by ring))

theorem dense (hk : IsCompact K) : Dense K :=
  dense_of_scalar hk (approximate_scalar hk)

end Stability.Period.Routing
