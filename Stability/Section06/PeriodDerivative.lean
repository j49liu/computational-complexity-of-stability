import Stability.Section06.PeriodCross

/-! # Differentiating the rational functions of Lemma 6.1

The derivative is computed on an open neighborhood of each point of
the compact set. The symbolic quotient rule therefore gives a single
pair of rational polynomials for each partial derivative. -/
noncomputable section
namespace Stability.Period.Routing
open Filter Topology Routing.Cross

private theorem line_derivative (p : Poly) (x : U) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => read p (x + t • Pi.single i 1))
      (read (MvPolynomial.pderiv i p) x) 0 := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [read,MvPolynomial.eval₂Hom_C,MvPolynomial.pderiv_C,map_zero]
    exact hasDerivAt_const _ _
  | add p q hp hq => simpa only [read,map_add] using hp.fun_add hq
  | mul_X p j hp =>
    have hx : HasDerivAt (fun t : ℝ => (x + t • (Pi.single i 1 : U)) j)
        (read (MvPolynomial.pderiv i (MvPolynomial.X j)) x) 0 := by
      by_cases he : j = i
      · subst j
        simpa [read] using! (hasDerivAt_id' (0:ℝ)).const_add (x i)
      simp [MvPolynomial.pderiv_X_of_ne he,read,Pi.single_eq_of_ne he]
      exact hasDerivAt_const _ _
    convert! hp.fun_mul hx using 1
    · simp [read]
    simp [read]
    ring

theorem read_partial (p : Poly) (x : U) (i : Fin 3) :
    fderiv ℝ (read p) x (Pi.single i 1) = read (MvPolynomial.pderiv i p) x := by
  let g := fun t : ℝ => x + t • (Pi.single i 1 : U)
  have hg : HasDerivAt g (Pi.single i 1) 0 := by
    simpa [g] using! ((hasDerivAt_id' (0:ℝ)).smul_const (Pi.single i 1 : U)).const_add x
  have he := (((read_smooth p (g 0)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
    (0:ℝ) hg).unique (line_derivative p x i)
  simpa [g] using he

variable {K : Set U}

theorem Regular.partial {f : U → ℝ} (h : Regular K f) (i : Fin 3) :
    Regular K (fun x => fderiv ℝ f x (Pi.single i 1)) := by
  obtain ⟨p,d,hp⟩ := h
  refine ⟨MvPolynomial.pderiv i p * d - p * MvPolynomial.pderiv i d,d^2,?_⟩
  intro x hx
  filter_upwards [eventually_eventually_nhds.mpr (hp x hx)] with y hy
  have hd := hy.self_of_nhds.1
  have he : f * read d =ᶠ[𝓝 y] read p := hy.mono (fun _ hu => hu.2)
  have hf : Regular {y} f := ⟨p,d,by rintro _ rfl; exact hy⟩
  have ht := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_mul ((hf.smooth (Set.mem_singleton _)).differentiableAt one_ne_zero)
    ((read_smooth d y).differentiableAt one_ne_zero)] at ht
  have hh := congrArg (fun l : Form => l (Pi.single i 1)) ht
  simp only [add_apply,smul_apply,smul_eq_mul,
    read_partial d,read_partial p] at hh
  have hval := hy.self_of_nhds.2
  change f y * read d y = read p y at hval
  refine ⟨by simpa only [read,map_pow] using pow_ne_zero 2 hd,?_⟩
  simp only [read,map_sub,map_mul,map_pow]
  unfold read at hval hh
  linear_combination MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) y d * hh -
    MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) y (MvPolynomial.pderiv i d) * hval

theorem Regular.vector_partial {J : Type} [Fintype J] {F : U → Point J}
    (h : ∀ j, Regular K (fun x => F x j)) (j : J) (i : Fin 3) :
    Regular K (fun x => fderiv ℝ F x (Pi.single i 1) j) := by
  obtain ⟨p,d,hp⟩ := (h j).partial i
  refine ⟨p,d,fun x hx => ?_⟩
  have hs : ContDiffAt ℝ 1 F x := contDiffAt_pi.mpr fun j => (h j).smooth hx
  filter_upwards [hp x hx,hs.eventually (by simp)] with y hy hd
  rw [fderiv_apply (hd.differentiableAt one_ne_zero)] at hy
  exact hy

end Stability.Period.Routing
