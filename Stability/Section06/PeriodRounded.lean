import Stability.Section06.PeriodPlane

/-! # Rounding a real polynomial in the first-derivative norm

The product rule gives a continuous multiplication map on pairs of
first jets. Compactness therefore turns the tolerance for a polynomial
times a coordinate into one uniform tolerance on the polynomial.
Only the constant case of the induction needs rational density. -/

noncomputable section
namespace Stability.Period.Routing
open Set Filter Topology
variable {ι : Type} [Fintype ι] {K : Set (Point ι)}

theorem eval_smooth (p : MvPolynomial ι ℝ) (x : Point ι) :
    ContDiffAt ℝ 1 (fun y => MvPolynomial.eval y p) x := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using
      (contDiffAt_const (c := a) (x := x) (𝕜 := ℝ) (n := 1))
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact hp.mul (by fun_prop)

private def productJet (w : Jet ι ℝ × Jet ι ℝ) : Jet ι ℝ :=
  (w.1.1 * w.2.1, w.1.1 • w.2.2 + w.2.1 • w.1.2)

private theorem productJet_cont : Continuous (productJet (ι := ι)) := by
  unfold productJet
  fun_prop

private theorem productJet_eq {x : Point ι} {f g : Point ι → ℝ}
    (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x) :
    productJet (jet f x,jet g x) = jet (fun y => f y * g y) x := by
  rw [jet,jet,jet,fderiv_fun_mul (hf.differentiableAt one_ne_zero)
    (hg.differentiableAt one_ne_zero)]
  rfl

theorem jet_add {x : Point ι} {f g : Point ι → ℝ}
    (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x) :
    jet (fun y => f y + g y) x = jet f x + jet g x := by
  rw [jet,fderiv_fun_add (hf.differentiableAt one_ne_zero)
    (hg.differentiableAt one_ne_zero)]
  rfl

private theorem jet_cont {f : Point ι → ℝ} {x : Point ι} (h : ContDiffAt ℝ 1 f x) :
    ContinuousAt (jet f) x :=
  h.continuousAt.prodMk_nhds (h.continuousAt_fderiv one_ne_zero)

theorem round_poly (hk : IsCompact K) (P : MvPolynomial ι ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ Q : MvPolynomial ι ℚ, Close K ε (fun x => MvPolynomial.eval x P) (read Q) := by
  induction P using MvPolynomial.induction_on generalizing ε with
  | C a =>
    obtain ⟨q,hq⟩ := exists_rat_near a he
    refine ⟨MvPolynomial.C q,?_⟩
    have hr : read (MvPolynomial.C q : MvPolynomial ι ℚ) = fun _ => (q:ℝ) := by
      funext x
      simp [read]
    rw [hr]
    intro x _
    simp [jet,Prod.dist_eq,Real.dist_eq,hq]
  | add p q hp hq =>
    obtain ⟨P,hP⟩ := hp (half_pos he)
    obtain ⟨Q,hQ⟩ := hq (half_pos he)
    refine ⟨P+Q,?_⟩
    have hr : read (P+Q) = fun y => read P y + read Q y := by funext y; simp [read]
    rw [hr]
    intro x hx
    simp only [map_add]
    rw [jet_add (eval_smooth p x) (eval_smooth q x),
      jet_add (read_smooth P x) (read_smooth Q x)]
    exact lt_of_le_of_lt (dist_add_add_le ..)
      (by simpa only [add_halves] using add_lt_add (hP x hx) (hQ x hx))
  | mul_X p i hp =>
    let f : Point ι → ℝ := fun y => MvPolynomial.eval y p
    let g : Point ι → ℝ := fun y => y i
    have hg (x) : ContDiffAt ℝ 1 g x := by unfold g; fun_prop
    have hJ : ContinuousOn (fun x => (jet f x,jet g x)) K := by
      intro x _
      exact ContinuousAt.continuousWithinAt
        ((jet_cont (eval_smooth p x)).prodMk_nhds (jet_cont (hg x)))
    obtain ⟨δ,hδ,ht⟩ := compact_transfer (A := fun _ => True) (g := productJet)
      (hk.image_of_continuousOn hJ) (fun _ _ => Eventually.of_forall fun _ => trivial)
      (fun _ _ => productJet_cont.continuousAt) he
    obtain ⟨P,hP⟩ := hp hδ
    refine ⟨P * MvPolynomial.X i,?_⟩
    have hr : read (P * MvPolynomial.X i) = fun y => read P y * g y := by
      funext y
      simp [read,g]
    rw [hr]
    intro x hx
    simp only [map_mul,MvPolynomial.eval_X]
    have hh := (ht (jet f x,jet g x) ⟨x,hx,rfl⟩ (jet (read P) x,jet g x)
      (by rw [Prod.dist_eq,dist_self,max_lt_iff]; exact ⟨hP x hx,hδ⟩)).2
    rw [productJet_eq (eval_smooth p x) (hg x),productJet_eq (read_smooth P x) (hg x)] at hh
    exact hh

end Stability.Period.Routing

