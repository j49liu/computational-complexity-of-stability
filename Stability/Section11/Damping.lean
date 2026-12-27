import Stability.Section11.Nonpolynomial
import Stability.Section11.Endpoint
import Plane.PoleRaysClock

/-! ## Gaussian damping in Corollary 11.1

The field is defined in the decoder's product coordinates. Its speed
uses the sum of squares in all physical coordinates. -/
noncomputable section
namespace Stability.Damping
open Plane Pad Power LocalFlow Endpoint Filter Topology Real
variable {n : ℕ} {F : Space n → Space n} {K : ℝ}

def weight (x : Space n) := exp (-squared x)
def damp (F : Space n → Space n) (x : Space n) := weight x • F x

theorem smooth : ContDiff ℝ 1 (weight (n := n)) := by
  unfold weight squared
  fun_prop

theorem pos (x : Space n) : 0 < weight x := exp_pos _

theorem zero (x : Space n) : damp F x = 0 ↔ F x = 0 := by
  simp [damp,(pos x).ne']

theorem derivative (hf : HasFDerivAt (𝕜 := ℝ) F 0 0) (hz : F 0 = 0) :
    HasFDerivAt (𝕜 := ℝ) (damp F) 0 0 := by
  have h := ((smooth (n := n)).differentiable one_ne_zero 0).hasFDerivAt.smul hf
  simpa [hz] using! h

theorem bound (x : Space n) : ‖x‖ ≤ radius x := by
  apply le_sqrt_of_sq_le
  simpa only [eval_energy,LinearIsometryEquiv.norm_map] using norm_le_energy ((sep n).symm x)

theorem stability (hf : ContDiff ℝ 1 F) (hz : F 0 = 0) :
    (ODE.LS (damp F) ↔ ODE.LS F) ∧ (ODE.LAS (damp F) ↔ ODE.LAS F) ∧
    (ODE.GAS (damp F) ↔ ODE.GAS F) := by
  have hg : LocallyLipschitz (damp F) := (smooth.smul hf).locallyLipschitz
  have hg₀ := (zero (F := F) 0).mpr hz
  have hr := (speed_change hf.locallyLipschitz hz hg hg₀ smooth.continuous pos
    (fun _ => rfl)).1.symm
  have ha := realizes_lip hf.locallyLipschitz hz
  have hb := realizes_lip hg hg₀
  exact ⟨hb.ls.symm.trans (hr.ls.trans ha.ls),hb.las.symm.trans (hr.las.trans ha.las),
    hb.gas.symm.trans (hr.gas.trans ha.gas)⟩

theorem restricted (hf : ContDiff ℝ 1 F) (h : Restricted K F) : Restricted K (damp F) := by
  have hz : F 0 = 0 := (h.1 0).mpr rfl
  have hg : LocallyLipschitz (damp F) := (smooth.smul hf).locallyLipschitz
  have hg₀ := (zero (F := F) 0).mpr hz
  have hr := (speed_change hf.locallyLipschitz hz hg hg₀ smooth.continuous pos
    (fun _ => rfl)).1.backward
  have ha := realizes_lip hf.locallyLipschitz hz
  have hb := realizes_lip hg hg₀
  refine ⟨fun x => (zero x).trans (h.1 x),derivative h.2.1 hz,fun x => ?_⟩
  let g := evolution_lip hg hg₀
  obtain ⟨γ,hγ⟩ := (h.2.2 x).1
  have he (t : ℝ) (ht : 0 ≤ t) (hl : g.live x t) : radius (g.run x t) ≤ K * radius x := by
    obtain ⟨s,hs,_,he⟩ := hr x t ht hl
    change radius ((evolution_lip hg hg₀).run x t) ≤ _
    rw [← he,(ha.maximal x γ hγ s hs).2]
    exact (h.2.2 x).2 γ hγ s hs
  have hall := g.continuation x (K * radius x) (fun t ht hl => (bound _).trans (he _ ht hl))
  refine ⟨⟨_,hb.solve x hall⟩,fun y hy t ht => ?_⟩
  rw [← (hb.maximal x y hy t ht).2]
  exact he _ ht (hall t ht)

theorem list_stability {e : ℕ} (hz : Poly.All n e) :
    let F := Poly.field n e
    (ODE.LS (damp F) ↔ ODE.LS F) ∧ (ODE.LAS (damp F) ↔ ODE.LAS F) ∧
    (ODE.GAS (damp F) ↔ ODE.GAS F) :=
  stability (Endpoint.Code.realization (Poly.decode n e)).smooth hz

theorem coordinates (l : Poly.Table n) : PolynomialField (Poly.eval l) := by
  intro i
  induction l with
  | nil => exact ⟨0,by cases i <;> simp [Poly.eval,component]⟩
  | cons a l ih =>
    obtain ⟨P,hP⟩ := ih
    let X : Axis n → MvPolynomial (Axis n) ℝ := MvPolynomial.X
    let m := X (.inl 0)^a.1.1.1 * X (.inl 1)^a.1.1.2 *
      ∏ j, X (.inr j)^a.1.2 j
    refine ⟨m * MvPolynomial.C (component i (Power.read a.2)) + P,fun x => ?_⟩
    rw [map_add,← hP]
    cases i <;> simp [Poly.eval,component,m,X,monomial,Pad.split,map_prod]

theorem sq_scale (x : Space n) (t : ℝ) : squared (t • x) = t^2 * squared x := by
  simp [squared,mul_pow,Finset.mul_sum]

private theorem along (i : Axis n) (hF : PolynomialField F) (x : Space n) :
    ∃ p : Polynomial ℝ, ∀ t : ℝ, p.eval t = component i (F (t • x)) := by
  obtain ⟨P,hP⟩ := hF i
  obtain ⟨p,h⟩ := Nonexpansion.ray (fun j => component j x) P
  refine ⟨p,fun t => ?_⟩
  rw [h,← hP]
  rfl

theorem vanishes (hF : PolynomialField F) (x : Space n) (hx : x ≠ 0) (i : Axis n) :
    Tendsto (fun t : ℝ => component i (damp F (t • x))) atTop (𝓝 0) := by
  obtain ⟨p,hp⟩ := along i hF x
  have he (t : ℝ) : component i (damp F (t • x)) =
      p.eval t / exp (t^2 * squared x) := by
    rw [hp,div_eq_mul_inv,← exp_neg,mul_comm,← sq_scale]
    cases i <;> rfl
  have hs : 0 < squared x := (sq_pos_of_pos (norm_pos_iff.mpr hx)).trans_le (by
    simpa only [eval_energy,LinearIsometryEquiv.norm_map,squared] using
      norm_le_energy ((sep n).symm x))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    _ (tendsto_zero_iff_norm_tendsto_zero.mp p.tendsto_div_exp_atTop)
  filter_upwards [eventually_ge_atTop (1 / squared x)] with t ht
  have ht₀ : 0 ≤ t := (by positivity : (0:ℝ) ≤ 1 / squared x).trans ht
  have ht₁ : t ≤ t^2 * squared x := by
    nlinarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ hs).mp ht) ht₀]
  simp only [he,norm_div,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (exp_pos _) (exp_le_exp.mpr ht₁)

theorem not_polynomial (hF : PolynomialField F) (hz : F 0 = 0) (hn : F ≠ 0) :
    ¬ PolynomialField (damp F) := by
  intro h
  apply hn
  funext x
  by_cases hx : x = 0
  · exact hx.symm ▸ hz
  have he (i : Axis n) : component i (damp F x) = 0 := by
    obtain ⟨p,hp⟩ := along i h x
    have hl := vanishes hF x hx i
    simp_rw [← hp] at hl
    have hd : p.degree ≤ 0 := by
      by_contra! hd
      obtain ⟨t,ht,ht'⟩ := ((p.abs_tendsto_atTop hd).eventually (eventually_gt_atTop 1)
        |>.and (hl.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by norm_num)))).exists
      exact ht.not_ge ht'.le
    have he := show p.eval 1 = p.eval 0 by rw [Polynomial.eq_C_of_degree_le_zero hd]; simp
    rw [hp,hp,one_smul,zero_smul,(zero 0).mpr hz] at he
    exact he.trans (by cases i <;> rfl)
  apply (zero (F := F) x).mp
  exact Prod.ext (funext fun j => he (.inl j)) (funext fun j => he (.inr j))

theorem promised {e : ℕ} (h : Restricted K (Poly.field n e)) :
    ¬ PolynomialField (damp (Poly.field n e)) ∧ Restricted K (damp (Poly.field n e)) := by
  refine ⟨not_polynomial (coordinates _) ((h.1 0).mpr rfl) ?_,
    restricted (Endpoint.Code.realization (Poly.decode n e)).smooth h⟩
  intro he
  have hzero := (h.1 ((fun _ => 1),0)).mp (by rw [he]; rfl)
  have := congrArg (fun p : Space n => p.1 0) hzero
  norm_num at this

end Stability.Damping
