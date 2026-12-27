import Mathlib

/-! # Exact transverse recovery for Lemma 6.2

A section is parametrized by a longitudinal variable and a point of a
convex transverse rectangle. For a prescribed true code we find the
unique preimage inside that rectangle. The inverse depends smoothly
on the longitudinal variable wherever the two uniform bounds hold. -/
noncomputable section
namespace Stability.Period.Section
open Metric Set Filter Topology
open scoped NNReal ContDiff

abbrev E := Fin 2 → ℝ
variable {T : Set ℝ} {R : Set E} {e : ℝ × E → E} {r t : ℝ} {a x y : E}

def code (e : ℝ × E → E) (t : ℝ) (z : E) := z + e (t,z)

structure Control (T : Set ℝ) (R : Set E) (e : ℝ × E → E) (r : ℝ) : Prop where
  time : IsOpen T
  box : IsOpen R
  convex : Convex ℝ R
  radius : 0 < r
  smooth : ∀ t ∈ T, ∀ z ∈ R, ContDiffAt ℝ 1 e (t,z)
  small : ∀ t ∈ T, ∀ z ∈ R, ‖e (t,z)‖ < r/2
  slope : ∀ t ∈ T, ∀ z ∈ R, ‖fderiv ℝ (fun v => e (t,v)) z‖ ≤ 1/2

namespace Control
variable (h : Control T R e r)
include h

theorem lip (ht : t ∈ T) : LipschitzOnWith (1/2) (fun v => e (t,v)) R := by
  apply h.convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
  · intro z hz
    exact ((h.smooth t ht z hz).differentiableAt one_ne_zero).comp (f := fun v : E => (t,v)) z
      (by fun_prop)
  · intro z hz
    exact_mod_cast h.slope t ht z hz

theorem unique (ht : t ∈ T) (hx : x ∈ R) (hy : y ∈ R) (he : code e t x = code e t y) :
    x = y := by
  have hm := (h.lip ht).dist_le_mul x hx y hy
  have he' : e (t,x) - e (t,y) = y - x := by
    unfold code at he
    linear_combination (norm := abel) he
  rw [dist_eq_norm,he',← dist_eq_norm,dist_comm y x] at hm
  norm_num at hm
  exact dist_eq_zero.mp (by linarith [dist_nonneg (x := x) (y := y)])

theorem point (ht : t ∈ T) (ha : closedBall a r ⊆ R) :
    ∃ x ∈ R, code e t x = a ∧ dist x a < r/2 := by
  let g := fun z => a - e (t,z)
  have hb (z) (hz : z ∈ closedBall a r) : dist (g z) a < r/2 := by
    simpa [g,dist_eq_norm] using h.small t ht z (ha hz)
  have hg : MapsTo g (closedBall a r) (closedBall a r) :=
    fun z hz => mem_closedBall.mpr ((hb z hz).le.trans (half_le_self h.radius.le))
  have hc : ContractingWith (1/2) (hg.restrict g _ _) := by
    refine ⟨by norm_num,?_⟩
    intro x y
    change edist (g x) (g y) ≤ _
    rw [show edist (g x) (g y) = edist (e (t,x)) (e (t,y)) by
      rw [edist_dist,edist_dist,dist_eq_norm,dist_eq_norm]
      congr 1
      rw [show g x - g y = -(e (t,x) - e (t,y)) by unfold g; abel,norm_neg]]
    exact h.lip ht (ha x.2) (ha y.2)
  obtain ⟨x,hx,hf,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete hg hc
    (mem_closedBall_self h.radius.le) (edist_ne_top _ _)
  have he : g x = x := hf
  exact ⟨x,ha hx,(sub_eq_iff_eq_add.mp he).symm,he ▸ hb x hx⟩

def aug (e : ℝ × E → E) (p : ℝ × E) := (p.1,code e p.1 p.2)

/-- Invertibility only requires control of the transverse derivative. -/
theorem invertible (ht : t ∈ T) (hx : x ∈ R) :
    ∃ L : (ℝ × E) ≃L[ℝ] (ℝ × E), HasFDerivAt (aug e) (L : (ℝ × E) →L[ℝ] (ℝ × E)) (t,x) := by
  let D := fderiv ℝ e (t,x)
  have he : HasFDerivAt e D (t,x) := ((h.smooth t ht x hx).differentiableAt one_ne_zero).hasFDerivAt
  let I := ContinuousLinearMap.inr ℝ ℝ E
  have hi : HasFDerivAt (fun v : E => (t,v)) I x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have hd : ‖D.comp I‖ ≤ 1/2 := by
    rw [← (he.comp x hi).fderiv]
    exact h.slope t ht x hx
  let A := (ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E + D)
  have hh : HasFDerivAt (aug e) A (t,x) := hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add he)
  have inj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    rintro ⟨u,v⟩ hz
    have hu : u = 0 := congrArg Prod.fst hz
    subst u
    have hv : v + D (0,v) = 0 := congrArg Prod.snd hz
    have hn : ‖D (0,v)‖ ≤ 1/2*‖v‖ := (D.comp I).le_of_opNorm_le hd v
    rw [show D (0,v) = -v by exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hv),
      norm_neg] at hn
    have : v = 0 := norm_le_zero_iff.mp (by linarith)
    rw [this]
    rfl
  have surj := (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp inj
  exact ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr surj),hh⟩

theorem branch {v : ℝ → E} (hv : ∀ s ∈ T, v s ∈ R ∧ code e s (v s) = a)
    (ht : t ∈ T) : ContDiffAt ℝ 1 v t := by
  obtain ⟨L,hL⟩ := h.invertible ht (hv t ht).1
  have hs : ContDiffAt ℝ 1 (aug e) (t,v t) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.add (h.smooth t ht _ (hv t ht).1))
  let g := hs.localInverse hL one_ne_zero
  have hg : ContDiffAt ℝ 1 g (aug e (t,v t)) := hs.to_localInverse hL one_ne_zero
  have he : g (aug e (t,v t)) = (t,v t) := hs.localInverse_apply_image hL one_ne_zero
  have hi : ∀ᶠ z in 𝓝 (aug e (t,v t)), aug e (g z) = z :=
    (hs.hasStrictFDerivAt' hL one_ne_zero).eventually_right_inverse
  rw [show aug e (t,v t) = (t,a) from Prod.ext rfl (hv t ht).2] at hg he hi
  have hh : ContDiffAt ℝ 1 (fun s => (g (s,a)).2) t :=
    (hg.comp (f := fun s : ℝ => (s,a)) t (by fun_prop)).snd
  apply hh.congr_of_eventuallyEq
  have h₀ : (g (t,a)).2 ∈ R := by rw [he]; exact (hv t ht).1
  have h₁ := hh.continuousAt.eventually (h.box.eventually_mem h₀)
  have h₂ := (show ContinuousAt (fun s : ℝ => (s,a)) t by fun_prop).eventually hi
  filter_upwards [h.time.eventually_mem ht,h₁,h₂] with s hs hz hi
  apply h.unique hs (hv s hs).1 hz
  have he₁ : (g (s,a)).1 = s := congrArg Prod.fst hi
  have he₂ : code e (g (s,a)).1 (g (s,a)).2 = a := congrArg Prod.snd hi
  rw [he₁] at he₂
  exact (hv s hs).2.trans he₂.symm

/-- For each true pair with the stated margin there is a single
section through the whole tube, with a uniform margin and no drift. -/
theorem recover (ha : closedBall a r ⊆ R) :
    ∃ v : ℝ → E, ∀ t ∈ T, ContDiffAt ℝ 1 v t ∧ v t ∈ R ∧ dist (v t) a < r/2 ∧
      code e t (v t) = a ∧ ∀ z ∈ R, code e t z = a → z = v t := by
  choose! v hv using fun t (ht : t ∈ T) => h.point ht ha
  have hh (s) (hs : s ∈ T) := And.intro (hv s hs).1 (hv s hs).2.1
  exact ⟨v,fun t ht => ⟨h.branch hh ht,(hv t ht).1,(hv t ht).2.2,(hv t ht).2.1,
    fun _ hz he => h.unique ht hz (hv t ht).1 (he.trans (hv t ht).2.1.symm)⟩⟩

/-- If the chart field annihilates the recovered codes, the inverse
section is an integral curve in longitudinal time. -/
theorem tangent {v : ℝ → E} (hv : ∀ s ∈ T, v s ∈ R ∧ code e s (v s) = a)
    (ht : t ∈ T) (w : ℝ × E) (hw : 0 < w.1)
    (hc : fderiv ℝ (fun p : ℝ × E => code e p.1 p.2) (t,v t) w = 0) :
    HasDerivAt (fun s => (s,v s)) (w.1⁻¹ • w) t := by
  obtain ⟨L,hL⟩ := h.invertible ht (hv t ht).1
  have he : DifferentiableAt ℝ (fun p : ℝ × E => code e p.1 p.2) (t,v t) :=
    differentiableAt_snd.add ((h.smooth t ht _ (hv t ht).1).differentiableAt one_ne_zero)
  have hw' : L w = (w.1,0) := by
    have hx := hL.unique (hasFDerivAt_fst.prodMk he.hasFDerivAt)
    change (L : (ℝ × E) →L[ℝ] (ℝ × E)) w = _
    rw [hx]
    exact Prod.ext rfl hc
  have hd := (hasDerivAt_id' t).prodMk
    ((h.branch hv ht).differentiableAt one_ne_zero).hasDerivAt
  have hd' := hL.comp_hasDerivAt t hd
  have hm : HasDerivAt (aug e ∘ (fun s => (s,v s))) (1,(0:E)) t := by
    apply ((hasDerivAt_id' t).prodMk (hasDerivAt_const t a)).congr_of_eventuallyEq
    filter_upwards [h.time.eventually_mem ht] with s hs
    exact Prod.ext rfl (hv s hs).2
  have heq : (1,deriv v t) = w.1⁻¹ • w := by
    apply L.injective
    rw [map_smul,hw']
    simpa [Prod.smul_mk,inv_mul_cancel₀ hw.ne'] using hd'.unique hm
  exact heq ▸ hd

end Control
end Stability.Period.Section
