import Stability.Section06.PeriodSegmentConnections

/-! # Straight arms between a site and a narrow connection

At each height we scale the transverse rectangle about its own center.
The terminal arm uses the arrival coordinates. Reading the height and
undoing the scaling gives smooth left inverses on both arms. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Stack Angle Routing.Cross
open Stability.Period.Section (E)
open Stability.Period.Routing.Chart.Tube (Box)
open scoped ContDiff

variable {b : ℕ} {R δ t : ℝ} {e : Move b} {o c : E}

def taper (δ t : ℝ) := 1 + (δ-1)*Real.smoothTransition (48*t+3)

theorem taper_first (ht : t ≤ -1/16) : taper δ t = 1 := by
  simp [taper,Real.smoothTransition.zero_of_nonpos (show 48*t+3 ≤ 0 by linarith)]

theorem taper_last (ht : -1/24 ≤ t) : taper δ t = δ := by
  rw [taper,Real.smoothTransition.one_of_one_le (show 1 ≤ 48*t+3 by linarith)]
  ring

theorem taper_pos (h : 0 < δ) (t : ℝ) : 0 < taper δ t := by
  unfold taper
  rcases le_total δ 1 with hδ | hδ
  · nlinarith [Real.smoothTransition.le_one (48*t+3)]
  exact add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (sub_nonneg.mpr hδ) (Real.smoothTransition.nonneg _))

theorem taper_le_one (h : δ ≤ 1) (t : ℝ) : taper δ t ≤ 1 :=
  add_le_of_nonpos_right
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (Real.smoothTransition.nonneg _))

theorem taper_smooth (δ : ℝ) : ContDiff ℝ ∞ (taper δ) :=
  contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (show ContDiff ℝ ∞ (fun t : ℝ => 48*t+3) by fun_prop)))

def arm (o : E) (δ : ℝ) (c : E) (z : Box) :=
  horizontal (o + scaled (taper δ z.1) c z.2) (1+z.1*12)

def lowerArm (o : E) (δ : ℝ) (c : E) (R : ℝ) (e : Move b) (z : Box) :=
  horizontal (o + scaled (taper δ (1-z.1)) c (act R e z.2)) (-1+(z.1-1)*12)

private theorem act_contDiff (R : ℝ) (e : Move b) : ContDiff ℝ ∞ (act R e) := by
  cases e with
  | idle => exact contDiff_id
  | cross i d a =>
    apply contDiff_pi.mpr
    intro k
    by_cases h : k = index i <;> simp only [act,h,ite_true,ite_false,pop,push] <;> fun_prop

theorem arm_smooth (o : E) (δ : ℝ) (c : E) : ContDiff ℝ ∞ (arm o δ c) := by
  have ht := taper_smooth δ
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [arm,horizontal,scaled] <;> fun_prop

theorem lowerArm_smooth (o : E) (δ : ℝ) (c : E) (R : ℝ) (e : Move b) :
    ContDiff ℝ ∞ (lowerArm o δ c R e) := by
  have ht := taper_smooth δ
  have ha := act_contDiff R e
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [lowerArm,horizontal,scaled] <;> fun_prop

private def transverse (y : U) : E := ![y 0,y 1]

private theorem transverse_horizontal (x : E) (t : ℝ) :
    transverse (horizontal x t) = x := by
  funext i
  fin_cases i <;> rfl

private theorem transverse_smooth : ContDiff ℝ ∞ transverse := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [transverse] <;> fun_prop

private def widen (o : E) (δ : ℝ) (c : E) (r : ℝ) (y : U) : E :=
  c + (taper δ r)⁻¹ • (transverse y - o - c)

private theorem widen_scaled (h : 0 < δ) (r : ℝ) (x : E) (s : ℝ) :
    widen o δ c r (horizontal (o + scaled (taper δ r) c x) s) = x := by
  rw [widen,transverse_horizontal,scaled,add_sub_cancel_left,add_sub_cancel_left,
    inv_smul_smul₀ (taper_pos h r).ne',add_sub_cancel]

private theorem widen_smooth (h : 0 < δ) {r : U → ℝ} (hr : ContDiff ℝ ∞ r) :
    ContDiff ℝ ∞ (fun y => widen o δ c (r y) y) := by
  have hi := ((taper_smooth δ).comp hr).inv (fun y => (taper_pos h (r y)).ne')
  exact contDiff_const.add (hi.smul ((transverse_smooth.sub contDiff_const).sub contDiff_const))

private def readArm (o : E) (δ : ℝ) (c : E) (y : U) : Box :=
  ((y 2-1)/12,widen o δ c ((y 2-1)/12) y)

private def readLower (o : E) (δ : ℝ) (c : E) (R : ℝ) (e : Move b) (y : U) : Box :=
  (1+(y 2+1)/12,act R (reverse e) (widen o δ c (1-(1+(y 2+1)/12)) y))

private theorem readArm_left (h : 0 < δ) :
    Function.LeftInverse (readArm o δ c) (arm o δ c) := by
  rintro ⟨s,x⟩
  let q := o + scaled (taper δ s) c x
  have ht : (horizontal q (1+s*12) 2-1)/12 = s := by
    change (1+s*12-1)/12 = s
    ring
  change readArm o δ c (horizontal q (1+s*12)) = _
  rw [readArm,ht,widen_scaled h]

private theorem readLower_left (h : 0 < δ) (hR : 1 < R) :
    Function.LeftInverse (readLower o δ c R e) (lowerArm o δ c R e) := by
  rintro ⟨s,x⟩
  let q := o + scaled (taper δ (1-s)) c (act R e x)
  have ht : 1+(horizontal q (-1+(s-1)*12) 2+1)/12 = s := by
    change 1+(-1+(s-1)*12+1)/12 = s
    ring
  change readLower o δ c R e (horizontal q (-1+(s-1)*12)) = _
  rw [readLower,ht,widen_scaled h,inverse hR]

theorem arm_injective (h : 0 < δ) : Function.Injective (arm o δ c) :=
  (readArm_left h).injective

theorem lowerArm_injective (h : 0 < δ) (hR : 1 < R) :
    Function.Injective (lowerArm o δ c R e) :=
  (readLower_left h hR).injective

private theorem regular_of_left {f : Box → U} {g : U → Box} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (h : Function.LeftInverse g f) (z : Box) :
    (fderiv ℝ f z).IsInvertible := by
  let L := fderiv ℝ f z
  have hl : Function.LeftInverse (fderiv ℝ g (f z)) L := by
    have he : g ∘ f = id := funext h
    have hd := fderiv_comp z (hg.differentiable (by simp) (f z)) (hf.differentiable (by simp) z)
    rw [he,fderiv_id] at hd
    intro v
    exact congrArg (fun M : Box →L[ℝ] Box => M v) hd.symm
  have dim : Module.finrank ℝ Box = Module.finrank ℝ U := by
    simp [Box,E,U,Point,Module.finrank_prod]
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) dim).mp hl.injective
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hl.injective)
    (LinearMap.range_eq_top.mpr surj),rfl⟩

theorem arm_regular (h : 0 < δ) (z : Box) :
    (fderiv ℝ (arm o δ c) z).IsInvertible := by
  apply regular_of_left (arm_smooth _ _ _) _ (readArm_left h)
  have ht : ContDiff ℝ ∞ (fun y : U => (y 2-1)/12) := by fun_prop
  exact ht.prodMk (widen_smooth h ht)

theorem lowerArm_regular (h : 0 < δ) (hR : 1 < R) (z : Box) :
    (fderiv ℝ (lowerArm o δ c R e) z).IsInvertible := by
  apply regular_of_left (lowerArm_smooth _ _ _ _ _) _ (readLower_left h hR)
  have ht : ContDiff ℝ ∞ (fun y : U => 1+(y 2+1)/12) := by fun_prop
  exact ht.prodMk ((act_contDiff R (reverse e)).comp
    (widen_smooth h (contDiff_const.sub ht)))

end Stability.Period.Routing.Chart.Segment
