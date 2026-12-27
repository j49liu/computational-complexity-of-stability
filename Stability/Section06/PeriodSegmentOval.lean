import Stability.Section06.PeriodSegmentTiming
import Stability.Section06.PeriodCuts

/-! # Transverse coordinate and ratio crossings on the trigonometric ovals -/
noncomputable section
namespace Stability.Period.Routing.Chart.Tube.Motion
open Filter Topology Set Pull Routing Real

structure OvalGood (z : ℝ → Z) : Prop where
  smooth : ∀ t, ContDiffAt ℝ 2 z t
  repeat_half : ∀ t, z (t+1/2) = z t
  disjoint : ∀ t, z t .radius₁ ≠ 0 ∨ z t .radius₂ ≠ 0
  first : ∀ t, z t .radius₁ = 0 → deriv (fun u => z u .radius₁) t ≠ 0
  second : ∀ t, z t .radius₂ = 0 → deriv (fun u => z u .radius₂) t ≠ 0
  ratio : ∀ t, Factors.split (z t) = 0 → deriv (fun u => Factors.split (z u)) t ≠ 0

private theorem fixed_height {c x : ℝ} (hx : Branch.Small c x) :
    curve 0 1 (Pull.height c x) (x^4/c) ∧ Pull.height c x < 0 := by
  obtain ⟨he,hn,_⟩ := hx.lift 0
  simpa [Branch.height,Branch.K,Branch.U,Branch.V,Pull.height] using And.intro he hn

private theorem oval_smooth (d a t : ℝ) :
    ContDiffAt ℝ 2 (fun u => Oval.r d (u+a)) t ∧
    ContDiffAt ℝ 2 (fun u => Oval.y (u+a)) t := by
  obtain ⟨hr,hy⟩ := Oval.smooth d (t+a)
  have hd : ContDiffAt ℝ 2 (fun u : ℝ => u+a) t := by fun_prop
  exact ⟨hr.fun_comp (f := fun u => u+a) t hd,hy.fun_comp (f := fun u => u+a) t hd⟩

private theorem oval_half (d a t : ℝ) :
    Oval.r d (t+1/2+a) = Oval.r d (t+a) ∧ Oval.y (t+1/2+a) = Oval.y (t+a) := by
  unfold Oval.r Oval.y Oval.L Oval.C Oval.S
  rw [show 4*π*(t+1/2+a) = 4*π*(t+a) + 2*π by ring,sin_add_two_pi,cos_add_two_pi]
  exact ⟨rfl,rfl⟩

private theorem radius_regular {d a t : ℝ} (hd : d ≠ 0)
    (h : Oval.r d (t+a) = 0 ∨ Oval.y (t+a) ≠ 0) :
    deriv (fun u => Oval.r d (u+a)) t ≠ 0 := by
  have hc : Oval.C (t+a) ≠ 0 := by
    intro he
    rcases h with h|h
    · have hs := (mul_eq_zero.mp (show d * Oval.S (t+a) = 0 from h)).resolve_left hd
      have hh := Oval.C_sq (t+a)
      rw [he,hs] at hh
      norm_num at hh
    · exact h (by rw [Oval.y,he,neg_zero,zero_mul])
  have hr := (Oval.der d (t+a)).1.comp t ((hasDerivAt_id' t).add_const a)
  change deriv (Oval.r d ∘ fun u => u+a) t ≠ 0
  rw [hr.deriv,mul_one]
  exact mul_ne_zero hd (mul_ne_zero (by positivity) hc)

/-- At a ratio cut the two ordinates are opposite. The fixed negative
ordinate therefore rules out a turning point of the moving radius. -/
private theorem ratio_regular {z : ℝ → Z} {t : ℝ}
    (hs : ContDiffAt ℝ 2 z t) (h : ∀ u, OnCurves (z u))
    (ha : ∀ u, z u .angle = 0) (hb : z t .base = 1)
    (hn : z t .radius₁ ≠ 0 ∨ z t .radius₂ ≠ 0) (hz : Factors.split (z t) = 0)
    (hd : z t .ordinate₁ = -z t .ordinate₂ →
      (deriv (fun u => z u .radius₁) t ≠ 0 ∧ deriv (fun u => z u .radius₂) t = 0) ∨
      (deriv (fun u => z u .radius₂) t ≠ 0 ∧ deriv (fun u => z u .radius₁) t = 0)) :
    deriv (fun u => Factors.split (z u)) t ≠ 0 := by
  obtain ⟨hr,hq,_⟩ := Routing.split_cut (h t) hn hz
  have hc := h t
  rw [OnCurves,ha,hb] at hc
  have ho := ((Stability.Period.split_cut hc.1 hc.2 hr).mp hz).2
  have hdiff (i : Output) : DifferentiableAt ℝ (fun u => z u i) t :=
    (contDiffAt_pi.mp hs i).differentiableAt (by norm_num)
  let D (u : ℝ) := splitRight (z u .radius₁) (z u .radius₂)
    (z u .ordinate₁) (z u .ordinate₂)
  have hL : DifferentiableAt ℝ (fun u => Factors.split (z u)) t := by
    unfold Factors.split splitLeft
    fun_prop
  have hD : DifferentiableAt ℝ D t := by
    unfold D splitRight
    fun_prop
  refine (split_crossing hL hD (hdiff .radius₁).hasDerivAt (hdiff .radius₂).hasDerivAt
    (.of_forall fun u => ?_) hz ?_).1
  · have he := split_identity (h u).1 (h u).2
    rw [ha u] at he
    exact he
  · exact (hd ho).imp (fun h => ⟨hr,h⟩) (fun h => ⟨hq,h⟩)


theorem oval_left_good (a : ℝ) {y : ℝ} (hy : Branch.Small 4 y) (hy' : 0 < y) :
    OvalGood (chart (Oval.left Oval.width a y (Pull.height 4 y))) := by
  let z := chart (Oval.left Oval.width a y (Pull.height 4 y))
  have hs (t : ℝ) : ContDiffAt ℝ 2 z t := by
    obtain ⟨hr,ho⟩ := oval_smooth Oval.width a t
    apply contDiffAt_pi.mpr
    intro i
    cases i <;> first | exact hr | exact ho | exact contDiffAt_const
  obtain ⟨hfix,hneg⟩ := fixed_height hy
  have hc (t : ℝ) : OnCurves (z t) := by
    have he := Oval.equation Oval.width_pos.ne' Oval.width_four (t+a)
    rw [div_one] at he
    exact ⟨he,hfix⟩
  refine ⟨hs,?_,fun _ => .inr hy'.ne',?_,fun _ h => (hy'.ne' h).elim,?_⟩
  · intro t
    obtain ⟨hr,ho⟩ := oval_half Oval.width a t
    funext i
    cases i <;> first | rfl | exact hr | exact ho
  · intro t ht
    exact radius_regular (a := a) Oval.width_pos.ne' (.inl ht)
  · intro t ht
    apply ratio_regular (hs t) hc (fun _ => rfl) rfl (.inr hy'.ne') ht
    intro he
    change Oval.y (t+a) = -Pull.height 4 y at he
    exact .inl ⟨radius_regular (a := a) Oval.width_pos.ne'
      (.inr (by rw [he]; exact neg_ne_zero.mpr hneg.ne)),deriv_const t y⟩

theorem oval_right_good (a : ℝ) {x : ℝ} (hx : Branch.Small 1 x) (hx' : 0 < x) :
    OvalGood (chart (Oval.right 1 a x (Pull.height 1 x))) := by
  let z := chart (Oval.right 1 a x (Pull.height 1 x))
  have hs (t : ℝ) : ContDiffAt ℝ 2 z t := by
    obtain ⟨hr,ho⟩ := oval_smooth 1 a t
    apply contDiffAt_pi.mpr
    intro i
    cases i <;> first | exact hr | exact ho | exact contDiffAt_const
  obtain ⟨hfix,hneg⟩ := fixed_height hx
  rw [div_one] at hfix
  have hc (t : ℝ) : OnCurves (z t) :=
    ⟨hfix,Oval.equation one_ne_zero (by norm_num : 4*(1:ℝ)^4 = 4) (t+a)⟩
  refine ⟨hs,?_,fun _ => .inl hx'.ne',fun _ h => (hx'.ne' h).elim,?_,?_⟩
  · intro t
    obtain ⟨hr,ho⟩ := oval_half 1 a t
    funext i
    cases i <;> first | rfl | exact hr | exact ho
  · intro t ht
    exact radius_regular (a := a) one_ne_zero (.inl ht)
  · intro t ht
    apply ratio_regular (hs t) hc (fun _ => rfl) rfl (.inl hx'.ne') ht
    intro he
    change Pull.height 1 x = -Oval.y (t+a) at he
    exact .inr ⟨radius_regular (a := a) one_ne_zero
      (.inr (by linarith)),deriv_const t x⟩

end Stability.Period.Routing.Chart.Tube.Motion

