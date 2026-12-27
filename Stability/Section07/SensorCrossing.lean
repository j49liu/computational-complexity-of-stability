import Stability.Section07.SensorMargin

/-! # Uniform control near an extended display section

All selected trajectories live in the same compact set. A transverse
crossing through a horizontal section then gives a nearby reading in
time proportional to the current distance from the middle plane. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric
open Set Filter Topology

namespace Sensor
open Metric
variable {G : U → U} {D Y : U → ℝ} {K A : Set U} {δ q : ℝ} {v : ℝ → U}

structure Path (G : U → U) (K : Set U) (v : ℝ → U) : Prop where
  live : ∀ t, v t ∈ K
  move : ∀ t, HasDerivAt v (G (v t)) t

def slope (G : U → U) (Y : U → ℝ) (x : U) := fderiv ℝ Y x (G x)

theorem slope_cont (hg : Continuous G) (hy : ContDiff ℝ 1 Y) : Continuous (slope G Y) :=
  (hy.continuous_fderiv one_ne_zero).clm_apply hg

theorem Path.speed (h : Path G K v) (hy : ContDiff ℝ 1 Y) (t : ℝ) :
    HasDerivAt (Y ∘ v) (slope G Y (v t)) t :=
  ((hy.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t (h.move t)

theorem variation {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {L : ℝ} (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, ‖g t‖ ≤ L)
    (t s : ℝ) : dist (f t) (f s) ≤ L * |t-s| := by
  rw [dist_eq_norm,← Real.norm_eq_abs]
  exact (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (hf x).differentiableAt) (fun x _ => by rw [(hf x).deriv]; exact hg x)
    (mem_univ s) (mem_univ t)

theorem path_bound (hk : IsCompact K) (hg : Continuous G) (hd : ContDiff ℝ 1 D) :
    ∃ L : ℝ, 0 < L ∧ ∀ v, Path G K v → ∀ t s,
      dist (v t) (v s) ≤ L * |t-s| ∧ |D (v t) - D (v s)| ≤ L * |t-s| := by
  obtain ⟨a,ha⟩ := hk.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨b,hb⟩ := hk.exists_bound_of_continuousOn (slope_cont hg hd).continuousOn
  refine ⟨max 1 (max a b),by positivity,fun v hv t s => ⟨?_,?_⟩⟩
  · exact variation hv.move
      (fun r => (ha _ (hv.live r)).trans ((le_max_left _ _).trans (le_max_right _ _))) t s
  rw [← Real.dist_eq]
  exact variation (hv.speed hd)
    (fun r => (hb _ (hv.live r)).trans ((le_max_right _ _).trans (le_max_right _ _))) t s

theorem zero_near {f g : ℝ → ℝ} {c t : ℝ} (hc : 0 < c)
    (hd : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ s, |s-t| ≤ |f t|/c → c ≤ g s) :
    ∃ s, |s-t| ≤ |f t|/c ∧ f s = 0 := by
  by_cases hz : f t = 0
  · exact ⟨t,by simp [hz],hz⟩
  let r := |f t|/c
  have hr : 0 < r := div_pos (abs_pos.mpr hz) hc
  have hr' : c*r = |f t| := mul_div_cancel₀ _ hc.ne'
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have ge (x y : ℝ) (h : x < y) (hx : t-r ≤ x) (hy : y ≤ t+r) : c*(y-x) ≤ f y - f x := by
    obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope f g h hcont.continuousOn (fun s _ => hd s)
    exact (le_div_iff₀ (sub_pos.mpr h)).mp ((hg s (abs_le.mpr
      ⟨by change -r ≤ _; linarith [hs.1],by change _ ≤ r; linarith [hs.2]⟩)).trans_eq he)
  have h₁ := ge (t-r) t (by linarith) le_rfl (by linarith)
  have h₂ := ge t (t+r) (by linarith) (by linarith) le_rfl
  have h : (0:ℝ) ∈ Icc (f (t-r)) (f (t+r)) :=
    ⟨by linarith [le_abs_self (f t)],by linarith [neg_le_abs (f t)]⟩
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc (by linarith : t-r ≤ t+r) hcont.continuousOn h
  exact ⟨s,abs_le.mpr ⟨by change -r ≤ _; linarith [hs.1],by change _ ≤ r; linarith [hs.2]⟩,he⟩

end Sensor
end Stability.Radial.Lift
