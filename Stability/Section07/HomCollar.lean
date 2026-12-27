import Stability.Section07.HomMarker
import Stability.Section07.SensorTrack

/-! Derivative and crossing estimates on a compact time interval. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport
open Period.Routing.Chart.Segment Period.Routing.Cross

open Filter Topology Metric
open Radial.Lift.Sensor
variable {G : U → U} {D Y : U → ℝ} {K A J : Set U} {δ q : ℝ} {v : ℝ → U}

theorem variation_on {b : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {L : ℝ} (hf : ∀ t ∈ Icc 0 b, HasDerivAt f (g t) t) (hg : ∀ t ∈ Icc 0 b, ‖g t‖ ≤ L)
    (t s : ℝ) (ht : t ∈ Icc 0 b) (hs : s ∈ Icc 0 b) : dist (f t) (f s) ≤ L * |t-s| := by
  rw [dist_eq_norm,← Real.norm_eq_abs]
  exact (convex_Icc (0:ℝ) b).norm_image_sub_le_of_norm_deriv_le
    (fun x h => (hf x h).differentiableAt) (fun x h => by rw [(hf x h).deriv]; exact hg x h)
    hs ht

theorem arc_bound (hk : IsCompact K) (hg : Continuous G) (hd : ContDiff ℝ 1 D) :
    ∃ L : ℝ, 0 < L ∧ ∀ v b, Arc G K v 0 b → ∀ t s, t ∈ Icc 0 b → s ∈ Icc 0 b →
      dist (v t) (v s) ≤ L * |t-s| ∧ |D (v t) - D (v s)| ≤ L * |t-s| := by
  obtain ⟨a,ha⟩ := hk.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨b,hb⟩ := hk.exists_bound_of_continuousOn (slope_cont hg hd).continuousOn
  refine ⟨max 1 (max a b),by positivity,fun v b hv t s ht hs => ⟨?_,?_⟩⟩
  · exact variation_on (g := G ∘ v) (fun t h => (hv t h).1)
      (fun r hr => (ha _ (hv r hr).2).trans ((le_max_left _ _).trans (le_max_right _ _))) t s ht hs
  rw [← Real.dist_eq]
  exact variation_on (f := D ∘ v) (g := fun t => slope G D (v t))
    (fun t h => ((hd.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t (hv t h).1)
    (fun r hr => (hb _ (hv r hr).2).trans ((le_max_right _ _).trans (le_max_right _ _))) t s ht hs

theorem zero_on {f g : ℝ → ℝ} {c t : ℝ} (hc : 0 < c)
    (hd : ∀ s, |s-t| ≤ |f t|/c → HasDerivAt f (g s) s)
    (hg : ∀ s, |s-t| ≤ |f t|/c → c ≤ g s) :
    ∃ s, |s-t| ≤ |f t|/c ∧ f s = 0 := by
  by_cases hz : f t = 0
  · exact ⟨t,by simp [hz],hz⟩
  let r := |f t|/c
  have hr : 0 < r := div_pos (abs_pos.mpr hz) hc
  have hr' : c*r = |f t| := mul_div_cancel₀ _ hc.ne'
  have hd' (s) (hs : s ∈ Icc (t-r) (t+r)) := hd s (abs_le.mpr
    ⟨by change -r ≤ _; linarith [hs.1],by change _ ≤ r; linarith [hs.2]⟩)
  have hcont : ContinuousOn f (Icc (t-r) (t+r)) := fun s hs =>
    (hd' s hs).continuousAt.continuousWithinAt
  have ge (x y : ℝ) (h : x < y) (hx : t-r ≤ x) (hy : y ≤ t+r) : c*(y-x) ≤ f y - f x := by
    obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope f g h
      (hcont.mono (Icc_subset_Icc hx hy)) (fun s h => hd' s
        (Icc_subset_Icc hx hy (Ioo_subset_Icc_self h)))
    exact (le_div_iff₀ (sub_pos.mpr h)).mp ((hg s (abs_le.mpr
      ⟨by change -r ≤ _; linarith [hs.1],by change _ ≤ r; linarith [hs.2]⟩)).trans_eq he)
  have h₁ := ge (t-r) t (by linarith) le_rfl (by linarith)
  have h₂ := ge t (t+r) (by linarith) (by linarith) le_rfl
  have h : (0:ℝ) ∈ Icc (f (t-r)) (f (t+r)) :=
    ⟨by linarith [le_abs_self (f t)],by linarith [neg_le_abs (f t)]⟩
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc (by linarith : t-r ≤ t+r) hcont h
  exact ⟨s,abs_le.mpr ⟨by change -r ≤ _; linarith [hs.1],by change _ ≤ r; linarith [hs.2]⟩,he⟩



end Stability.Homogeneous

