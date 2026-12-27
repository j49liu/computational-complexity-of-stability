import Stability.Section06.PeriodTubeSlab

/-! # Clearance of the full vertical region between the two port planes -/
noncomputable section

namespace Stability.Period.Routing.Chart
open Filter Set Topology Real
open Stability.Period.Routing.Cross (U)
open Stability.Period.Section (E)
open Stability.Period.Routing.Chart.Tube (Box)
open scoped ContDiff

variable {ι : Type*} {f g : ι → E} {M : ℝ}


/-- Restrict all charts to a common smaller parameter domain. -/
def TubeCharts.shrink {φ : ι → Box → U} {B : ι → Set U} {ε η : ℝ}
    (c : TubeCharts φ B ε) (h : η ≤ ε) : TubeCharts φ B η := by
  let e (i : ι) := (c.chart i).restr (openTube η)
  have hs (i : ι) : (e i).source = openTube η := by
    rw [show e i = (c.chart i).restr (openTube η) from rfl,
      OpenPartialHomeomorph.restr_source,(openTube_open _).interior_eq,c.source]
    exact inter_eq_right.mpr (Set.prod_mono
      (Ioo_subset_Ioo (neg_le_neg h) (add_le_add_right h _)) (Metric.ball_subset_ball h))
  have hsource (i : ι) : (e i).source ⊆ (c.chart i).source :=
    fun _ hz => hz.1
  have htarget (i : ι) : (e i).target ⊆ (c.chart i).target :=
    fun _ hz => hz.1
  have he (i : ι) : ⇑(e i) = φ i := c.forward i
  refine ⟨e,he,hs,?_,fun i z hz => c.smooth i z (hsource i hz),
    fun i z hz => c.regular i z (hsource i hz),
    fun i j hij => (c.disjoint hij).mono (htarget i) (htarget j),
    fun i => (c.avoid i).mono_left (htarget i)⟩
  intro i
  rw [← (e i).image_source_eq_target,hs,he]

namespace Bend

theorem level_gt {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 5) : 1 < level t := by
  rcases (smoothTransition.nonneg (t-1)).eq_or_lt with h|h
  · rw [level,← h]
    linarith [ht.1]
  have ha := mul_nonneg (sub_nonneg.mpr (smoothTransition.le_one (t-1))) ht.1.le
  have hb := mul_pos h (sub_pos.mpr ht.2)
  unfold level
  linarith

theorem Route.arc_clear (r : Route f g M) (i : ι) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    M < r.arc i t 0 ∨ 1 < |r.arc i t 2| := by
  unfold Route.arc
  rcases lt_or_ge (12*t) 5 with h|h
  · right
    apply lt_of_lt_of_le _ (le_abs_self _)
    rw [r.upper i h.le]
    simpa [turn] using level_gt (t := 12*t) ⟨by linarith [ht.1],h⟩
  rcases lt_or_ge 7 (12*t) with k|k
  · right
    apply lt_of_lt_of_le _ (neg_le_abs _)
    rw [r.lower i k.le]
    change 1 < -((-1:ℝ) * level (12-12*t))
    linarith [level_gt (t := 12-12*t) ⟨by linarith [ht.2],by linarith⟩]
  left
  rw [r.between i ⟨by linarith,by linarith⟩]
  exact r.outside i _


/-- Off the two collars, compactness gives a uniform transverse margin. -/
theorem clear_middle [Finite ι] {φ : ι → Box → U} {K : Set ℝ}
    (hK : IsCompact K) (hc : ∀ i t, t ∈ K → ContinuousAt (φ i) (t,0))
    (h : ∀ i t, t ∈ K → M < φ i (t,0) 0 ∨ 1 < |φ i (t,0) 2|) :
    ∃ θ > 0, ∀ i t, t ∈ K → ∀ x : E, ‖x‖ < θ →
      M < φ i (t,x) 0 ∨ 1 < |φ i (t,x) 2| := by
  let W := {z : U | M < z 0 ∨ 1 < |z 2|}
  have ho : IsOpen W := (isOpen_lt continuous_const (continuous_apply 0)).union
    (isOpen_lt continuous_const (continuous_apply 2).abs)
  have hm : ∀ᶠ x in 𝓝 (0:E), ∀ i t, t ∈ K → φ i (t,x) ∈ W := by
    refine eventually_all.mpr fun i =>
      hK.eventually_forall_of_forall_eventually (P := fun x t => φ i (t,x) ∈ W) ?_
    intro t ht
    have hs : ContinuousAt (φ i ∘ Prod.swap) ((0:E),t) :=
      (hc i t ht).comp (f := Prod.swap) continuous_swap.continuousAt
    exact hs.preimage_mem_nhds (ho.mem_nhds (h i t ht))
  obtain ⟨θ,hθ,hb⟩ := Metric.mem_nhds_iff.mp hm
  exact ⟨θ,hθ,fun i t ht x hx => hb (mem_ball_zero_iff.mpr hx) i t ht⟩

private theorem flat_height (c : LinearCollar) {s : ℝ}
    (ha : c.first 2 = 0) (hb : c.second 2 = 0) (ht : c.tangent = ![0,0,12])
    (t : ℝ) (x : E) : c.embed s (t,x) 2 = c.point 2 + (t-s)*12 := by
  change c.point 2 + (t-s)*c.tangent 2 + x 0*c.first 2 + x 1*c.second 2 = _
  rw [ha,hb,ht,mul_zero,mul_zero,add_zero,add_zero]
  rfl


/-- The interior of each thin tube avoids the full region reserved for the
vertical tapers. On the collars the transverse coordinates are horizontal,
so their heights agree exactly with the center height. -/
theorem vertical_clear_tubes [Finite ι] (hf : Function.Injective f) (hg : Function.Injective g)
    (M : ℝ) (left right : ι → LinearCollar)
    (h₀ : ∀ i, (left i).point = ![f i 0,f i 1,1] ∧ (left i).tangent = ![0,0,12])
    (h₁ : ∀ i, (right i).point = ![g i 0,g i 1,-1] ∧ (right i).tangent = ![0,0,12])
    (hflat : ∀ i, (left i).first 2 = 0 ∧ (left i).second 2 = 0 ∧
      (right i).first 2 = 0 ∧ (right i).second 2 = 0) :
    ∃ (φ : ι → Box → U) (ε δ : ℝ), 0 < δ ∧ δ < ε ∧ δ < 1/2 ∧
      (∀ i, ∀ t ∈ Icc (-δ) δ, ∀ x : E, φ i (t,x) = (left i).embed 0 (t,x)) ∧
      (∀ i, ∀ t ∈ Icc (1-δ) (1+δ), ∀ x : E, φ i (t,x) = (right i).embed 1 (t,x)) ∧
      Nonempty (TubeCharts φ (fun _ => slab M) ε) ∧
      ∀ i t, t ∈ Ioo (0:ℝ) 1 → ∀ x : E, ‖x‖ < ε →
        M < φ i (t,x) 0 ∨ 1 < |φ i (t,x) 2| := by
  obtain ⟨r⟩ := route hf hg M
  obtain ⟨φ,ρ,d,hd,he,hb,haxis,hl,hr,⟨c⟩⟩ := straight_arc_charts (a := r.arc)
    (fun i => Eventually.of_forall (r.smooth_arc i)) (fun i t _ => r.regular_arc i t)
    r.injective r.disjoint (fun _ => slab_closed M) r.avoids
    (fun i => r.collar_start i (h₀ i).1 (h₀ i).2) (fun i => r.collar_end i (h₁ i).1 (h₁ i).2)
  have hρ := hd.trans he
  have hmid : Icc d (1-d) ⊆ Ioo (0:ℝ) 1 :=
    Icc_subset_Ioo hd (sub_lt_self 1 hd)
  have hc (i : ι) (t : ℝ) (ht : t ∈ Icc d (1-d)) : ContinuousAt (φ i) (t,0) := by
    rw [← c.forward i]
    apply (c.chart i).continuousAt
    rw [c.source]
    exact ⟨⟨(neg_neg_of_pos hρ).trans (hmid ht).1,
      (hmid ht).2.trans (lt_add_of_pos_right _ hρ)⟩,Metric.mem_ball_self hρ⟩
  obtain ⟨θ,hθ,hclear⟩ := clear_middle (M := M) isCompact_Icc hc (fun i t ht => by
    rw [haxis]
    exact r.arc_clear i (hmid ht))
  let ε := min θ ρ
  have hε : 0 < ε := lt_min hθ hρ
  obtain ⟨δ,hδ,hδε⟩ := exists_between (lt_min hd hε)
  obtain ⟨hδd,hδε'⟩ := lt_min_iff.mp hδε
  refine ⟨φ,ε,δ,hδ,hδε',hδd.trans hb,?_,?_,⟨c.shrink (min_le_right _ _)⟩,?_⟩
  · exact fun i t ht => hl i t (Icc_subset_Icc (neg_le_neg hδd.le) hδd.le ht)
  · exact fun i t ht => hr i t
      (Icc_subset_Icc (sub_le_sub_left hδd.le _) (add_le_add_right hδd.le _) ht)
  intro i t ht x hx
  obtain ⟨ha,hb,hc,hd'⟩ := hflat i
  rcases le_total t d with h|h
  · right
    apply lt_of_lt_of_le _ (le_abs_self _)
    rw [hl i t ⟨(neg_neg_of_pos hd).le.trans ht.1.le,h⟩ x,
      flat_height _ ha hb (h₀ i).2,(h₀ i).1]
    change 1 < 1 + (t-0)*12
    linarith [ht.1]
  rcases le_total (1-d) t with k|k
  · right
    apply lt_of_lt_of_le _ (neg_le_abs _)
    rw [hr i t ⟨k,ht.2.le.trans (le_add_of_nonneg_right hd.le)⟩ x,
      flat_height _ hc hd' (h₁ i).2,(h₁ i).1]
    change 1 < -(-1 + (t-1)*12)
    linarith [ht.2]
  exact hclear i t ⟨h,k⟩ x (hx.trans_le (min_le_left _ _))

end Bend
end Stability.Period.Routing.Chart

