import Stability.Section06.PeriodTubeFrameBlend

/-! # Matching prescribed end frames on both collars -/

noncomputable section

namespace Stability.Period.Routing.Chart
open Filter Set Topology Stability.Period.Routing.Cross Tube
open Stability.Period.Section (E)
open scoped ContDiff

open Matrix


variable {T : Set ℝ} {γ u v x y : ℝ → U} {s t : ℝ}

/-- A positively oriented frame allows transverse shear and rescaling. -/
structure PositiveFrame (γ u v : ℝ → U) (T : Set ℝ) : Prop where
  first : ∀ᶠ t in 𝓝ˢ T, ContDiffAt ℝ ∞ u t
  second : ∀ᶠ t in 𝓝ˢ T, ContDiffAt ℝ ∞ v t
  positive : ∀ t ∈ T, 0 < Matrix.det ![deriv γ t,u t,v t]

theorem NormalFrame.toPositiveFrame (h : NormalFrame γ u v T) : PositiveFrame γ u v T :=
  ⟨h.first,h.second,h.positive⟩

theorem PositiveFrame.independent (h : PositiveFrame γ u v T) (hs : s ∈ T) :
    LinearIndependent ℝ ![deriv γ s,u s,v s] :=
  Matrix.linearIndependent_rows_of_det_ne_zero (h.positive s hs).ne'

/-- A local prescription only needs the correct orientation at the point
where it is to be matched. -/
structure EndFrame (γ x y : ℝ → U) (s : ℝ) : Prop where
  first : ∀ᶠ t in 𝓝 s, ContDiffAt ℝ ∞ x t
  second : ∀ᶠ t in 𝓝 s, ContDiffAt ℝ ∞ y t
  positive : 0 < Matrix.det ![deriv γ s,x s,y s]

theorem EndFrame.const {a b : U} (h : 0 < Matrix.det ![deriv γ s,a,b]) :
    EndFrame γ (fun _ => a) (fun _ => b) s :=
  ⟨.of_forall fun _ => contDiffAt_const,.of_forall fun _ => contDiffAt_const,h⟩

open Stability.Period.Routing.Chart.Frame (vol vol_eq_det intermediate_exists smooth_vol) in
theorem PositiveFrame.match_at (h : PositiveFrame γ u v T)
    (hγ : ∀ᶠ t in 𝓝ˢ T, ContDiffAt ℝ ∞ γ t)
    (hs : s ∈ T) (ht : s ≠ t) (he : EndFrame γ x y s) :
    ∃ u' v', PositiveFrame γ u' v' T ∧
      (∀ᶠ z in 𝓝 s, u' z = x z ∧ v' z = y z) ∧
      (∀ᶠ z in 𝓝 t, u' z = u z ∧ v' z = v z) := by
  have ha : ∀ᶠ z in 𝓝ˢ T, ContDiffAt ℝ ∞ (deriv γ) z :=
    hγ.mono fun _ hz => arc_tangent_smooth hz
  have hu (z : ℝ) (hz : z ∈ T) : 0 < vol (deriv γ z) (u z) (v z) :=
    by rw [vol_eq_det]; exact h.positive z hz
  have hx : 0 < vol (deriv γ s) (x s) (y s) := by rw [vol_eq_det]; exact he.positive
  obtain ⟨p,hp,hp'⟩ := intermediate_exists hx (hu s hs)
  have h₁ := ha.self_of_nhdsSet s hs
  have h₂ := he.first.self_of_nhds
  have h₃ := he.second.self_of_nhds
  have h₄ := h.first.self_of_nhdsSet s hs
  have h₅ := contDiffAt_const (𝕜 := ℝ) (n := ∞) (x := s) (c := p)
  have hg : ∀ᶠ z in 𝓝 s, ContDiffAt ℝ ∞ x z ∧ ContDiffAt ℝ ∞ y z ∧
      0 < vol (deriv γ z) (x z) (y z) ∧ vol (deriv γ z) (x z) p ≠ 0 ∧
      vol (deriv γ z) p (u z) ≠ 0 ∧ z ≠ t :=
    he.first.and (he.second.and ((continuousAt_const.eventually_lt
      (smooth_vol h₁ h₂ h₃).continuousAt hx).and
      (((smooth_vol h₁ h₂ h₅).continuousAt.eventually_ne hp).and
      (((smooth_vol h₁ h₅ h₄).continuousAt.eventually_ne hp').and
      (continuousAt_id.eventually_ne ht)))))
  obtain ⟨δ,hδ,hd⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hg
  let b : ContDiffBump s := ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  let R (z : ℝ) := 4 * (1 - b z)
  let u' (z : ℝ) := Frame.first (R z) p (x z) (u z)
  let v' (z : ℝ) := Frame.second (R z) p (deriv γ z) (x z) (y z) (u z) (v z)
  have hR : ContDiff ℝ ∞ R := contDiff_const.mul (contDiff_const.sub b.contDiff)
  have far {w : ℝ} (hw : w ∉ Metric.closedBall s δ) :
      ∀ᶠ z in 𝓝 w, u' z = u z ∧ v' z = v z := by
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hw] with z hz
    have hzero := b.zero_of_le_dist (le_of_not_ge (show ¬dist z s ≤ δ from hz))
    exact Frame.right (show 4 ≤ R z by simp [R,hzero]) _ _ _ _ _ _
  have hsm : ∀ᶠ z in 𝓝ˢ T, ContDiffAt ℝ ∞ u' z ∧ ContDiffAt ℝ ∞ v' z := by
    filter_upwards [ha,h.first,h.second] with z haz huz hvz
    by_cases hz : z ∈ Metric.closedBall s δ
    · obtain ⟨hxz,hyz,_⟩ := hd hz
      exact Frame.smooth p hR.contDiffAt haz hxz hyz huz hvz
    exact ⟨huz.congr_of_eventuallyEq ((far hz).mono fun _ h => h.1),
      hvz.congr_of_eventuallyEq ((far hz).mono fun _ h => h.2)⟩
  refine ⟨u',v',⟨(eventually_and.mp hsm).1,(eventually_and.mp hsm).2,?_⟩,?_,
    far (fun hz => (hd hz).2.2.2.2.2 rfl)⟩
  · intro z hz
    by_cases hm : z ∈ Metric.closedBall s δ
    · obtain ⟨_,_,h₀,h₁,h₂,_⟩ := hd hm
      rw [← vol_eq_det]
      exact Frame.positive h₀ (hu z hz) h₁ h₂ (R z)
    · obtain ⟨hu',hv'⟩ := (far hm).self_of_nhds
      rw [hu',hv']
      exact h.positive z hz
  · filter_upwards [b.eventuallyEq_one] with z hz
    change b z = 1 at hz
    exact Frame.left (show R z ≤ 0 by simp [R,hz]) _ _ _ _ _ _


/-- Match the two prescriptions on neighborhoods of both endpoints. -/
theorem regular_arc_frame_ends {x₀ y₀ x₁ y₁ : ℝ → U}
    (h : ∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1), ContDiffAt ℝ ∞ γ t)
    (hr : ∀ t ∈ Icc (0:ℝ) 1, deriv γ t ≠ 0)
    (h₀ : EndFrame γ x₀ y₀ 0) (h₁ : EndFrame γ x₁ y₁ 1) :
    ∃ u v, PositiveFrame γ u v (Icc (0:ℝ) 1) ∧
      (∀ᶠ t in 𝓝 0, u t = x₀ t ∧ v t = y₀ t) ∧
      (∀ᶠ t in 𝓝 1, u t = x₁ t ∧ v t = y₁ t) := by
  obtain ⟨a,b,hab⟩ := regular_arc_frame h hr
  obtain ⟨c,d,hcd,hs,_⟩ := hab.toPositiveFrame.match_at h
    (left_mem_Icc.mpr zero_le_one) zero_ne_one h₀
  obtain ⟨u,v,huv,ht,hst⟩ := hcd.match_at h (right_mem_Icc.mpr zero_le_one) one_ne_zero h₁
  refine ⟨u,v,huv,?_,ht⟩
  filter_upwards [hs,hst] with t hs' hst'
  exact ⟨hst'.1.trans hs'.1,hst'.2.trans hs'.2⟩

/-- One collar length and one chart radius suffice for the whole family. -/
theorem regular_arc_charts_ends {ι : Type*} [Finite ι] {a : ι → ℝ → U}
    {x₀ y₀ x₁ y₁ : ι → ℝ → U} {B : ι → Set U}
    (ha : ∀ i, ∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1), ContDiffAt ℝ ∞ (a i) t)
    (hr : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, deriv (a i) t ≠ 0)
    (hi : ∀ i, InjOn (a i) (Icc (0:ℝ) 1))
    (hd : Pairwise fun i j => Disjoint (a i '' Icc (0:ℝ) 1) (a j '' Icc (0:ℝ) 1))
    (hB : ∀ i, IsClosed (B i)) (havoid : ∀ i, Disjoint (a i '' Icc (0:ℝ) 1) (B i))
    (h₀ : ∀ i, EndFrame (a i) (x₀ i) (y₀ i) 0)
    (h₁ : ∀ i, EndFrame (a i) (x₁ i) (y₁ i) 1) :
    ∃ (u v : ι → ℝ → U) (ε δ : ℝ), 0 < δ ∧ δ < ε ∧ δ < 1/2 ∧
      (∀ i, PositiveFrame (a i) (u i) (v i) (Icc (0:ℝ) 1)) ∧
      (∀ i, ∀ t ∈ Icc (-δ) δ, u i t = x₀ i t ∧ v i t = y₀ i t) ∧
      (∀ i, ∀ t ∈ Icc (1-δ) (1+δ), u i t = x₁ i t ∧ v i t = y₁ i t) ∧
      Nonempty (TubeCharts (fun i => framedTube (a i) (u i) (v i)) B ε) := by
  choose u v hf hs ht using fun i => regular_arc_frame_ends (ha i) (hr i) (h₀ i) (h₁ i)
  obtain ⟨ε,hε,he⟩ := framed_tube_charts ha (fun i => (hf i).first)
    (fun i => (hf i).second) (fun i _ t => (hf i).independent t) hi hd hB havoid
  obtain ⟨r,hR,hs'⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp (eventually_all.mpr hs)
  obtain ⟨q,hQ,ht'⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp (eventually_all.mpr ht)
  obtain ⟨δ,hδ,hd⟩ := exists_between (show 0 < min (min ε (1/2)) (min r q) by positivity)
  simp only [lt_min_iff] at hd
  refine ⟨u,v,ε,δ,hδ,hd.1.1,hd.1.2,hf,?_,?_,he⟩
  · intro i t h
    apply hs' (Metric.closedBall_subset_closedBall hd.2.1.le ?_) i
    simpa [Real.closedBall_eq_Icc] using h
  · intro i t h
    apply ht' (Metric.closedBall_subset_closedBall hd.2.2.le ?_) i
    rwa [Real.closedBall_eq_Icc]

end Stability.Period.Routing.Chart

