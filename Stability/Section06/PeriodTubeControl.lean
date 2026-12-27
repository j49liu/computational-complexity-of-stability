import Stability.Section06.PeriodTubeJet

/-! # Uniform recovery on all the transverse sections at once

The decoder here gives the error relative to the prescribed pair.
On the nominal tube this error vanishes identically. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Tube
open Filter Set Topology Stability.Period.Routing.Cross
open Stability.Period.Section (E Control)
open scoped ContDiff

variable {ι : Box → U} {D : Data → E} {p : U → Z} {X Y : U → ℝ}
    {K : Set U} {T : Set ℝ} {R : Set E} {r : ℝ} {W : Set Box}

structure Smooth (K : Set U) (p : U → Z) (X Y : U → ℝ) : Prop where
  map : ∀ x ∈ K, ContDiffAt ℝ 1 p x
  first : ∀ x ∈ K, ContDiffAt ℝ 1 X x
  second : ∀ x ∈ K, ContDiffAt ℝ 1 Y x

theorem recovery (hw : IsCompact W) (hi : ∀ x ∈ W, ContDiffAt ℝ 1 ι x)
    (hm : MapsTo ι W K) (h : Smooth K p X Y)
    (hd : ∀ x ∈ W, ContDiffAt ℝ 1 D (input (center ι p X Y x)))
    (ht : IsOpen T) (hb : IsOpen R) (hc : Convex ℝ R) (hr : 0 < r)
    (hs : T ×ˢ R ⊆ W) (he : ∀ x ∈ T ×ˢ R, error ι D p X Y x = 0) :
    ∃ δ > 0, ∀ (q : U → Z) (V J : U → ℝ), Smooth K q V J →
      Close K δ p q → Close K δ X V → Close K δ Y J →
        Control T R (error ι D q V J) r := by
  let f := center ι p X Y
  have hf : ContinuousOn f W := by
    intro x hx
    have hu := hm hx
    apply ContinuousAt.continuousWithinAt
    exact (continuousAt_id.prodMk_nhds
      ((state_cont (h.map _ hu) (h.first _ hu) (h.second _ hu)).comp (hi x hx).continuousAt)
      )
  have h₁ : ∀ x ∈ f '' W, ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 1 D (input z) := by
    rintro _ ⟨x,hx,rfl⟩
    exact input_cont.continuousAt.eventually ((hd x hx).eventually (by simp))
  have h₂ : ∀ x ∈ f '' W, ContinuousAt (sample ι D) x := by
    rintro _ ⟨x,hx,rfl⟩
    exact sample_cont (hi x hx) (hd x hx)
  obtain ⟨δ,hδ,ha⟩ := compact_transfer (hw.image_of_continuousOn hf) h₁ h₂
    (show 0 < min (r/2) (1/2:ℝ) by positivity)
  refine ⟨δ,hδ,fun q V J hq h₁ h₂ h₃ => ?_⟩
  have both (t : ℝ) (ht' : t ∈ T) (z : E) (hz : z ∈ R) :
      ContDiffAt ℝ 1 (error ι D q V J) (t,z) ∧
      ‖error ι D q V J (t,z)‖ < r/2 ∧
      ‖fderiv ℝ (fun v => error ι D q V J (t,v)) z‖ ≤ 1/2 := by
    have hx := hs (show (t,z) ∈ T ×ˢ R from ⟨ht',hz⟩)
    have hu := hm hx
    obtain ⟨hD,hdist⟩ := ha _ (mem_image_of_mem f hx) (center ι q V J (t,z)) (by
      simpa only [f,center,state,Prod.dist_eq,dist_self,max_lt_iff] using
        And.intro hδ (And.intro (h₁ _ hu) (And.intro (h₂ _ hu) (h₃ _ hu))))
    obtain ⟨hsm,eq'⟩ := derivative (hi _ hx) (hq.map _ hu) (hq.first _ hu) (hq.second _ hu) hD
    have eq := (derivative (hi _ hx) (h.map _ hu) (h.first _ hu) (h.second _ hu) (hd _ hx)).2
    have zero : (fun v => error ι D p X Y (t,v)) =ᶠ[𝓝 z] (fun _ => 0) := by
      filter_upwards [hb.mem_nhds hz] with u h
      exact he _ ⟨ht',h⟩
    unfold f at hdist
    rw [eq,eq'] at hdist
    simp only [he (t,z) ⟨ht',hz⟩,zero.fderiv_eq,
      (hasFDerivAt_const (𝕜 := ℝ) (0:E) z).fderiv,Prod.dist_eq,dist_zero_left,
      max_lt_iff,lt_min_iff] at hdist
    exact ⟨hsm,hdist.1.1,hdist.2.2.le⟩
  exact ⟨ht,hb,hc,hr,fun t ht z hz => (both t ht z hz).1,
    fun t ht z hz => (both t ht z hz).2.1,fun t ht z hz => (both t ht z hz).2.2⟩

end Stability.Period.Routing.Chart.Tube
