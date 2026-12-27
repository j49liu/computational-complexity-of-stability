import Stability.Section06.PeriodSegmentWork

/-! # A rational success disk in a straight room

The disk of radius 3η/2 covers the entire success square. It fits
inside the room of transverse radius 2η and stays clear of the other
sites because their first coordinates differ by at least one. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment.WireEmbedding
open Set Metric Stack Routing.Cross
open Stability.Period.Section (E)
open Stability.Radial.Lift.Transport (Ray)

variable {b : ℕ} {R η : ℝ} {I A : Type} {p : Wire.Block I A}
  {f : Transfer.Letter I A ≃ Letter b} (v : WireEmbedding p f R η) (i : p.Q)

def marker (δ : ℚ) (hδ : 0 < δ) : Success where
  z := ![(v.label i:ℚ),0,0]
  h := 3*δ/2
  positive := by positivity

variable {δ : ℚ} (hδ : 0 < δ)

theorem marker_center :
    (v.marker i δ hδ).center = ![(v.label i:ℝ),0,0] := by
  funext k
  fin_cases k <;> simp [marker,Success.center]

theorem marker_height (h : η = (δ:ℝ)) :
    ((v.marker i δ hδ).h : ℝ) = 3*η/2 := by
  simp [marker,h]

theorem marker_radius (h : η = (δ:ℝ)) :
    2*(3*η/4)^2 < ((v.marker i δ hδ).h : ℝ)^2 := by
  have hp : 0 < η := h.symm ▸ (show (0:ℝ) < δ by exact_mod_cast hδ)
  rw [v.marker_height i hδ h]
  nlinarith [sq_pos_of_pos hp]

theorem marker_disk (h : η = (δ:ℝ)) : (v.marker i δ hδ).disk ⊆ v.rooms := by
  have hp : 0 < η := h.symm ▸ (show (0:ℝ) < δ by exact_mod_cast hδ)
  rintro u ⟨hr,he⟩
  rw [Success.radiusSq,v.marker_center,v.marker_height i hδ h] at hr
  rw [v.marker_center] at he
  simp at hr he
  let x : E := ![u 0 - (v.label i:ℝ),u 1]
  have hx : x ∈ closedBall (0:E) (2*η) := by
    apply mem_closedBall_zero_iff.mpr
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro k
    rw [Real.norm_eq_abs]
    apply le_trans _ (show 3*η/2 ≤ 2*η by linarith)
    apply abs_le_of_sq_le_sq _ (by positivity)
    fin_cases k
    · exact (le_add_of_nonneg_right (sq_nonneg _)).trans hr
    · exact (le_add_of_nonneg_left (sq_nonneg _)).trans hr
  refine mem_iUnion.mpr ⟨i,(0,x),⟨⟨by norm_num,by norm_num⟩,hx⟩,?_⟩
  funext k
  fin_cases k <;> simp [atSite,horizontal,siteCenter,x,he]

theorem marker_ray (h : η = (δ:ℝ)) {x : E} (hx : x ∈ square η) :
    Ray ((v.marker i δ hδ).Q (v.atSite i (0,x))) := by
  have hn : ‖x‖ < 3*η/4 := mem_ball_zero_iff.mp hx
  have hb (k : Fin 2) : (x k)^2 ≤ (3*η/4)^2 := by
    rw [sq_le_sq]
    exact ((norm_le_pi_norm x k).trans hn.le).trans (le_abs_self _)
  rw [Success.ray,Success.radiusSq,v.marker_center]
  simp [atSite,horizontal,siteCenter]
  linarith [hb 0,hb 1,v.marker_radius i hδ h]

theorem marker_square (h : η = (δ:ℝ)) {x : E} (hx : x ∈ square η) :
    v.atSite i (0,x) ∈ (v.marker i δ hδ).disk :=
  (v.marker i δ hδ).ray_mem (v.marker_ray i hδ h hx)

theorem marker_only (h : η = (δ:ℝ)) (hs : η < 1/4) {k : p.Q} {x : E}
    (hx : ‖x‖ ≤ 2*η) (hu : v.atSite k (0,x) ∈ (v.marker i δ hδ).disk) : k = i := by
  have hp : 0 < η := h.symm ▸ (show (0:ℝ) < δ by exact_mod_cast hδ)
  have hr := hu.1
  rw [Success.radiusSq,v.marker_center,v.marker_height i hδ h] at hr
  simp [atSite,horizontal,siteCenter] at hr
  have ha := abs_le.mp (abs_le_of_sq_le_sq
    ((le_add_of_nonneg_right (sq_nonneg _)).trans hr) (by positivity))
  have hb := abs_le.mp (show |x 0| ≤ 2*η from (norm_le_pi_norm x 0).trans hx)
  have hl : v.label k < v.label i + 1 := by
    exact_mod_cast (show (v.label k:ℝ) < (v.label i:ℝ) + 1 by linarith)
  have hu' : v.label i < v.label k + 1 := by
    exact_mod_cast (show (v.label i:ℝ) < (v.label k:ℝ) + 1 by linarith)
  exact v.label.injective (by omega)

theorem marker_ne_zero (h : η = (δ:ℝ)) (hs : η < 1/4) (k : p.Q) {x : E}
    (hx : x ∈ square η) : (v.marker i δ hδ).Q (v.atSite k (0,x)) ≠ 0 := by
  intro hz
  have hn : ‖x‖ < 3*η/4 := mem_ball_zero_iff.mp hx
  have he := ((v.marker i δ hδ).vanishes _).mp hz
  have hk : k = i := v.marker_only i hδ h hs (by linarith [norm_nonneg x]) ⟨he.1.le,he.2⟩
  subst k
  have hr := (v.marker_ray i hδ h hx).1
  simp [hz] at hr

end Stability.Period.Routing.Chart.Segment.WireEmbedding
