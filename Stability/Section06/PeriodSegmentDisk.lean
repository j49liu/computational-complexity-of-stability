import Stability.Section06.PeriodSegmentTube
import Stability.Section06.PeriodChartDisk

/-! # The smaller success disk in Theorem 7.3(i)

Use the transverse inverse error to put every true point strictly
inside a disk of normalized radius η/4. A single rational radius
then gives a positive margin at the rim for all such points. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Metric Stack Routing.Cross
open Stability.Period.Section (E)
open Radial.Lift.Transport (Ray)

variable {N : Set U} {R η σ : ℝ} {b : ℕ}

theorem Site.inner_point (s : Site N R η) (h : Width b R η) (hR : 1000 < R)
    (u : Bool → Word b) : ‖s.point h u‖ < 3*η/20 := by
  have hr : 0 < R := by linarith
  have hη := h.positive
  have he : radius R η / 2 < η/20 := by
    unfold radius
    rw [div_div,div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hd : dist (s.point h u) (encode R u) < η/20 :=
    (s.recover u h).choose_spec.2.2.trans he
  rw [dist_eq_norm] at hd
  linarith [norm_sub_norm_le (s.point h u) (encode R u),h.bound u]

theorem Site.place_radius (s : Site N R η) (h : Width b R η) (hR : 1000 < R)
    (d : Success) (hσ : 0 < σ)
    (he : ∀ x ∈ square η,
      s.embed x = ![(d.z 0:ℝ) + σ*x 0,(d.z 1:ℝ) + σ*x 1,(d.z 2:ℝ)])
    (u : Bool → Word b) :
    d.radiusSq (s.place h u) < (σ*η/4)^2 ∧ s.place h u 2 = d.center 2 := by
  have hη := h.positive
  let x := s.point h u
  have hx : x ∈ square η := (s.recover u h).choose_spec.1
  have hb (i : Fin 2) : (σ*x i)^2 ≤ (σ*(3*η/20))^2 := by
    have hi : |x i| ≤ 3*η/20 := (norm_le_pi_norm x i).trans (s.inner_point h hR u).le
    rw [sq_le_sq,abs_mul,abs_of_pos hσ,abs_of_pos (by positivity : 0 < σ*(3*η/20))]
    exact mul_le_mul_of_nonneg_left hi hσ.le
  change d.radiusSq (s.embed x) < _ ∧ s.embed x 2 = _
  rw [he x hx]
  refine ⟨?_,rfl⟩
  simp [Success.radiusSq,Success.center]
  nlinarith [hb 0,hb 1,show 0 < σ^2*η^2 by positivity]

/-- Even the closed disk is contained in the smaller open square
of normalized half-width η/3. -/
theorem Site.disk_coordinates (s : Site N R η) (d : Success) (hσ : 0 < σ)
    (hh : (d.h:ℝ) < σ*η/3)
    (he : ∀ x ∈ square η,
      s.embed x = ![(d.z 0:ℝ) + σ*x 0,(d.z 1:ℝ) + σ*x 1,(d.z 2:ℝ)])
    {y : U} (hy : y ∈ d.disk) :
    ∃ x ∈ square η, s.embed x = y ∧ ‖x‖ < η/3 := by
  have hp : 0 < (d.h:ℝ) := by exact_mod_cast d.positive
  have hη : 0 < η := pos_of_mul_pos_right (by linarith : 0 < σ*η) hσ.le
  let x : E := ![(y 0-d.center 0)/σ,(y 1-d.center 1)/σ]
  have small {t : ℝ} (ht : t^2 ≤ (d.h:ℝ)^2) : ‖t/σ‖ < η/3 := by
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hσ,div_lt_iff₀ hσ]
    exact (abs_le_of_sq_le_sq ht hp.le).trans_lt (by linarith)
  have hx : ‖x‖ < η/3 := by
    apply (pi_norm_lt_iff (by positivity)).mpr
    intro i
    fin_cases i
    · exact small ((le_add_of_nonneg_right (sq_nonneg _)).trans hy.1)
    · exact small ((le_add_of_nonneg_left (sq_nonneg _)).trans hy.1)
  have hm := section_mem hη (hx.trans (by linarith))
  refine ⟨x,hm,?_,hx⟩
  rw [he x hm]
  funext i
  fin_cases i
  · change d.center 0 + σ*((y 0-d.center 0)/σ) = y 0
    rw [mul_div_cancel₀ _ hσ.ne',add_sub_cancel]
  · change d.center 1 + σ*((y 1-d.center 1)/σ) = y 1
    rw [mul_div_cancel₀ _ hσ.ne',add_sub_cancel]
  · exact hy.2.symm

theorem Site.small_disk (s : Site N R η) (h : Width b R η) (hR : 1000 < R)
    (z : Fin 3 → ℚ) {σ : ℝ} (hσ : 0 < σ)
    (he : ∀ x ∈ square η, s.embed x = ![(z 0:ℝ) + σ*x 0,(z 1:ℝ) + σ*x 1,(z 2:ℝ)]) :
    ∃ d : Success, d.z = z ∧ σ*η/4 < (d.h:ℝ) ∧ (d.h:ℝ) < σ*η/3 ∧
      d.disk ⊆ N ∧ (∀ y ∈ d.disk, ∃ x ∈ square η, s.embed x = y) ∧
      ∀ u, Ray (d.Q (s.place h u)) := by
  have hη := h.positive
  obtain ⟨r,hl,hu⟩ := exists_rat_btwn (show σ*η/4 < σ*η/3 by
    linarith [mul_pos hσ hη])
  have hp : 0 < (r:ℝ) := (by positivity : 0 < σ*η/4).trans hl
  let d : Success := ⟨z,r,by exact_mod_cast hp⟩
  have cover (y) (hy : y ∈ d.disk) : ∃ x ∈ square η, s.embed x = y := by
    obtain ⟨x,hx,he,_⟩ := s.disk_coordinates d hσ hu he hy
    exact ⟨x,hx,he⟩
  refine ⟨d,rfl,hl,hu,?_,cover,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := cover y hy
    exact s.inside hx
  intro u
  obtain ⟨hr,hz⟩ := s.place_radius h hR d hσ he u
  exact (d.ray _).mpr ⟨hr.trans (sq_lt_sq' (by change -(r:ℝ) < _; linarith) hl),hz⟩

/-- The same positive lower bound for the real part works for all
word pairs, independently of the length of the execution. -/
theorem Site.place_margin (s : Site N R η) (h : Width b R η) (hR : 1000 < R)
    (d : Success) (hσ : 0 < σ) (hl : σ*η/4 < (d.h:ℝ))
    (he : ∀ x ∈ square η,
      s.embed x = ![(d.z 0:ℝ) + σ*x 0,(d.z 1:ℝ) + σ*x 1,(d.z 2:ℝ)]) :
    ∃ ε > 0, ∀ u, ε ≤ (d.Q (s.place h u)).re := by
  have hη := h.positive
  have hp : 0 < σ*η/4 := by positivity
  refine ⟨(d.h:ℝ)^2 - (σ*η/4)^2,sub_pos.mpr (sq_lt_sq' (by linarith) hl),fun u => ?_⟩
  rw [d.re]
  exact sub_le_sub_left (s.place_radius h hR d hσ he u).1.le _

end Stability.Period.Routing.Chart.Segment
