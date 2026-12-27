import Stability.Section06.PeriodChartProbe

/-! # The success marker and its global orientation

The preimage of the positive ray is the open disk in its affine plane.
The orientation test is imposed before multiplication by the fourth
power of the marker norm, on the whole closed disk. -/
noncomputable section
namespace Stability.Period.Routing.Chart
open Routing.Cross Set
open Radial.Lift (Probe readAt)
open Radial.Lift.Transport (Ray)

structure Success where
  z : Fin 3 → ℚ
  h : ℚ
  positive : 0 < h

def vertical : Form := ContinuousLinearMap.proj 2

namespace Success
variable (d : Success)

def center : U := fun i => d.z i
def coord (i : Fin 3) : Poly := MvPolynomial.X i - MvPolynomial.C (d.z i)
def R : Poly := MvPolynomial.C (d.h ^ 2) - (d.coord 0 ^ 2 + d.coord 1 ^ 2)
def W : Poly := d.coord 2
def Q := Cross.marker d.R d.W

def radiusSq (x : U) := (x 0 - d.center 0)^2 + (x 1 - d.center 1)^2
def disk := {x : U | d.radiusSq x ≤ (d.h : ℝ)^2 ∧ x 2 = d.center 2}

theorem compact : IsCompact d.disk := by
  have hp : 0 < (d.h : ℝ) := by exact_mod_cast d.positive
  have hc : IsClosed d.disk := by
    apply IsClosed.inter
    · exact isClosed_le (show Continuous d.radiusSq from by unfold radiusSq; fun_prop) continuous_const
    · exact isClosed_eq (continuous_apply _) continuous_const
  apply (isCompact_closedBall d.center (d.h : ℝ)).of_isClosed_subset hc
  rintro x ⟨hx,he⟩
  rw [Metric.mem_closedBall,dist_eq_norm,pi_norm_le_iff_of_nonneg hp.le]
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs]
  apply abs_le_of_sq_le_sq _ hp.le
  unfold radiusSq at hx
  fin_cases i
  · exact (le_add_of_nonneg_right (sq_nonneg _)).trans hx
  · exact (le_add_of_nonneg_left (sq_nonneg _)).trans hx
  · simpa [he] using sq_nonneg (d.h : ℝ)

theorem read_r (x : U) : read d.R x = (d.h : ℝ)^2 - d.radiusSq x := by
  simp [read,R,coord,radiusSq,center]

theorem read_w (x : U) : read d.W x = x 2 - d.center 2 := by
  simp [read,W,coord,center]

theorem derivative (x : U) : fderiv ℝ (read d.W) x = vertical := by
  rw [funext d.read_w]
  exact ((hasFDerivAt_apply (𝕜:=ℝ) 2 x).sub_const (d.center 2)).fderiv

theorem re (x : U) : (d.Q x).re = (d.h : ℝ)^2 - d.radiusSq x := by
  rw [← d.read_r]
  simp [Q,Cross.marker]

theorem im (x : U) : (d.Q x).im = x 2 - d.center 2 := by
  rw [← d.read_w]
  simp [Q,Cross.marker]

theorem ray (x : U) : Ray (d.Q x) ↔ d.radiusSq x < (d.h : ℝ)^2 ∧ x 2 = d.center 2 := by
  rw [Ray,d.re,d.im,sub_pos,sub_eq_zero]

theorem ray_mem {x : U} (hr : Ray (d.Q x)) : x ∈ d.disk :=
  ⟨((d.ray x).mp hr).1.le,((d.ray x).mp hr).2⟩

theorem meets : Ray (d.Q d.center) := by
  rw [d.ray]
  have hp : 0 < (d.h : ℝ) := by exact_mod_cast d.positive
  simpa [radiusSq] using pow_pos hp 2

theorem vanishes (x : U) :
    d.Q x = 0 ↔ d.radiusSq x = (d.h : ℝ)^2 ∧ x 2 = d.center 2 := by
  rw [Complex.ext_iff,d.re,d.im,Complex.zero_re,Complex.zero_im,sub_eq_zero,sub_eq_zero]
  exact and_congr eq_comm Iff.rfl

variable {H : Fin 3 → Poly}

/-- The direction of the crossing holds everywhere in three-space. -/
theorem global_up (hv : ∀ x ∈ d.disk, 0 < vertical (eval H x)) (x : U) (hr : Ray (d.Q x)) :
    0 < read (angular H d.R d.W) x ∧ 0 < vertical (eval (boost d.R d.W H) x) := by
  have h := hv x (d.ray_mem hr)
  refine ⟨angular_up _ _ _ _ hr (by rwa [d.derivative]),?_⟩
  have hn : d.Q x ≠ 0 := fun e => by simpa [e] using hr.1
  rw [eval_boost,map_smul,smul_eq_mul]
  exact mul_pos (pow_pos (norm_pos_iff.mpr hn) _) h

theorem probe_oriented (hv : ∀ x ∈ d.disk, 0 < vertical (eval H x)) (a : ℝ) :
    let L := probe H d.R d.W
    (∃ x, Ray (L.Q a x)) ∧
      ∀ x, Ray (L.Q a x) → 0 < readAt a x (Probe.diff L.F L.Y) := by
  dsimp only
  rw [probe_q]
  refine ⟨⟨d.center,d.meets⟩,fun x hr => ?_⟩
  rw [probe_vertical,d.derivative]
  exact hv x (d.ray_mem hr)

end Success
end Stability.Period.Routing.Chart
