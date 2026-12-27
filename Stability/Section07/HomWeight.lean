import Stability.Section07.ChartLifts
import Stability.Section07.ClearTests

/-! Clearing the inspection denominator with an explicit lower
bound along each protected execution of the infinite interpreter. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport

open Radial Radial.Lift Scalar Numeric Plane Sensor
open Filter Topology
open Period.Routing.Chart (probe_field probe_q read_promote)
variable {K : ℝ} {P : Radial.Lift.Chart} {F : Constants K} {e n J l : ℕ}
  {v : ℝ → U} {r : ℚ} {S Ψ : Test} {A : Lift.Polynomial}
  {M B : ℝ} {hr : 0 < (r:ℝ)} {hw : F.w = 2*π*(r:ℝ)}

def StaticWeight (Z : Probe.Site K) (S : Test) (A : Lift.Polynomial) (J : ℕ) :=
  ∀ e z, readAt (Z.param e) z A =
    factor Z.D Z.Y (Z.param e) z (Z.param e)^J * test Z.D Z.Y S (Z.param e) z (Z.param e)

theorem static_weight (Z : Probe.Site K) (S : Test) : ∃ J A, StaticWeight Z S A J := by
  obtain ⟨J,hJ⟩ := (clears Z.D Z.Y S).exists
  obtain ⟨p,_,_,hp⟩ := Grade.substitute hJ
  exact ⟨J,p.coeff 0,fun e => hp _ (Inspection.positive _ _)⟩

variable {Z : Probe.Site K}

theorem StaticWeight.positive (h : StaticWeight Z S A J) (e l : ℕ) (z : U) :
    0 < delay l z * readAt (Z.param e) z A ↔
    0 < test Z.D Z.Y S (Z.param e) z (Z.param e) := by
  rw [h,mul_pos_iff_of_pos_left (delay_pos _ _),
    mul_pos_iff_of_pos_left (pow_pos (factor_pos _ _ _ _ (show 0 < Z.param e from Inspection.positive _ _)) _)]

theorem StaticWeight.lower (h : StaticWeight Z S A J) (e : ℕ) (z : U)
    (ht : 1 ≤ test Z.D Z.Y S (Z.param e) z (Z.param e)) :
    (Z.param e)^(4*J) ≤ readAt (Z.param e) z A := by
  rw [h,pow_mul]
  have ha : 0 < Z.param e := Inspection.positive _ _
  apply le_trans _ (le_mul_of_one_le_right (pow_pos (factor_pos _ _ _ _ ha) J).le ht)
  apply pow_le_pow_left₀ (by positivity)
  rw [show Z.param e ^ 4 = Z.param e ^ 2 * Z.param e ^ 2 by ring]
  unfold factor
  exact mul_le_mul (le_add_of_nonneg_right (sq_nonneg _))
    (le_add_of_nonneg_right (sq_nonneg _)) (by positivity) (by positivity)


theorem StaticWeight.selected (h : StaticWeight (P.site F r hr hw) S A J)
    (hp : (P.site F r hr hw).R.Pass (P.site F r hr hw).D (P.site F r hr hw).Y S Ψ)
    (hv : P.Visits F e n B v) (hm : ∀ z ∈ P.C, radius (embed z) ≤ M) (l : ℕ) (t : ℝ) :
    (M⁻¹)^(2*l) * val (Parameter.code F.m e)^(4*J) ≤
      delay l (v t) * readAt (val (Parameter.code F.m e)) (v t) A := by
  let Z := P.site F r hr hw
  have ha : 0 < (F.frame e).a := Inspection.positive _ _
  have hb : |(F.frame e).a / Chart.scale F e - 1| ≤ F.δ/2 :=
    (F.relative e).le.trans (by linarith [F.positive])
  have hmem : pair (v t) (sensor Z.D Z.Y (Z.param e) (v t) (Z.param e)) ∈ Z.R.first := by
    simp only [Z,sensor,Chart.site,read_promote]
    exact protected_mem hv.live hv.left (Chart.scale_pos F e) ha hb t
  have hh := h.lower e (v t) (hp.2.1 _ hmem)
  have hle := hm _ (hv.live.live t)
  have hM := (section_pos (v t)).trans_le hle
  have he := Inspection.positive F.m e
  exact mul_le_mul (pow_le_pow_left₀ (by positivity)
    (inv_anti₀ (section_pos (v t)) hle)
    _) hh (by positivity) (delay_pos _ _).le

end Stability.Homogeneous
