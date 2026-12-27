import Stability.Section07.ChartMotion

/-! Project a physical orbit to a solution of the chart equations.
The reading and the angular velocity have the same clock factor. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric

open Filter Topology Set

namespace Patch
variable {J l : ℕ} (P : Patch J) {a : ℝ} {K : ℝ} {e : ℕ}
variable {m p k : ℕ} {γ : ℚ} {i : Option (Fin 4)}
  {h : P.Fits l} {hv : P.Sound m} {hd : (P.lift h).Damps γ} {hk : 4*J ≤ k}

variable {x : E} {u : ℝ → E} (hf : LocallyLipschitz (P.sphere h hv hd p k hk i e).field)
  (hu : ODE.Solves (P.sphere h hv hd p k hk i e).field x u) (hx : x ≠ 0) (hr : radius x ≤ 1) (hw : vertical x ≠ 0)


include hf hu hx hw in
theorem stays {t : ℝ} (ht : 0 ≤ t) : vertical (u t) ≠ 0 := by
  obtain ⟨c,hc,hc'⟩ := (P.sphere h hv hd p k hk i e).hemisphere hf ((P.lift h).cont_off_zero _) hu hx ht
  exact hc'.trans_ne (mul_ne_zero hc.ne' hw)

def observe (hf : LocallyLipschitz (P.sphere h hv hd p k hk i e).field)
    (hu : ODE.Solves (P.sphere h hv hd p k hk i e).field x u) (hx : x ≠ 0) (hr : radius x ≤ 1) (hw : vertical x ≠ 0) :
    P.Orbit (val (Parameter.code m e)) := by
  have hc := hu.2.continuousOn
  have hc' (j : Fin 4) : ContinuousOn (fun t => coord (u t) j) (Ici 0) :=
    ((continuous_apply j).comp (sep 2).symm.continuous).comp_continuousOn hc
  have hne (t : ℝ) (ht : 0 ≤ t) := P.stays hf hu hx hw ht
  have hangle := (P.sphere h hv hd p k hk i e).law.angle hf (parity_cont _ _ _) hu hx hr 0
  have hs := radius_cont.comp_continuousOn hc
  refine ⟨fun t => point (u t),fun t => radius (u t)^2,fun t =>
    radius (u t)^(P.sphere h hv hd p k hk i e).d * parity k J i (u t) * (vertical (u t) / radius (u t))^(2*l),
    continuousOn_pi.mpr (fun j => (hc' j.castSucc).div (hc' w) (fun t ht => hne t ht)),
    hs.pow 2,fun t ht => ⟨sq_pos_of_pos (hangle.pos ht),
      pow_le_one₀ (hangle.pos ht).le (hangle.inside ht)⟩,?_,?_,
    fun j t ht => P.chart h hv hd p k hk i e hu j ht (hne t ht.le)⟩
  · exact ((hs.pow (P.sphere h hv hd p k hk i e).d).mul ((parity_cont _ _ _).comp_continuousOn hc)).mul
      (((hc' w).div hs (fun _ ht => (hangle.pos ht).ne')).pow _)
  intro t ht
  have he := hangle.inside ht
  have hp := hangle.pos ht
  have hh : 0 < parity k J i (u t) := by
    have hb := (abs_le.mp (parity_small hk i (u t) he)).1
    have hl := pow_le_one₀ (sq_nonneg _) (pow_le_one₀ hp.le he (n := 2)) (n := k-4*J)
    linarith
  exact mul_pos (mul_pos (pow_pos hp _) hh) ((delay_eq l (hne t ht)) ▸ delay_pos l _)

theorem angular (t : ℝ) (ht : 0 ≤ t) :
    (P.sphere h hv hd p k hk i e).law.angular (u t) =
      (P.observe hf hu hx hr hw).c t * P.gain (val (Parameter.code m e)) (point (u t)) (radius (u t)^2) := by
  change radius (u t)^(P.sphere h hv hd p k hk i e).d * (parity k J i (u t) * (P.lift h).rate (val (Parameter.code m e)) (u t)) =
    radius (u t)^(P.sphere h hv hd p k hk i e).d * parity k J i (u t) * (vertical (u t) / radius (u t))^(2*l) * _
  rw [P.gain_eq h _ _ (P.stays hf hu hx hw ht)]
  ring

theorem turn (z : ℝ) : (P.observe hf hu hx hr hw).Turn z ((P.sphere h hv hd p k hk i e).law.phase u z) := by
  have H := (P.sphere h hv hd p k hk i e).law.angle hf (parity_cont _ _ _) hu hx hr z
  refine ⟨by simp,H.cont,fun t ht => ?_⟩
  have hvel := H.velocity t ht
  rw [P.angular hf hu hx hr hw t ht.le] at hvel
  exact hvel

end Patch
end Stability.Radial.Lift
