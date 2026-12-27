import Stability.Section07.HomPath

/-! The logarithm of the radius and the phase differ by a constant. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport
open Period.Routing.Chart.Segment Period.Routing.Cross

variable {d : Countdown.Devices} {b : ℕ} {f : Panel.Symbol d.m d.H ≃ Stack.Letter b}
  {R η : ℝ} {N : Set U} {G : U → U} {o : CounterChart d f N G R η}
  {γ : ℝ → U} {a c : ℝ} {e r : ℕ}
variable {m : Marker o} {v B : ℝ → ℝ}

open MeasureTheory intervalIntegral
open Complex in
theorem whole_phase {q y : ℝ → ℂ} (hq : Continuous q)
    (hy : ∀ t, HasDerivAt y (q t * y t) t) {r : ℝ} (hr : 0 < r)
    (h₀ : y 0 ≠ 0) :
    ∃ θ : ℝ → ℝ, (∀ t, HasDerivAt θ (r * (q t).im) t) ∧
      ∀ t, Ray (y t) ↔ ∃ j : ℤ, θ t = (j:ℝ) * (2*Real.pi*r) := by
  obtain ⟨z,_,hi⟩ := starts h₀ hr
  let P (t : ℝ) := ∫ s in (0:ℝ)..t, q s
  have hz₀ : P 0 = 0 := by simp [P]
  have hd (t) : HasDerivAt P (q t) t :=
    integral_hasDerivAt_right (hq.intervalIntegrable _ _)
      (hq.stronglyMeasurableAtFilter _ _) hq.continuousAt
  have he (t) : y t = exp (P t) * y 0 := by
    have h := two_sided (f := fun s => exp (-P s) * y s) (fun s => by
      convert (hd s).neg.cexp.fun_mul (hy s) using 1
      ring) t
    rw [hz₀,neg_zero,Complex.exp_zero,one_mul] at h
    rw [← h,← mul_assoc,← Complex.exp_add,add_neg_cancel,Complex.exp_zero,one_mul]
  refine ⟨fun t => z + r*(P t).im,fun t => ?_,fun t => ?_⟩
  · exact ((imCLM.hasFDerivAt.comp_hasDerivAt t (hd t)).const_mul r).const_add z
  rw [he]
  exact ray_of_factor hr hi (by ring)


namespace Moving
variable (p : Moving m e γ v B)
include p

theorem phase :
    ∃ z : ℝ, ∀ t, Ray (m.Q (γ t)) ↔ ∃ j : ℤ, B t + z = (j:ℝ)*(2*π) := by
  let q (t : ℝ) := v t • logarithmic G m.Q (γ t)
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (p.flow t).continuousAt
  have hq : Continuous q := p.speed.smul
    ((((m.smooth.continuous_fderiv one_ne_zero).clm_apply o.smooth.continuous).comp hc).div
      (m.smooth.continuous.comp hc) p.avoids)
  have hy (t) : HasDerivAt (m.Q ∘ γ) (q t * m.Q (γ t)) t := by
    unfold q
    rw [logarithmic,smul_mul_assoc,div_mul_cancel₀ _ (p.avoids t),← map_smul]
    exact ((m.smooth.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t (p.flow t)
  obtain ⟨φ,hd,hr⟩ := whole_phase hq hy zero_lt_one (p.avoids 0)
  refine ⟨φ 0 - B 0,fun t => ?_⟩
  have he := two_sided (f := fun s => φ s - B s) (fun s => by
    simpa [q,Complex.smul_im] using (hd s).fun_sub (p.radial s)) t
  rw [show B t + (φ 0 - B 0) = φ t by linarith]
  simpa using hr t

end Moving

end Stability.Homogeneous
