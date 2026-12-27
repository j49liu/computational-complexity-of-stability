import Stability.Section07.ChartVisits
import Stability.Section07.HomBlowup
import Stability.Section08.TensorClock

/-! # From chart visits to a bounded sequence of angular return times

Integrate the reciprocal speed along the selected chart trajectory.
Compactness gives an upper bound on the speed, so the new clock covers
both time directions. The lower bound controls each gap separately. -/
noncomputable section
namespace Stability.Radial.Lift.Chart.Visits
open Set Real Stability.Uniform
open Transport (Ray)

variable {K B m : ℝ} {F : Constants K} {P : Chart} {e n : ℕ}
    {v : ℝ → U} {L : U → ℝ} (h : P.Visits F e n B v)
include h

/-- Select an infinite increasing sequence of hits in chart time.
They need not be consecutive. -/
theorem hits :
    ∃ s : ℕ → ℝ, StrictMono s ∧ (∀ i, s (i+1) - s i ≤ B) ∧ ∀ i, P.hit (v (s i)) := by
  choose next hn hb hh using h.next
  let s := Nat.rec (motive := fun _ => ℝ) (next 0) (fun _ t => next t)
  have step (i : ℕ) : s (i+1) = next (s i) := rfl
  refine ⟨s,strictMono_nat_of_lt_succ (fun i => by rw [step]; exact hn _),?_,?_⟩
  · intro i
    rw [step]
    linarith [hb (s i)]
  intro i
  cases i with
  | zero => exact hh 0
  | succ i => exact hh (s i)

/-- The new curve traverses the same points as v. Its speed is scaled
by L, and an interval of chart length l takes at most l/m units of
angular time. -/
theorem reparametrize (hL : Continuous L) (hm : 0 < m) (hmin : ∀ t, m ≤ L (v t)) :
    ∃ (γ : ℝ → U) (φ : ℝ → ℝ), StrictMono φ ∧ Function.Surjective φ ∧ φ 0 = 0 ∧
      (∀ t, γ (φ t) = v t) ∧ (∀ t, HasDerivAt γ (L (γ t) • P.G (γ t)) t) ∧
      ∀ a b, a ≤ b → φ b - φ a ≤ (b-a)/m := by
  let c := fun t => (L (v t))⁻¹
  have hv : Continuous v := continuous_iff_continuousAt.mpr fun t =>
    (h.live.move t).continuousAt
  have hp (t) := hm.trans_le (hmin t)
  have hc : Continuous c := (hL.comp hv).inv₀ (fun t => (hp t).ne')
  have hpos (t) : 0 < c t := inv_pos.mpr (hp t)
  obtain ⟨M,hM⟩ := P.compact.exists_bound_of_continuousOn hL.continuousOn
  have upper (t) : L (v t) ≤ M := (le_abs_self _).trans (hM _ (h.live.live t))
  have onto : Function.Surjective (clock c) := Tensor.clock_onto hc
    (inv_pos.mpr ((hp 0).trans_le (upper 0))) (fun t => inv_anti₀ (hp t) (upper t))
  obtain ⟨γ,hγ⟩ := clock_curve (f := fun x => L x • P.G x) (γ := v) hc hpos (by
    intro t
    rw [show c t = (L (v t))⁻¹ from rfl,inv_smul_smul₀ (hp t).ne']
    exact h.live.move t)
  refine ⟨γ,clock c,clock_mono hc hpos,onto,clock_zero _,fun t => (hγ t).1,?_,?_⟩
  · intro s
    obtain ⟨t,rfl⟩ := onto s
    rw [(hγ t).1]
    exact (hγ t).2
  intro a b hab
  have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab
    (hc.intervalIntegrable _ _) (intervalIntegrable_const (c := m⁻¹))
    (fun t _ => inv_anti₀ hm (hmin t))
  rw [intervalIntegral.integral_const,smul_eq_mul,← div_eq_mul_inv] at hi
  unfold clock
  rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  exact hi

/-- Start angular time at a success and retain the common gap bound. -/
theorem timed (hL : Continuous L) (hm : 0 < m) (hmin : ∀ t, m ≤ L (v t)) :
    ∃ (γ : ℝ → U) (τ : ℕ → ℝ), (∀ t, HasDerivAt γ (L (γ t) • P.G (γ t)) t) ∧
      (∀ t ∈ Ici 0, 0 < L (γ t)) ∧ (∀ t, P.success.Q (γ t) ≠ 0) ∧
      StrictMono τ ∧ τ 0 = 0 ∧ (∀ i, τ (i+1) - τ i ≤ B/m) ∧
      (∀ i, Ray (P.success.Q (γ (τ i)))) ∧ ∀ t, γ t ∈ P.C := by
  obtain ⟨s,hs,hgap,hh⟩ := h.hits
  obtain ⟨γ,φ,hφ,onto,_,he,hγ,hbound⟩ := h.reparametrize hL hm hmin
  have mem (t) : γ t ∈ P.C := by
    obtain ⟨a,rfl⟩ := onto t
    rw [he]
    exact h.live.live a
  have pos (t) : 0 < L (γ t) := by
    obtain ⟨a,rfl⟩ := onto t
    rw [he]
    exact hm.trans_le (hmin a)
  let a := φ (s 0)
  refine ⟨fun t => γ (t+a),fun i => φ (s i)-a,fun t => (hγ (t+a)).comp_add_const t a,
    fun t _ => pos _,fun t => P.avoids _ (P.contained (mem _)),
    fun i j hij => sub_lt_sub_right (hφ (hs hij)) _,sub_self _,?_,?_,fun t => mem _⟩
  · intro i
    rw [sub_sub_sub_cancel_right]
    exact (hbound _ _ (hs (Nat.lt_succ_self i)).le).trans
      (div_le_div_of_nonneg_right (hgap i) hm.le)
  intro i
  simp only [sub_add_cancel,he]
  exact hh i

end Stability.Radial.Lift.Chart.Visits

namespace Stability.Homogeneous.Damped
open Plane Radial Radial.Lift
variable {X : E → E} {k : ℕ} {δ T K B m : ℝ} {F : Constants K}
    {P : Radial.Lift.Chart} {e n : ℕ} {v : ℝ → U} {L : U → ℝ}

/-- Any computable upper bound on the new gap may be used to set the
damping, without changing the chosen chart trajectory. -/
theorem escape_of_visits (p : Damped X k δ P.G P.success.Q L) (hk : 0 < k)
    (hδ : δ = 1/(1+T)) (h : P.Visits F e n B v) (hm : 0 < m)
    (hmin : ∀ t, m ≤ L (v t)) (hT : B/m ≤ T) :
    ∃ x ∈ P.C, P.hit x ∧ Escapes X (north x) ∧ ¬ODE.LS X ∧ ¬ODE.LAS X ∧ ¬ODE.GAS X := by
  obtain ⟨γ,τ,hγ,hp,hz,ht,h₀,hb,hh,hc⟩ := h.timed p.speed hm hmin
  exact ⟨γ 0,hc 0,by simpa only [h₀,Radial.Lift.Chart.hit] using hh 0,
    p.escape hk hδ hγ hp hz ht h₀ (fun i => (hb i).trans hT) hh⟩

end Stability.Homogeneous.Damped
