import Stability.Section07.HomData
import Stability.Section07.ClearTests

/-! Clearing the test at the fixed scale. The polynomial supplied by
the separator may depend on all three compactified features. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport
open Period.Routing.Chart.Segment

open Plane Plane.Pad.Power Radial Radial.Lift
variable {F T : E → E} {x : E} {y : ℝ → E} {k : ℕ}
variable {d : Countdown.Devices} {b : ℕ} {f : Panel.Symbol d.m d.H ≃ Stack.Letter b}
  {R η : ℝ} {N : Set U} {G : U → U} {o : CounterChart d f N G R η}
  {γ : ℝ → U} {a c : ℝ} {e r : ℕ}
variable {m : Marker o} {L : U → ℝ}
open Scalar Numeric
variable {A : Family} {q : ℕ → QCode}

open Sensor
structure InspectionData (m : Marker o) (q : ℕ → QCode) where
  code : Computable q
  pos : ∀ e, 0 < val (q e)
  probe : Probe
  base : ∀ e, Probe.field probe.F (val (q e)) = G
  mark : ∀ e, probe.Q (val (q e)) = m.Q
  D : Lift.Polynomial
  Y : Lift.Polynomial
  S : Test
  disk : ∀ e z, Ray (m.Q z) → 0 < test D Y S (val (q e)) z (val (q e))
  test_pos : ∀ e z, 0 < test D Y S (val (q e)) z (val (q e)) →
    z ∈ N ∧ ∀ x ∈ square η, z = (o.net.site o.inspect).embed x →
      1/2 < o.readout z/o.a e ∧ o.readout z/o.a e < 2
  selected : ∀ e γ c, Selected o e γ c → ∀ t ∈ Icc 0 c,
    0 < test D Y S (val (q e)) (γ t) (val (q e))

theorem clear_static (D Y : Lift.Polynomial) (S : Test) :
    ∃ P : Lift.Polynomial, ∀ a, 0 < a → ∀ z,
      (0 < readAt a z P ↔ 0 < test D Y S a z a) := by
  obtain ⟨J,hJ⟩ := (clears D Y S).exists
  obtain ⟨p,_,_,hp⟩ := Grade.substitute hJ
  refine ⟨p.coeff 0,fun a ha z => ?_⟩
  rw [hp a ha, mul_pos_iff_of_pos_left (pow_pos (factor_pos D Y a z ha) J)]

namespace InspectionData
variable (s : InspectionData m q)

theorem norm_ne (e : ℕ) (z : U) :
    readAt (val (q e)) z s.probe.normSq ≠ 0 ↔ m.Q z ≠ 0 := by
  rw [← s.mark e]
  apply not_congr
  rw [Complex.ext_iff,Probe.Q,Probe.re,Probe.im,Complex.zero_re,Complex.zero_im,
    Probe.normSq,map_add,map_pow,map_pow]
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg (readAt (val (q e)) z s.probe.R),
      sq_nonneg (readAt (val (q e)) z s.probe.Y)]
  rintro ⟨h₁,h₂⟩
  simp [h₁,h₂]

theorem logarithm (e : ℕ) (z : U) :
    readAt (val (q e)) z s.probe.g = readAt (val (q e)) z s.probe.normSq ^ 2 *
      (logarithmic G m.Q z).im := by
  by_cases hz : m.Q z = 0
  · rw [s.probe.zero _ _ (by rw [s.mark,hz]),logarithmic,hz,div_zero,Complex.zero_im,mul_zero]
  have hf : Probe.field s.probe.G (val (q e)) z =
      (readAt (val (q e)) z s.probe.normSq)^2 • G z := by
    rw [← congrFun (s.base e) z]
    funext i
    simp [Probe.field,Probe.G]
  have h := s.probe.chain_rule (val (q e)) z
  rw [s.mark,hf,map_smul] at h
  have he := congrArg Complex.im ((div_eq_iff hz).mpr h)
  simpa only [smul_div_assoc,Complex.smul_im,smul_eq_mul,logarithmic,Probe.H,Probe.im] using he.symm
end InspectionData

end Stability.Homogeneous
