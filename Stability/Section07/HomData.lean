import Stability.Section07.HomCodes
import Stability.Section07.Probe

/-! A fixed pair of polynomial columns supplies exact degrees
2l+3 and 2l+4 simultaneously, for all sufficiently large l. -/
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

open Filter Topology

structure Data (m : Marker o) (q : ℕ → QCode) where
  code : Computable q
  P : Fin 3 → Lift.Polynomial
  H : Lift.Polynomial
  V : ℕ → U → ℝ
  speed : ∀ e, Speed m e (V e)
  motion : ∀ e z, Probe.field P (val (q e)) z = V e z • G z
  rate : ∀ e z, readAt (val (q e)) z H = V e z * (logarithmic G m.Q z).im

namespace Data
variable (s : Data m q) {l : ℕ}

def patch : Patch 0 := ⟨fun _ => s.P,fun _ => s.H⟩
def field (h : s.patch.Fits l) := (s.patch.lift h).part 0 0

theorem form (h : s.patch.Fits l) :
    VectorForm (2*(l+1)+1) (s.field h) := (s.patch.lift h).part_form 0 0

theorem scaled (l e : ℕ) : Speed m e (fun z => delay l z * s.V e z) := by
  have hv := s.speed e
  have pos z := delay_pos l z
  refine ⟨?_,fun z hz => by rw [hv.rim _ hz,mul_zero],
    fun z hz => mul_pos (pos z) (hv.disk _ hz),fun z hz =>
    hv.test _ ((mul_pos_iff_of_pos_left (pos z)).mp hz),
    fun γ c hs t ht => mul_pos (pos _) (hv.positive _ _ hs t ht)⟩
  have hc : Continuous (delay l) :=
    ((radius_cont.comp embed_diff.continuous).inv₀ (fun z => (section_pos z).ne')).pow _
  exact hc.mul hv.continuous

end Data

end Stability.Homogeneous

