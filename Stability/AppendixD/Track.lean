import Stability.AppendixD.SelectedMoments
import Stability.AppendixD.Revolutions
import Stability.AppendixD.Physical.Advance
import Stability.AppendixD.GeneralScale

/-! # Correcting the lifted angle on a live interval

The parameter σ and the schedule are constant on the whole trajectory.
The physical rate of the clock need not be bounded away from zero.
-/
noncomputable section
namespace Stability.Isolation.Physical
open Plane LocalFlow Real Set Filter Topology Passage ClockTime Stability.Isolation.Geometry
open Offsets (Plan Test M)

variable {f g : Test} {p : Plan f g} {m : Model} {x : State} {e : ℕ}
  {z : p.Choice} {σ a b t ρ : ℝ}

structure Track (z : p.Choice) (e : ℕ) (σ : ℝ) (m : Model) (x : State) where
  data : Data m
  c : m.c = z.limit e
  pos : 0 < σ
  small : σ < z.limit e
  parameter : s m.c x = σ
  l : Angles m x

namespace Track
variable (r : Track z e σ m x)

def wave := z.oscillation r.pos r.small.le
def phase (t : ℝ) := r.l.p t - r.wave.P (r.l.θ t) + 2

include r

theorem inside : s m.c x < m.c := by rw [r.parameter,r.c]; exact r.small
theorem positive : 0 < s m.c x := r.parameter.symm ▸ r.pos

theorem speed (ht : 0 ≤ t) (hl : Live m.field x t) :
    0 < 2*m.B (run m.field x t) :=
  r.data.clock_pos r.positive r.inside ht hl

theorem active (ht : 0 ≤ t) (hl : Live m.field x t) : 0 < radius m x t :=
  X_pos (r.data.ne_zero r.inside ht hl)

theorem log_deriv (ht : 0 ≤ t) (hl : Live m.field x t) :
    HasDerivAt (heightAt m x) (2*m.A (run m.field x t)) t :=
  log_X_deriv (B := m.B _) (C := m.C _) (solves_lip r.data.lip hl)
    (r.data.ne_zero r.inside ht hl)

theorem radius_deriv (hl : Live m.field x t) :
    HasDerivAt (radius m x) (2*m.A (run m.field x t)*radius m x t) t :=
  X_deriv (B := m.B _) (C := m.C _) (solves_lip r.data.lip hl)

theorem log_cont (ha : 0 ≤ a) (hl : Live m.field x b) :
    ContinuousOn (heightAt m x) (Icc a b) :=
  fun _ ht => (r.log_deriv (ha.trans ht.1) (live_earlier hl (ha.trans ht.1) ht.2)
    ).continuousAt.continuousWithinAt

theorem interval (ha : 0 ≤ a) (hab : a ≤ b) (hl : Live m.field x b)
    (hθ : r.l.θ b ≤ r.l.θ a + 2*π) : Interval r.l.θ a b :=
  ⟨hab,r.l.continuous ha hl,(r.l.strict r.data r.positive r.inside ha hl).monotoneOn,
    by linarith⟩

def pulse (t : ℝ) := (z.device r.pos r.small.le).velocity (r.l.θ t)

theorem phase_deriv (ht : 0 ≤ t) (hl : Live m.field x t) :
    HasDerivAt r.phase (2*m.C (run m.field x t) - r.pulse t*(2*m.B (run m.field x t))) t :=
  ((r.l.phase t ht hl).sub (((z.device r.pos r.small.le).primitive_deriv _).comp t
    (r.l.clock t ht hl))).add_const 2

theorem corrected (ha : 0 ≤ a) (hab : a ≤ b) (hl : Live m.field x b)
    (hθ : r.l.θ b ≤ r.l.θ a + 2*π) (hr : 0 ≤ ρ)
    (he : ∀ t ∈ Icc a b,
      |2*m.C (run m.field x t)/(2*m.B (run m.field x t)) -
        r.pulse t - r.wave.phase.value (r.l.θ t) (r.phase t)| ≤ ρ) :
    Phase r.l.θ r.phase a b ρ r.wave.phase := by
  have hv (t) (ht : t ∈ Icc a b) := live_earlier hl (ha.trans ht.1) ht.2
  refine ⟨r.interval ha hab hl hθ,hr,fun t ht =>
    (r.phase_deriv (ha.trans ht.1) (hv t ht)).continuousAt.continuousWithinAt,
    fun t h => ?_⟩
  have ht := Ioo_subset_Icc_self h
  have hn := ha.trans ht.1
  have hp := r.speed hn (hv t ht)
  refine ⟨_,_,r.l.clock t hn (hv t ht),r.phase_deriv hn (hv t ht),hp.le,?_⟩
  have hh := mul_le_mul_of_nonneg_right (he t ht) hp.le
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,sub_mul,sub_mul,div_mul_cancel₀ _ hp.ne'] at hh
  exact hh

end Track
end Stability.Isolation.Physical
