import Stability.AppendixD.Track
import Stability.AppendixD.GeneralScaleTurn
import Stability.AppendixD.GeneralScaleCompact
import Stability.AppendixD.GeneralTest

/-! # The general construction on a live physical trajectory

The estimates compare the physical rates after division by the
strictly positive clock speed. We convert back to physical time
before integrating on any portion of the trajectory. -/

noncomputable section
namespace Stability.Isolation.Physical
open Plane LocalFlow Real Set Filter Topology Passage ClockTime ClockTime.GeneralScale
open Stability.Isolation.Geometry
open Offsets (Plan Test M)

variable {G : Test} {p : Plan (fun _ _ => 1) (fun e σ => G e σ⁻¹)}
  {z : p.Choice} {m : Model} {x : State} {e : ℕ} {w A a b : ℝ}

structure GeneralInput (z : p.Choice) (e : ℕ) (m : Model) : Prop where
  data : Data m
  c : m.c = z.limit e
  dominated : Dominated m (M p.L+8) (M p.L) (p.L+2) z.A
  ratios : ∀ A : ℝ, 1 ≤ A → ∀ᶠ w : ℝ in atTop, ∀ x : State, ∀ r : Track z e w⁻¹ m x,
    ∀ t, 0 ≤ t → Live m.field x t → radius m x t ≤ A →
      |2*m.C (run m.field x t)/(2*m.B (run m.field x t)) -
        r.pulse t - r.wave.phase.value (r.l.θ t) (r.phase t)| ≤ noise (M p.L) w⁻¹ ∧
      ∃ d : ℝ, |d| ≤ noise (M p.L) w⁻¹ ∧
        2*m.A (run m.field x t)/(2*m.B (run m.field x t)) =
          (w⁻¹)^(p.L+2)*(radius m x t*r.wave.radial.value (r.l.θ t) (r.phase t) -
            damping (M p.L) w⁻¹*((radius m x t)^2+w⁻¹)+d)

structure Window (r : Track z e w⁻¹ m x) (A : ℝ) : Prop where
  one : 1 ≤ A
  scale : Ready (M p.L) (p.L+2) A z.A (p.momentBound z.A e) w⁻¹
  rates : ∀ t, 0 ≤ t → Live m.field x t → radius m x t ≤ A →
      |2*m.C (run m.field x t)/(2*m.B (run m.field x t)) -
        r.pulse t - r.wave.phase.value (r.l.θ t) (r.phase t)| ≤ noise (M p.L) w⁻¹ ∧
      ∃ d : ℝ, |d| ≤ noise (M p.L) w⁻¹ ∧
        2*m.A (run m.field x t)/(2*m.B (run m.field x t)) =
          (w⁻¹)^(p.L+2)*(radius m x t*r.wave.radial.value (r.l.θ t) (r.phase t) -
            damping (M p.L) w⁻¹*((radius m x t)^2+w⁻¹)+d)

theorem GeneralInput.windows (h : GeneralInput z e m) (hA : 1 ≤ A) :
    ∀ᶠ w : ℝ in atTop, ∀ x : State, ∀ r : Track z e w⁻¹ m x, Window r A := by
  filter_upwards [h.ratios A hA,ready_atTop (M p.L) (p.L+2) A (p.momentBound z.A e) z.pos]
    with w hw hs
  exact fun x r => ⟨hA,hs,hw x r⟩

namespace Window
variable {r : Track z e w⁻¹ m x} (h : Window r A)
include h

theorem motion (ha : 0 ≤ a) (hl : Live m.field x b)
    (hx : ∀ t ∈ Icc a b, radius m x t ≤ A) :
    Motion r.l.θ r.phase (radius m x) a b w⁻¹ A z.A (M p.L) (p.L+2) r.wave.radial := by
  have hv (t) (ht : t ∈ Icc a b) := live_earlier hl (ha.trans ht.1) ht.2
  refine ⟨r.pos,r.log_cont ha hl,fun t ht => ⟨r.active (ha.trans ht.1) (hv t ht),hx t ht⟩,
    fun t ht => ?_⟩
  have hi := Ioo_subset_Icc_self ht
  have hn := ha.trans hi.1
  have hl' := hv t hi
  obtain ⟨d,hd,he⟩ := (h.rates t hn hl' (hx t hi)).2
  exact ⟨_,d,r.l.clock t hn hl',(r.speed hn hl').le,hd,
    (r.log_deriv hn hl').congr_deriv ((div_eq_iff (r.speed hn hl').ne').mp he)⟩

theorem estimate (ha : 0 ≤ a) (hab : a ≤ b) (hl : Live m.field x b)
    (hθ : r.l.θ b ≤ r.l.θ a + 2*π) (hx : ∀ t ∈ Icc a b, radius m x t ≤ A) :
    |log (radius m x b)-log (radius m x a)| ≤ drift (M p.L) (p.L+2) A z.A w⁻¹ :=
  (h.motion ha hl hx).bound (r.interval ha hab hl hθ)

theorem turn (ha : 0 ≤ a) (hab : a ≤ b) (hl : Live m.field x b)
    (hθ : r.l.θ b = r.l.θ a + 2*π) (hx : ∀ t ∈ Icc a b, radius m x t ≤ A) :
    Turn (height (M p.L) w⁻¹) ((w⁻¹)^(p.L+2)) ratio w⁻¹ (G e w)
      (r.phase a) (r.phase b) (radius m x a) (radius m x b) := by
  have hn := r.pos
  have hρ : 0 ≤ noise (M p.L) w⁻¹ := by unfold noise damping; positivity
  have hp := r.corrected ha hab hl hθ.le hρ
    (fun t ht => (h.rates t (ha.trans ht.1) (live_earlier hl (ha.trans ht.1) ht.2) (hx t ht)).1)
  refine h.scale.turn (zero_le_one.trans h.one) (z.small e _ hn r.small.le)
    ?_ ?_ hp hθ ((h.motion ha hl hx).radial hp.arc)
  · simpa only [Track.wave,mul_one] using z.first r.pos r.small.le
  simpa only [Track.wave,inv_inv] using z.second r.pos r.small.le

theorem advance (ha : 0 ≤ a) (hl : Live m.field x a)
    (hx : ∀ t, 0 ≤ t → Live m.field x t → radius m x t ≤ A) :
    ∃ b, a < b ∧ Live m.field x b ∧ r.l.θ b = r.l.θ a + 2*π := by
  have hμ := exp_pos (log (radius m x a)-1)
  apply r.l.advance r.data r.positive r.inside ha hl (R := A) hμ
  intro t ht hv hθ
  have hb := h.estimate ha ht hv hθ fun u hu =>
    hx u (ha.trans hu.1) (live_earlier hv (ha.trans hu.1) hu.2)
  refine ⟨?_,hx _ (ha.trans ht) hv⟩
  apply (Real.le_log_iff_exp_le (r.active (ha.trans ht) hv)).mp
  linarith [(abs_le.mp hb).1,h.scale.move]

end Window
end Stability.Isolation.Physical
