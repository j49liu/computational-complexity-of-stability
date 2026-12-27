import Stability.Section07.Probe
import Stability.Section07.Geometry

/-! It suffices to orient the original field on the disk. The
polynomial marker construction supplies the global angular gain
and the zero-gain property at every stationary point. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric

open Set Filter Topology
namespace Probe
open Transport
open Sensor
variable (L : Probe) {a : ℝ}

theorem fixed (a : ℝ) (u : U) (hz : field L.G a u = 0) : readAt a u L.g = 0 := by
  by_cases hq : L.Q a u = 0
  · exact L.zero a u hq
  have he := L.chain_rule a u
  rw [hz,map_zero] at he
  have hh := (mul_eq_zero.mp he.symm).resolve_right hq
  simpa [H] using congrArg Complex.im hh

def inspect (D Y : Polynomial) (S Ψ : Test) (r : ℚ) : Inspection :=
  ⟨D,Y,L.G,L.g,S,Ψ,r⟩

variable {D Y : Polynomial} {S Ψ : Test} {r : ℚ}

structure Disk (D Y : Polynomial) (Ψ : Test) (a : ℝ) : Prop where
  meets : ∃ u, Ray (L.Q a u)
  transverse : ∀ u, Ray (L.Q a u) → 0 < readAt a u (diff L.F L.Y)
  outside : ∀ u, Ray (L.Q a u) → ∀ s, 0 < s → 1 ≤ test D Y Ψ a u s

def marker (d : L.Disk D Y Ψ a) : (L.inspect D Y S Ψ r).Marker a where
  Q := L.Q a
  H := L.H a
  smooth := smooth _ _ _
  regular := (smooth _ _ _).continuous
  chain := L.chain_rule a
  value := im _ _ a
  zero := L.zero a
  up u h := L.up a u h (d.transverse u h)
  outside := d.outside

theorem valid (hs : Signs D Y S Ψ) (hd : ∀ a, 0 < a → L.Disk D Y Ψ a) :
    (L.inspect D Y S Ψ r).Valid := by
  refine ⟨hs,fun a ha => ?_,fun a _ => L.fixed a⟩
  obtain ⟨u,hu⟩ := (hd a ha).meets
  have hp := L.up a u hu ((hd a ha).transverse _ hu)
  by_contra! h
  exact hp.ne' (L.fixed a u (funext (h u)))

end Probe
end Stability.Radial.Lift
