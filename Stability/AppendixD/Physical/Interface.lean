import Stability.AppendixD.Geometry.Model
import Stability.AppendixD.Geometry.Polar
import Plane.OscMaximal

/-! Physical rates and doubled angles on the forward part of the
maximal live interval. The clock runs only in the open parameter range. -/
noncomputable section
namespace Stability.Isolation.Physical
open Plane LocalFlow Stability.Isolation.Geometry Real Set Filter Topology

structure Data (m : Model) : Prop where
  lip : LocallyLipschitz m.field
  regular : m.Regular
  contB : ContinuousOn m.B {x | x ≠ 0}
  contC : ContinuousOn m.C {x | x ≠ 0}
  posB : ∀ x, 0 < s m.c x → s m.c x < m.c → 0 < m.B x

structure Angles (m : Model) (x : State) where
  θ : ℝ → ℝ
  p : ℝ → ℝ
  clock : ∀ t, 0 ≤ t → Live m.field x t →
    HasDerivAt θ (2*m.B (run m.field x t)) t
  phase : ∀ t, 0 ≤ t → Live m.field x t →
    HasDerivAt p (2*m.C (run m.field x t)) t
  point_eq : ∀ t, 0 ≤ t → Live m.field x t →
    point (√(Z (run m.field x t))) (√(W (run m.field x t))) (θ t/2) (p t/2) =
      run m.field x t

variable {m : Model} {x : State} {u t : ℝ}

theorem live_earlier (hl : Live m.field x t) (hu : 0 ≤ u) (hut : u ≤ t) :
    Live m.field x u := by
  obtain ⟨γ,hγ⟩ := hl
  exact ⟨γ,hγ.restrict (mem_uIcc.mpr (.inl ⟨hu,hut⟩))⟩

namespace Data

variable (d : Data m)
include d

theorem initial (x : State) : Live m.field x 0 :=
  (evolution_lip d.lip m.field_zero).initial x

theorem start (x : State) : run m.field x 0 = x :=
  (evolution_lip d.lip m.field_zero).start x

theorem parameter (ht : 0 ≤ t) (hl : Live m.field x t) :
    s m.c (run m.field x t) = s m.c x := by
  obtain ⟨γ,hγ⟩ := hl
  rw [hγ.value d.lip]
  exact Model.parameter d.lip hγ ht

theorem off_axes (hi : s m.c x < m.c) (ht : 0 ≤ t) (hl : Live m.field x t) :
    0 < Z (run m.field x t) ∧ 0 < W (run m.field x t) := by
  have h := (d.parameter ht hl).trans_lt hi
  exact ⟨(Z_nonneg _).lt_of_ne fun h' => h.ne (s_axis _ (.inl h'.symm)),
    (W_nonneg _).lt_of_ne fun h' => h.ne (s_axis _ (.inr h'.symm))⟩

theorem ne_zero (hi : s m.c x < m.c) (ht : 0 ≤ t) (hl : Live m.field x t) :
    run m.field x t ≠ 0 := by
  have h := (d.off_axes hi ht hl).1
  intro he
  rw [he,Z_zero] at h
  exact h.false

theorem clock_pos (hp : 0 < s m.c x) (hi : s m.c x < m.c)
    (ht : 0 ≤ t) (hl : Live m.field x t) : 0 < 2*m.B (run m.field x t) := by
  apply mul_pos two_pos
  apply d.posB _ <;> rwa [d.parameter ht hl]

theorem run_cont (hl : Live m.field x t) :
    ContinuousOn (run m.field x) (Icc 0 t) :=
  fun _ hu => (solves_lip d.lip (live_earlier hl hu.1 hu.2)).continuousAt.continuousWithinAt

theorem domain (x : State) :
    IsOpen {t | Live m.field x t ∧ run m.field x t ≠ 0} := by
  have ho : IsOpen {t | Live m.field x t} :=
    (evolution_lip d.lip m.field_zero).domain.preimage
      (show Continuous fun u : ℝ => (x,u) by fun_prop)
  apply isOpen_iff_mem_nhds.mpr
  rintro t ⟨hl,hn⟩
  exact inter_mem (ho.mem_nhds hl) ((solves_lip d.lip hl).continuousAt.preimage_mem_nhds
    (isOpen_ne.mem_nhds hn))

end Data
end Stability.Isolation.Physical
