import Stability.AppendixD.Physical.Lift

/-! A compact annulus at a fixed interior parameter has positive
minimum clock speed. Clearing the parameter equation yields a closed
set without dividing by the squared radius. -/
noncomputable section
namespace Stability.Isolation.Physical
open Plane LocalFlow Stability.Isolation.Geometry Real Set

def ringSet (m : Model) (u μ R : ℝ) : Set State :=
  {z | X z ∈ Icc μ R ∧ m.c*(Z z-W z)^2 = u*(X z)^2}

variable {m : Model} {x : State} {u μ R : ℝ}

theorem compact_ringSet (m : Model) (u μ R : ℝ) : IsCompact (ringSet m u μ R) := by
  have hc : IsClosed (ringSet m u μ R) :=
    (isClosed_Icc.preimage continuous_X).inter (isClosed_eq
      (continuous_const.mul ((continuous_Z.sub continuous_W).pow 2))
      (continuous_const.mul (continuous_X.pow 2)))
  refine (isCompact_closedBall (0 : State) (√R)).of_isClosed_subset hc ?_
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_sqrt_of_sq_le ((norm_sq z).trans hz.1.2)

theorem in_ring (hμ : 0 < μ) (h : X x ∈ Icc μ R) :
    x ∈ ringSet m u μ R ↔ s m.c x = u := by
  have hp := hμ.trans_le h.1
  have hx : x ≠ 0 := by rintro rfl; simp at hp
  rw [s_ratio _ hx,div_pow,← mul_div_assoc,div_eq_iff (pow_ne_zero _ hp.ne')]
  exact ⟨fun hz => hz.2,fun he => ⟨h,he⟩⟩

theorem Data.minimum_speed (d : Data m) (hu : 0 < u) (hi : u < m.c)
    (hμ : 0 < μ) (R : ℝ) :
    ∃ k > (0:ℝ), ∀ z : State, s m.c z = u → X z ∈ Icc μ R → k ≤ 2*m.B z := by
  have hc : ContinuousOn (fun z => 2*m.B z) (ringSet m u μ R) := by
    apply continuousOn_const.mul (d.contB.mono _)
    intro z hz
    have hp := hμ.trans_le hz.1.1
    show z ≠ 0
    rintro rfl
    simp at hp
  rcases (ringSet m u μ R).eq_empty_or_nonempty with h|h
  · refine ⟨1,one_pos,fun z he hx => ?_⟩
    have hz := (in_ring hμ hx).mpr he
    rw [h] at hz
    exact (notMem_empty _ hz).elim
  obtain ⟨z,hz,hl⟩ := (compact_ringSet m u μ R).exists_isMinOn h hc
  have hs := (in_ring hμ hz.1).mp hz
  exact ⟨_,mul_pos two_pos (d.posB z (hu.trans_eq hs.symm) (hs.trans_lt hi)),
    fun _ he hx => hl ((in_ring hμ hx).mpr he)⟩

end Stability.Isolation.Physical
