import Stability.Section03.LSInvariant

/-! # The maximal physical evolution and its section observable

The flow is only used where it exists. All statements on its open live
interval hold in both time directions. In particular a solution cannot
reach a stationary coordinate plane in finite time from outside it.
-/

noncomputable section
namespace Stability.Pulses.Word.Coded
open Plane Pad Power Filter Topology Real Set Stability.Pulses.Lie Coordinate Rows

variable {m : ℕ} {P : MvPolynomial (Vars m) ℤ} {a : Rows.Axis m → ℕ} {D J d : ℕ}
  (A : Coded P a D J d) {e : ℕ} {x : Space 2} {t : ℝ}

theorem lip (e : ℕ) : LocallyLipschitz (Poly.field 2 (A.code e)) :=
  (Poly.name 2 (A.code e)).locallyLipschitz

def flow (e : ℕ) : Evolution (Space 2) :=
  LocalFlow.evolution_lip (A.lip e) (A.degree e).1

theorem realizes (e : ℕ) : ODE.Realizes (A.flow e) (Poly.field 2 (A.code e)) :=
  LocalFlow.realizes_lip (A.lip e) (A.degree e).1

theorem deriv (hl : (A.flow e).live x t) :
    HasDerivAt ((A.flow e).run x) (Poly.field 2 (A.code e) ((A.flow e).run x t)) t :=
  LocalFlow.solves_lip (A.lip e) hl

theorem raw_flow (hl : (A.flow e).live x t) :
    HasDerivAt (fun u => raw (Coding.atPoint e ((A.flow e).run x u)))
      ((A.F (A.exponent e)).read (Coding.atPoint e ((A.flow e).run x t))) t :=
  A.raw_deriv (A.deriv hl)

theorem live_open (e : ℕ) (x : Space 2) : IsOpen {u : ℝ | (A.flow e).live x u} :=
  (A.flow e).domain.preimage (show Continuous fun u : ℝ => (x,u) by fun_prop)

theorem conserve (hl : (A.flow e).live x t) : Z ((A.flow e).run x t) = Z x := by
  change LocalFlow.Live (Poly.field 2 (A.code e)) x t at hl
  obtain ⟨γ,hγ⟩ := hl
  have hd (u : ℝ) (hu : u ∈ uIcc 0 t) : HasDerivAt (fun s => Z (γ s)) 0 u :=
    A.Z_deriv (hγ.solve u hu)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => (0:ℝ)) hd
    intervalIntegrable_const
  change Z (LocalFlow.run (Poly.field 2 (A.code e)) x t) = Z x
  rw [hγ.value (A.lip e)]
  simpa [hγ.start,sub_eq_zero] using he.symm

theorem bound (e : ℕ) (u : Space 2) (s : ℝ) (_hs : 0 ≤ s) (hl : (A.flow e).live u s) :
    ‖(A.flow e).run u s‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + X ((A.flow e).run u s) := by
  apply (norm_sq _).trans
  rw [A.conserve hl]
  exact add_le_add_left (Z_le _) _

private theorem plane_arc (hx : Z x = 0 ∨ X x = 0) (t : ℝ) :
    LocalFlow.Arc (Poly.field 2 (A.code e)) x t (fun _ => x) :=
  ⟨rfl,fun u _ => by simpa [A.field_zero hx] using hasDerivAt_const u x⟩

theorem plane_live (hx : Z x = 0 ∨ X x = 0) (t : ℝ) : (A.flow e).live x t :=
  ⟨_,A.plane_arc hx t⟩

theorem fixed (hx : Z x = 0 ∨ X x = 0) (t : ℝ) : (A.flow e).run x t = x :=
  (A.plane_arc hx t).value (A.lip e)

private theorem reverse_arc {γ : ℝ → Space 2}
    (h : LocalFlow.Arc (Poly.field 2 (A.code e)) x t γ) :
    LocalFlow.Arc (-(Poly.field 2 (A.code e))) (γ t) t (fun u => γ (t-u)) := by
  refine ⟨by simp,fun u hu => ?_⟩
  have hm : t-u ∈ uIcc 0 t := by
    rcases mem_uIcc.mp hu with h|h
    · exact mem_uIcc.mpr (.inl ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩)
    · exact mem_uIcc.mpr (.inr ⟨by linarith [h.2],sub_nonpos.mpr h.1⟩)
  have hd := (h.solve (t-u) hm).scomp u ((hasDerivAt_id' u).const_sub t)
  simpa [Function.comp_def] using hd

theorem fixed_of_hits (hl : (A.flow e).live x t)
    (hh : Z ((A.flow e).run x t) = 0 ∨ X ((A.flow e).run x t) = 0) :
    (A.flow e).run x t = x := by
  change LocalFlow.Live (Poly.field 2 (A.code e)) x t at hl
  obtain ⟨γ,hγ⟩ := hl
  have he : (A.flow e).run x t = γ t := hγ.value (A.lip e)
  rw [he] at hh ⊢
  have hz := A.field_zero (e := e) hh
  have hc : LocalFlow.Arc (-(Poly.field 2 (A.code e))) (γ t) t (fun _ => γ t) :=
    ⟨rfl,fun u _ => by simpa [hz] using hasDerivAt_const u (γ t)⟩
  have hu := (A.reverse_arc hγ).unique hc (A.lip e).neg right_mem_uIcc
  simpa [hγ.start] using hu.symm

theorem X_pos (hx : 0 < X x) (hl : (A.flow e).live x t) : 0 < X ((A.flow e).run x t) := by
  apply (X_nonneg _).lt_of_ne
  intro he
  rw [A.fixed_of_hits hl (Or.inr he.symm)] at he
  exact hx.ne he

theorem off_planes (hz : 0 < Z x) (hx : 0 < X x) (hl : (A.flow e).live x t) :
    0 < zSq (Coding.atPoint e ((A.flow e).run x t)) ∧
    0 < wSq (Coding.atPoint e ((A.flow e).run x t)) :=
  ⟨by rw [zSq_atPoint,A.conserve hl];exact hz,A.X_pos hx hl⟩

end Stability.Pulses.Word.Coded

