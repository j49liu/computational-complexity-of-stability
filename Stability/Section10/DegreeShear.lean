import Plane.PadFlow

/-! # Exact degree padding by two contracting coordinates

The first scalar coordinate decays independently. Subtracting a
constant multiple of its d-th power from the second coordinate removes
the degree-d forcing term and preserves time along every trajectory. -/
noncomputable section
namespace Stability.DegreePad
open Plane Set

abbrev Pair (E : Type) := (E × Pad.Extra 1) × Pad.Extra 1

def pair {E : Type} (d : ℕ) (F : E → E) (p : Pair E) : Pair E :=
  (Pad.field 1 F p.1,fun _ : Fin 1 => -10 * p.2 0 - (p.1.2 0)^d)

def correction (d : ℕ) (u : ℝ) := u^d / (10 * ((d : ℝ) - 1))

def shear (E : Type) [NormedAddCommGroup E] (d : ℕ) : Pair E ≃ₜ Pair E where
  toFun p := (p.1,fun i => p.2 i - correction d (p.1.2 0))
  invFun p := (p.1,fun i => p.2 i + correction d (p.1.2 0))
  left_inv p := Prod.ext rfl (funext fun _ => sub_add_cancel _ _)
  right_inv p := Prod.ext rfl (funext fun _ => add_sub_cancel_right _ _)
  continuous_toFun := by unfold correction; fun_prop
  continuous_invFun := by unfold correction; fun_prop

variable {E : Type} [NormedAddCommGroup E] {d : ℕ}

theorem shear_zero (hd : 2 ≤ d) : shear E d 0 = 0 := by
  refine Prod.ext rfl ?_
  funext i
  change (0 : ℝ) - correction d 0 = 0
  simp [correction,zero_pow (show d ≠ 0 by omega)]

theorem unshear_zero (hd : 2 ≤ d) : (shear E d).symm 0 = 0 := by
  exact (shear E d).symm_apply_eq.mpr (shear_zero hd).symm

private theorem correction_deriv (hd : 2 ≤ d) {u : ℝ → ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u (-10 * u t) (Ici 0) t) :
    HasDerivWithinAt (fun s => correction d (u s))
      (-10 * correction d (u t) - (u t)^d) (Ici 0) t := by
  have hp : HasDerivWithinAt (fun s => (u s)^d) (-10 * (d : ℝ) * (u t)^d) (Ici 0) t := by
    convert! hu.pow d using 1
    rw [show (u t)^d = (u t)^(d-1) * u t by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    ring
  have hne : (d : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show d ≠ 1 by omega))
  unfold correction
  convert! hp.div_const (10 * ((d : ℝ) - 1)) using 1
  field_simp
  ring


variable [NormedSpace ℝ E] {F : E → E} {p : Pair E} {γ : ℝ → Pair E}

theorem shear_solves (hd : 2 ≤ d) (h : ODE.Solves (pair d F) p γ) :
    ODE.Solves (Pad.field 1 (Pad.field 1 F)) (shear E d p) (shear E d ∘ γ) := by
  refine ⟨congrArg (shear E d) h.1,fun t ht => ?_⟩
  have hu : HasDerivWithinAt (fun s => (γ s).1.2 0) (-10 * (γ t).1.2 0) (Ici 0) t :=
    hasDerivWithinAt_pi.mp (h.2 t ht).fst.snd 0
  have hv : HasDerivWithinAt (fun s => (γ s).2 0)
      (-10 * (γ t).2 0 - ((γ t).1.2 0)^d) (Ici 0) t :=
    hasDerivWithinAt_pi.mp (h.2 t ht).snd 0
  change HasDerivWithinAt (fun s => ((γ s).1,fun i : Fin 1 =>
    (γ s).2 i - correction d ((γ s).1.2 0))) (_,_) (Ici 0) t
  have hp : HasDerivWithinAt (fun s => (γ s).1) (Pad.field 1 F (γ t).1) (Ici 0) t :=
    (ContinuousLinearMap.fst ℝ (E × Pad.Extra 1) (Pad.Extra 1)).hasFDerivAt.comp_hasDerivWithinAt t (h.2 t ht)
  refine hp.prodMk ?_
  apply hasDerivWithinAt_pi.mpr
  intro i
  fin_cases i
  change HasDerivWithinAt _ (-10 * ((γ t).2 0 - correction d ((γ t).1.2 0))) _ _
  convert! hv.sub (correction_deriv hd hu) using 1
  ring

theorem unshear_solves (hd : 2 ≤ d) (h : ODE.Solves (Pad.field 1 (Pad.field 1 F)) p γ) :
    ODE.Solves (pair d F) ((shear E d).symm p) ((shear E d).symm ∘ γ) := by
  refine ⟨congrArg ((shear E d).symm) h.1,fun t ht => ?_⟩
  have hu : HasDerivWithinAt (fun s => (γ s).1.2 0) (-10 * (γ t).1.2 0) (Ici 0) t :=
    hasDerivWithinAt_pi.mp (h.2 t ht).fst.snd 0
  have hv : HasDerivWithinAt (fun s => (γ s).2 0)
      (-10 * (γ t).2 0) (Ici 0) t :=
    hasDerivWithinAt_pi.mp (h.2 t ht).snd 0
  change HasDerivWithinAt (fun s => ((γ s).1,fun i : Fin 1 =>
    (γ s).2 i + correction d ((γ s).1.2 0))) (_,_) (Ici 0) t
  have hp : HasDerivWithinAt (fun s => (γ s).1) (Pad.field 1 F (γ t).1) (Ici 0) t :=
    (ContinuousLinearMap.fst ℝ (E × Pad.Extra 1) (Pad.Extra 1)).hasFDerivAt.comp_hasDerivWithinAt t (h.2 t ht)
  refine hp.prodMk ?_
  apply hasDerivWithinAt_pi.mpr
  intro i
  fin_cases i
  change HasDerivWithinAt _ (-10 * ((γ t).2 0 + correction d ((γ t).1.2 0)) - ((γ t).1.2 0)^d) _ _
  convert! hv.add (correction_deriv hd hu) using 1
  ring

end Stability.DegreePad

