import Stability.Section03.LSPrimitives

/-! Translation of the Lie expression into words of elementary flows.
The same list works for every input, clock parameter and initial state. -/
noncomputable section
namespace Stability.Pulses.Word
open Stability.Pulses.Lie Real ContDiff

def pair (f g : Component) : Family := fun e t z => (f e t z.1 z.2,g e t z.1 z.2)

variable {f g : Component}

/-- Rotate by either sign of a fixed power of the clock. -/
theorem turn (h : Produces (pair f 0)) {b : Factor} (hb : Legal b) :
    Produces (pair (fun e t x φ => f e t x (φ + c*b e t)) 0) := by
  let A : Family := fun e t x => (x.1,x.2 + c*b e t)
  let B : Family := fun e t x => (x.1,x.2 - c*b e t)
  have hd (e t x) : ContDiffAt ℝ ∞ (B e t) x := by unfold B; fun_prop
  have hp := h.pull ⟨.rot,_,hb,0,by simp,by simp⟩ A B
    (by intros; simp [Letter.op,elementary,move,Kind.atTime,A])
    (by intros; simp [Letter.op,elementary,move,Kind.atTime,B,sub_eq_add_neg]) hd
  refine hp.congr ?_
  intro e t x
  simp only [pull,pair,Pi.zero_apply]
  rw [dRad ((hd e t _).differentiableAt (by simp))]
  ext <;> simp [A,B]

theorem translate (h : Produces (pair f 0)) :
    Produces (pair (fun e t x φ => f e t (x + shift t φ) φ) 0) := by
  let A : Family := fun _ t x => (x.1 + shift t x.2,x.2)
  let B : Family := fun _ t x => (x.1 - shift t x.2,x.2)
  have hd (e t x) : ContDiffAt ℝ ∞ (B e t) x := by unfold B shift; fun_prop
  have hp := h.pull ⟨.sin,_,Legal.base (Laurent.inv 2),0,by simp,by intro _; exact Or.inr (Or.inr ⟨rfl,fun e t => abs_of_nonneg (by positivity)⟩)⟩ A B
    (by intros; simp [Letter.op,elementary,move,Kind.atTime,A,shift,div_eq_mul_inv])
    (by intros; simp [Letter.op,elementary,move,Kind.atTime,B,shift,div_eq_mul_inv,sub_eq_add_neg]) hd
  refine hp.congr ?_
  intro e t x
  simp only [pull,pair,Pi.zero_apply]
  rw [dRad ((hd e t _).differentiableAt (by simp))]
  ext <;> simp [A,B]

theorem slant (h : Produces (pair f g)) :
    Produces (pair (fun e t x φ => f e t x (phase t x φ))
      (fun e t x φ => g e t x (phase t x φ) - Lie.slope t * f e t x (phase t x φ))) := by
  let A : Family := fun _ t x => (x.1,phase t x.1 x.2)
  let B : Family := fun _ t x => (x.1,x.2 - Lie.slope t * x.1)
  have hd (e t x) : ContDiffAt ℝ ∞ (B e t) x := by unfold B; fun_prop
  have hp := h.pull ⟨.shear,_,Legal.base (Laurent.pow 3),0,by simp,by simp⟩ A B
    (by intros; simp [Letter.op,elementary,move,Kind.atTime,A,phase,Lie.slope])
    (by intros; simp [Letter.op,elementary,move,Kind.atTime,B,Lie.slope,sub_eq_add_neg]) hd
  refine hp.congr ?_
  intro e t x
  simp only [pull,pair]
  have hs := (hd e t (A e t x)).differentiableAt (by simp)
  rw [show ∀ u v : ℝ, ((u,v):State) = (u,0)+(0,v) from
      fun u v => by ext <;> simp,map_add,dRad hs,dAng hs]
  ext <;> simp [A,B]; ring

theorem radial_comm (h : Produces (pair f 0)) (k : Produces (pair g 0)) :
    Produces (pair (fun e t x φ => f e t x φ * deriv (fun z => g e t z φ) x -
      g e t x φ * deriv (fun z => f e t z φ) x) 0) := by
  refine (h.comm k).congr ?_
  intro e t x
  simp only [comm,bracket,pair,Pi.zero_apply]
  rw [dRad (k.diff e t x),dRad (h.diff e t x)]
  ext <;> simp [pair]

theorem ang_diff (h : Produces (pair f 0)) :
    Produces (pair (fun e t x φ => c * deriv (fun z => f e t x z) φ) 0) := by
  have hu : Produces (pair 0 (fun _ _ _ _ => c)) :=
    (rot.scale legal_one 1).congr (by intros; ext <;> simp [pair,scale,basicField,Kind.field])
  refine (hu.comm h).congr ?_
  intro e t x
  simp only [comm,bracket,pair,Pi.zero_apply]
  rw [dAng (h.diff e t x),dRad (hu.diff e t x)]
  ext <;> simp [pair]

theorem rad_diff (h : Produces (pair 0 g)) :
    Produces (pair 0 (fun e t x φ => c * deriv (fun z => g e t z φ) x)) := by
  have hu : Produces (pair (fun _ _ _ _ => c) 0) :=
    (radial.scale legal_one 1).congr (by intros; ext <;> simp [pair,scale,basicField,Kind.field])
  refine (hu.comm h).congr ?_
  intro e t x
  simp only [comm,bracket,pair,Pi.zero_apply]
  rw [dRad (h.diff e t x),dAng (hu.diff e t x)]
  ext <;> simp [pair]

theorem compile (h : Gen f g) : Produces (pair f g) := by
  induction h with
  | one => exact (radial.scale legal_one 1).congr (by intros; ext <;> simp [pair,scale,basicField,Kind.field])
  | linear => exact (linear.scale legal_one 1).congr (by intros; ext <;> simp [pair,scale,basicField,Kind.field])
  | quad => exact (quad.scale legal_one 1).congr (by intros; ext <;> simp [pair,scale,basicField,Kind.field])
  | angle => exact (rot.scale legal_one 1).congr (by intros; ext <;> simp [pair,scale,basicField,Kind.field])
  | radSin => exact (rsin.scale legal_one 1).congr (by intros; ext <;> simp [pair,scale,basicField,Kind.field])
  | radCos => exact (rcos.scale legal_one 1).congr (by intros; ext <;> simp [pair,scale,basicField,Kind.field])
  | angSin => exact (angularSin.scale legal_one 1).congr (by intros; ext <;> simp [pair,scale])
  | angCos => exact (angularCos.scale legal_one 1).congr (by intros; ext <;> simp [pair,scale])
  | add _ _ h k => exact (h.add k).congr (by intros; ext <;> simp [pair])
  | scale ha _ h => exact (h.scale (.base ha) 0).congr (by intros; ext <;> simp [pair,scale])
  | rotate n _ h => exact turn h (.base (Laurent.pow n))
  | backward n _ h =>
    exact (turn h (Legal.neg (.base (Laurent.pow n)))).congr
      (by intros; simp [pair,sub_eq_add_neg])
  | translate _ h => exact translate h
  | shear _ h => exact slant h
  | radBracket _ _ h k => exact radial_comm h k
  | angDiff _ h => exact ang_diff h
  | radDiff _ h => exact rad_diff h

end Stability.Pulses.Word
