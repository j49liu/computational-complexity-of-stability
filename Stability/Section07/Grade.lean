import Stability.Section07.Patch

/-! Track the coefficient at a specified degree in the squared
radius, even if it vanishes after evaluation at some chart points. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric


abbrev TestValue := ℝ → U → ℝ → ℝ
abbrev TopValue := ℝ → U → ℝ

def Grade (n : ℕ) (f : TestValue) (t : TopValue) : Prop :=
  ∃ p : _root_.Polynomial Polynomial, p.natDegree ≤ n ∧
    (∀ a, 0 < a → ∀ u s, 0 < s → p.eval₂ (readAt a u) s = f a u s) ∧
      ∀ a, 0 < a → ∀ u, readAt a u (p.coeff n) = t a u

namespace Grade
open _root_.Polynomial
variable {n m : ℕ} {f g : TestValue} {t r : TopValue}

theorem congr (h : Grade n f t)
    (hf : ∀ a, 0 < a → ∀ u s, 0 < s → f a u s = g a u s)
    (ht : ∀ a, 0 < a → ∀ u, t a u = r a u) : Grade n g r := by
  obtain ⟨p,hp,hv,hd⟩ := h
  exact ⟨p,hp,fun a ha u s hs => (hv a ha u s hs).trans (hf a ha u s hs),
    fun a ha u => (hd a ha u).trans (ht a ha u)⟩

theorem scalar (p : Lift.Polynomial) :
    Grade 0 (fun a u _ => readAt a u p) (fun a u => readAt a u p) :=
  ⟨C p,by simp,by simp,by simp⟩

theorem variable_s : Grade 1 (fun _ _ s => s) (fun _ _ => 1) :=
  ⟨X,by simp,by simp,by simp⟩

theorem add (h : Grade n f t) (k : Grade n g r) :
    Grade n (fun a u s => f a u s + g a u s) (fun a u => t a u + r a u) := by
  obtain ⟨p,hp,hv,hd⟩ := h
  obtain ⟨q,hq,hw,he⟩ := k
  refine ⟨p+q,natDegree_add_le_of_degree_le hp hq,fun a ha u s hs => ?_,fun a ha u => ?_⟩
  · rw [eval₂_add,hv a ha _ _ hs,hw a ha _ _ hs]
  rw [coeff_add,map_add,hd a ha,he a ha]

theorem mul (h : Grade n f t) (k : Grade m g r) :
    Grade (n+m) (fun a u s => f a u s * g a u s) (fun a u => t a u * r a u) := by
  obtain ⟨p,hp,hv,hd⟩ := h
  obtain ⟨q,hq,hw,he⟩ := k
  refine ⟨p*q,natDegree_mul_le.trans (Nat.add_le_add hp hq),
    fun a ha u s hs => ?_,fun a ha u => ?_⟩
  · rw [eval₂_mul,hv a ha _ _ hs,hw a ha _ _ hs]
  rw [coeff_mul_add_eq_of_natDegree_le hp hq,map_mul,hd a ha,he a ha]

theorem raise (h : Grade n f t) (hm : n < m) : Grade m f (fun _ _ => 0) := by
  obtain ⟨p,hp,hv,_⟩ := h
  exact ⟨p,hp.trans hm.le,hv,fun _ _ _ => by rw [coeff_eq_zero_of_natDegree_lt
    (hp.trans_lt hm),map_zero]⟩

theorem substitute (h : Grade n f t) :
    Grade 0 (fun a u _ => f a u a) (fun a u => f a u a) := by
  obtain ⟨p,_,hv,_⟩ := h
  apply (scalar (p.eval (MvPolynomial.X none))).congr
  all_goals
    intros a ha u
    have he : readAt a u (p.eval (MvPolynomial.X none)) = f a u a := by
      rw [← hv a ha u a ha,← eval₂_at_apply]
      simp [readAt]
    exact by simp [he]

end Grade
end Stability.Radial.Lift
