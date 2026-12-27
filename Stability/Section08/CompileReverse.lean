import Stability.Section08.Extend
import Stability.Section08.Print
import Stability.Section08.HomogeneousDegree
import Stability.Section10.MomentCoordinates

/-! # Compiling an odd field prescribed on the unit sphere

One degree bound covers all coordinates and all parameter values.
A nonzero value on the sphere certifies the exact degree of the
printed homogeneous field after collecting like terms. The same
linear change of coordinates also conjugates the reversed fields. -/
noncomputable section
namespace Stability.Uniform
open Plane Pad Power

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem compile_reverse (u : E ≃L[ℝ] (Fin (n+2) → ℝ)) (f : ℕ → E → E)
    (hp : ∀ i, ∃ p : MvPolynomial (Option (Fin (n+2))) ℚ,
      ∀ (e : ℕ) x, eval e (u x) p = u (f e x) i)
    (ho : ∀ e x, f e (-x) = -f e x)
    (hne : ∀ e, ∃ x, (∑ i, u x i ^ 2) = 1 ∧ f e x ≠ 0) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, Odd d → ∃ g : ℕ → ℕ, Primrec g ∧ ∀ e,
      Poly.Domain n d (g e) ∧ Homogeneous d (Poly.field n (g e)) ∧
      ∃ F : E → E, LocallyLipschitz F ∧ Homogeneous d F ∧
        (∀ x, (∑ i, u x i ^ 2) = 1 → F x = f e x) ∧
        (ODE.LS (Poly.field n (g e)) ↔ ODE.LS F) ∧
        (ODE.LS (-(Poly.field n (g e))) ↔ ODE.LS (-F)) := by
  choose p hp' using hp
  let D := Finset.univ.sup (fun i => (p i).totalDegree)
  refine ⟨D + 1, fun d hd hodd => ?_⟩
  have hbound (i : Fin (n+2)) : (p i).totalDegree ≤ d :=
    (Finset.le_sup (f := fun j => (p j).totalDegree) (Finset.mem_univ i)).trans
      ((Nat.le_succ D).trans hd)
  choose q hq he using fun i => extend_odd (p i) d (hbound i) hodd
  obtain ⟨g, hg, hprint⟩ := print_family q
  refine ⟨g, hg, fun e => ?_⟩
  let G := Poly.field n (g e)
  have hrow (x : Fin (n+2) → ℝ) (i : Fin (n+2)) :
      (sep n).symm (G (sep n x)) i = eval e x (q i) :=
    hprint e x i
  have hG : Homogeneous d G := by
    intro c x
    obtain ⟨y, rfl⟩ := (sep n).surjective x
    apply (sep n).symm.injective
    rw [← map_smul, map_smul (sep n).symm]
    funext i
    rw [Pi.smul_apply, smul_eq_mul, hrow, hrow, hq]
  let v := u.trans (sep n).toContinuousLinearEquiv
  have hs (x : E) (hx : (∑ i, u x i ^ 2) = 1) : G (v x) = v (f e x) := by
    apply (sep n).symm.injective
    change (sep n).symm (G (sep n (u x))) = (sep n).symm (sep n (u (f e x)))
    rw [LinearIsometryEquiv.symm_apply_apply]
    funext i
    rw [hrow, he i e (u x) hx, hp', ← map_neg u, hp', ho, map_neg, Pi.neg_apply]
    ring
  have hn : ∃ y, G y ≠ 0 := by
    obtain ⟨x, hx, hn⟩ := hne e
    refine ⟨v x, ?_⟩
    rw [hs x hx]
    exact fun h => hn (v.injective (h.trans (map_zero v).symm))
  let F : E → E := fun x => v.symm (G (v x))
  have hf (x : E) : v (F x) = G (v x) := v.apply_symm_apply _
  have hr (x : E) : v ((-F) x) = (-G) (v x) := by
    rw [Pi.neg_apply, map_neg, hf, Pi.neg_apply]
  have hl : LocallyLipschitz F :=
    v.symm.toContinuousLinearMap.lipschitzWith.locallyLipschitz.comp
      ((Poly.name n (g e)).locallyLipschitz.comp
        v.toContinuousLinearMap.lipschitzWith.locallyLipschitz)
  refine ⟨Poly.homogeneous_domain (by omega : 0 < d) hG hn, hG, F, hl, ?_, ?_,
    (Moments.coordinates v hf).1.symm, (Moments.coordinates v hr).1.symm⟩
  · intro c x
    apply v.injective
    rw [hf, map_smul, hG, map_smul, hf]
  · intro x hx
    exact v.injective ((hf x).trans (hs x hx))

end Stability.Uniform
