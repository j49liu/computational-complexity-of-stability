import Stability.Section07.IsolatedEven.Degree
import Stability.Section07.HomEscapeODEHits
import Stability.Section07.HomPad
import Stability.Section02.Polynomial

/-!
# Instability at an isolated zero of an even homogeneous field

The parity argument supplies a ray on which the field points outwards.
On this ray the angular trajectory is constant and its logarithmic radius
increases at a constant positive rate. The physical clock from Section 7
then gives finite escape for every positive initial radius.
-/

namespace Stability
open Plane

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E} {d : ℕ}

/-- A continuous even field that does not vanish off the origin points
strictly outwards along some radius of a sphere. -/
theorem EvenLS.outward_of_finite [FiniteDimensional ℝ E] [Nontrivial E]
    (hc : Continuous F) (he : ∀ x, F (-x) = F x) (hz : ∀ x, F x = 0 → x = 0) :
    ∃ x : E, x ≠ 0 ∧ ∃ a : ℝ, 0 < a ∧ F x = a • x := by
  let e := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  have : Nonempty (Fin (Module.finrank ℝ E)) := Fin.pos_iff_nonempty.mp Module.finrank_pos
  obtain ⟨x,hx,a,ha,hax⟩ := outward (fun x => e (F (e.symm x))) (by fun_prop)
    (fun x => by rw [map_neg,he]) (fun x h => by
      have h' := hz (e.symm x) (e.injective (by rw [h,map_zero]))
      simpa using congrArg e h')
  exact ⟨e.symm x,by simpa using e.symm.injective.ne hx,a,ha,by
    simpa using congrArg e.symm hax⟩

namespace Homogeneous

/-- An off-origin zero would give a line of zeros by homogeneity. -/
theorem only_zero_of_isolated (h : Homogeneous d F) (hi : ¬ NonisolatedZero F) :
    ∀ x, F x = 0 → x = 0 := by
  intro x hx
  by_contra hn
  exact hi (NonisolatedZero.of_line hn fun t => by rw [h,hx,smul_zero])

private theorem linear_growth {a : ℝ} (ha : 0 < a) :
    HitGrowth (fun t => a*t) (fun i : ℕ => (i:ℝ)) a 1 := by
  refine ⟨by fun_prop,by simp,by simp,Nat.strictMono_cast,ha,?_,?_,?_⟩
  · intro n
    simp
  · intro n
    push_cast
    linarith
  · intro n t ht
    linarith [mul_le_mul_of_nonneg_left ht.1 ha.le]

variable [FiniteDimensional ℝ E] [Nontrivial E]

/-- An entire open ray consists of data with finite escape time. -/
theorem escapes_of_even (h : Homogeneous d F) (hd : Even d)
    (hf : LocallyLipschitz F) (hz : F 0 = 0) (hu : ∀ x, F x = 0 → x = 0) :
    ∃ y : E, ‖y‖ = 1 ∧ ∀ r : ℝ, 0 < r → Escapes F (r • y) := by
  have he (x : E) : F (-x) = F x := by
    simpa [hd.neg_one_pow] using h (-1) x
  obtain ⟨x,hx,a,ha,hax⟩ := EvenLS.outward_of_finite hf.continuous he hu
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hx (hu x (by simpa [hz] using (h 0 x).symm))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
  have hk : 0 < k := by have := Nat.even_iff.mp hd; omega
  let c := ‖x‖⁻¹
  have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hx)
  let y := c • x
  have hy : ‖y‖ = 1 := by
    rw [show y = c • x from rfl,norm_smul,Real.norm_of_nonneg hc.le]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)
  let b := c^k * a
  have hb : 0 < b := by unfold b; positivity
  have hby : F y = b • y := by
    unfold y b
    rw [h,hax,smul_smul,smul_smul,pow_succ,mul_right_comm]
  refine ⟨y,hy,(escape_of_directional_growth (y := fun _ => y) (b := fun _ => b)
    hf h hk (linear_growth hb) ?_).1⟩
  intro t _
  refine ⟨hy,?_,?_⟩
  · simpa using (hasDerivAt_id' t).const_mul b
  rw [hby,sub_self]
  exact hasDerivAt_const _ _

/-- Theorem 7.4 for a locally isolated equilibrium. -/
theorem not_ls_even (h : Homogeneous d F) (hd : Even d) (hf : LocallyLipschitz F)
    (hz : F 0 = 0) (hi : ¬ NonisolatedZero F) : ¬ ODE.LS F := by
  obtain ⟨_,_,he⟩ := h.escapes_of_even hd hf hz (h.only_zero_of_isolated hi)
  exact ((he 1 one_pos).unstable hf h).1

end Homogeneous

/-- On the isolated homogeneous polynomial promise of even degree,
the LS test always returns false. -/
theorem Poly.homogeneous_even_not_ls {n i : ℕ}
    (hd : Even d) (hi : Poly.Domain n d i) (h : Homogeneous d (Poly.field n i))
    (hu : ∀ x, Poly.field n i x = 0 → x = 0) : ¬ ODE.LS (Poly.field n i) := by
  refine h.not_ls_even hd (Poly.name n i).locallyLipschitz hi.1 ?_
  intro hn
  obtain ⟨x,hx,_,hz⟩ := hn.2 1 one_pos
  exact hx (hu x hz)

end Stability
