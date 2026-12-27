import Stability.Section08.Paths
import Stability.Section08.PositiveData

/-! # The finiteness reduction in angular time -/
noncomputable section
namespace Stability.Uniform
open Set Filter Topology
variable {k D : ℕ} {P : MvPolynomial (Fin k) ℤ}

namespace Direction
open Base
variable {q : ℝ → Direction k} {x : Direction k} {j : Fin k}

/-- Half the remaining mass is assigned to each budget coordinate.
Once the first square falls below 1/8 the increase in the other
square exceeds 1/4. -/
theorem large_growth (hd : 1 ≤ D) (hp : P.totalDegree ≤ D) (j : Fin k)
    {m : Fin k → ℕ} (hm : gridValue P m = 0) (hm' : ∀ i, 0 < m i) :
    ∃ q, Path D P q ∧ ∃ t, 0 ≤ t ∧ (m j : ℝ) / 8 < growth D j q t := by
  let : Nonempty (Fin k) := ⟨j⟩
  obtain ⟨v,h,hv,ha,hf,ht⟩ := realize hd hp hm hm' (by norm_num : (0:ℝ) < 1/4)
  let a := Real.sqrt ((1 - energy (v 0))/2)
  have ha' : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hsq : a^2 = (1 - energy (v 0))/2 := Real.sq_sqrt (by linarith)
  obtain ⟨q,hq,h₁,h₂,hl⟩ := assemble h a a (by linarith)
  obtain ⟨t,ht₀,hsmall⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((hl ha ha'.ne' ht).eventually_lt_const (by norm_num : (0:ℝ) < 1/8))).exists
  refine ⟨q,hq,t,ht₀,?_⟩
  have hη : 1/4 < (q t).2.2^2 - (q 0).2.2^2 := by
    have hu := hq.unit t
    rw [mass,h₁,h.energy_eq] at hu
    rw [h₂]
    dsimp
    linarith
  rw [hq.identity (by rw [h₁]; exact ha),h₁,hf]
  have hpos : (0:ℝ) < m j := by exact_mod_cast hm' j
  nlinarith


theorem growth_iff {F : ℕ → MvPolynomial (Fin k) ℤ} (hd : 1 ≤ D)
    (hp : ∀ e, (F e).totalDegree ≤ D) (h : Positive.Entries j F) (e : ℕ) :
    BoundedGrowth D (F e) j ↔ Plane.Index.FiniteSection e := by
  refine ⟨?_,fun he => bounded hd (hp e) ((h.bounded e).mpr he)⟩
  rintro ⟨L,hL⟩
  by_contra he
  obtain ⟨N,hN⟩ := exists_nat_gt (8*L)
  obtain ⟨m,hm,hj,hm'⟩ := h.unbounded he N
  obtain ⟨q,hq,t,ht,hl⟩ := large_growth hd (hp e) j hm hm'
  have hlt : (N : ℝ) < m j := by exact_mod_cast hj
  linarith [hL q hq t ht]

end Direction
end Stability.Uniform
