import Stability.AppendixD.Compiler.Factors

/-! At a stopped clock exactly one cancelled summand survives.
The other factors cannot vanish at the same point of the circle. -/
noncomputable section
namespace Stability.Isolation.Compiler.Factors
open Offsets Clock Clock.Grid Real Finset
variable {f g : Test}

private theorem node_injective {m : ℕ} : Function.Injective (node (m := m)) := by
  rintro ⟨i,_|_⟩ ⟨j,_|_⟩ h
  · exact congrArg (fun k => (k,false)) (α_mono.injective h)
  · exact (Grid.disjoint i j h).elim
  · exact (Grid.disjoint j i h.symm).elim
  · exact congrArg (fun k => (k,true)) (β_mono.injective h)

theorem separated {m : ℕ} {i j : Endpoint m} (hne : i ≠ j) {t : ℝ}
    (hi : sin ((t-cut i)/2) = 0) : sin ((t-cut j)/2) ≠ 0 := by
  rw [cut,factor_angle] at hi ⊢
  have h := (mul_eq_zero.mp hi).resolve_right (cos_arctan_pos _).ne'
  exact mul_ne_zero (distinct (node_injective.ne hne) h) (cos_arctan_pos _).ne'

theorem R_start (p : Plan f g) (e : ℕ) (j : Endpoint p.m) :
    value e 0 (p.R j)^2 = 1 := by
  rw [p.R_zero]
  unfold Plan.sign
  split <;> norm_num

theorem d_start (p : Plan f g) (j : Endpoint p.m) (e : ℕ) (t : ℝ) :
    d p j e 0 t = sin ((t-cut j)/2)^2 := by
  have hk : 2*p.K ≠ 0 := by have := p.degree_lt j; omega
  simp [d,R_start,zero_pow hk]

theorem d_zero (p : Plan f g) (j : Endpoint p.m) (e : ℕ) (t : ℝ) :
    d p j e 0 t = 0 ↔ sin ((t-cut j)/2) = 0 := by
  rw [d_start,sq_eq_zero_iff]

theorem endpoint (p : Plan f g) (e : ℕ) : ∃ t, ∀ u, D p e 0 t u = 0 := by
  let j : Endpoint p.m := (0,false)
  refine ⟨cut j,fun u => ?_⟩
  unfold D productAt
  exact mul_eq_zero_of_left (Finset.prod_eq_zero (mem_univ j) (by simp [d_start])) _

theorem stop (p : Plan f g) (e : ℕ) (t u : ℝ) (h : D p e 0 t u = 0) :
    E p e 0 t u ≠ 0 := by
  have hden := (denom_pos p.m (by norm_num : (0:ℝ)<10^6) t).ne'
  have hz := (mul_eq_zero.mp h).resolve_right hden
  obtain ⟨i,_,hi⟩ := prod_eq_zero_iff.mp hz
  apply mul_ne_zero _ hden
  rw [sumAt,sum_eq_single_of_mem i (mem_univ _)]
  · apply mul_ne_zero
    · rw [n,R_start,mul_one]
      exact div_ne_zero (neg_ne_zero.mpr (coeff_ne i)) two_ne_zero
    apply prod_ne_zero_iff.mpr
    intro j hj
    rw [Ne,d_zero]
    exact separated (mem_erase.mp hj).1.symm ((d_zero p i e t).mp hi)
  intro j _ hj
  apply mul_eq_zero_of_right
  exact Finset.prod_eq_zero (mem_erase.mpr ⟨hj.symm,mem_univ i⟩) hi

end Stability.Isolation.Compiler.Factors
