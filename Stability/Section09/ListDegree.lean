import Stability.Section09.ListField

/-! # Exact degree after coefficients with equal exponents are collected -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open Plane Pad Power Scalar Numeric Stability.Endpoint.Code
namespace Lists
variable {n : ℕ}

open Moments.Polynomial (original rows euclid original_rows Leading)
variable [Fintype ι]

abbrev TableField (n : ℕ) := Endpoint.Code.Field (n+2)

namespace Rep
variable {u : ι ≃ Fin (n+2)} {l : TableField n} {f : Vec ι → Vec ι} (h : Rep u l f)
include h

theorem graded {d : ℕ} (hd : Homogeneous d f) :
    Homogeneous d (Poly.field n (index l)) := by
  intro c x
  apply (coords u).injective
  rw [h.eq,map_smul,map_smul,h.eq,hd c]

theorem bound {d : ℕ} (hd : Homogeneous d f) (i : Fin (n+2)) :
    (system l i).totalDegree ≤ d := by
  rw [← rows_index,rows]
  apply (degree_le_iff _ d).mp _ i
  intro k hk
  exact by_contra fun hc => hk.ne (Poly.homogeneous_coeff (h.graded hd) k hc).symm

theorem exact_degree {d : ℕ} (hd : Homogeneous d f) (hp : 0 < d) (hn : ∃ x, f x ≠ 0) :
    ∃ i, (system l i).totalDegree = d := by
  obtain ⟨x,hx⟩ := hn
  have ht : Poly.field n (index l) ((coords u).symm x) ≠ 0 := by
    intro he
    apply hx
    have hi := h.eq ((coords u).symm x)
    rwa [he,map_zero,ContinuousLinearEquiv.apply_symm_apply,eq_comm] at hi
  have H := Poly.homogeneous_domain hp (h.graded hd) ⟨_,ht⟩
  have hh := ((exactDegree_iff _ hp).mp H.2).2
  rw [← rows_index,rows]
  exact hh

end Rep

theorem add_degree {p q : TableField n} {d k : ℕ}
    (hp : ∀ i, (system p i).totalDegree ≤ k) (hk : k < d)
    (hq : ∀ i, (system q i).totalDegree ≤ d) (he : ∃ i, (system q i).totalDegree = d) :
    (∀ i, (system (combine p q) i).totalDegree ≤ d) ∧
    ∃ i, (system (combine p q) i).totalDegree = d := by
  obtain ⟨i,hi⟩ := he
  refine ⟨fun j => ?_,i,?_⟩
  · rw [system_add]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le ((hp j).trans hk.le) (hq j))
  rw [system_add,MvPolynomial.totalDegree_add_eq_right_of_totalDegree_lt
    ((hp i).trans_lt (hk.trans_eq hi.symm)),hi]

theorem domain {p q : TableField n} {d k : ℕ} (hd : 0 < d)
    (hz : Poly.field n (index (combine p q)) 0 = 0)
    (hp : ∀ i, (system p i).totalDegree ≤ k) (hk : k < d)
    (hq : ∀ i, (system q i).totalDegree ≤ d) (he : ∃ i, (system q i).totalDegree = d) :
    Poly.Domain n d (index (combine p q)) := by
  refine ⟨hz,?_⟩
  rw [index,Poly.decode_encode,exactDegree_toTable _ hd]
  exact add_degree hp hk hq he

end Lists

end Stability.Reward

