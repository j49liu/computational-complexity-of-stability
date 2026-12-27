import Stability.Section09.ListDegree
import Stability.Section09.PhysicalField

/-! # The top homogeneous term in Euclidean norm -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open Plane Pad Power Scalar Numeric Stability.Endpoint.Code
namespace Lists
variable {n : ℕ}

open Moments.Polynomial (original rows euclid original_rows Leading)
open Angular Angular.Rotor
variable {N H m : ℕ} {u : Five N H ≃ Fin (n+2)} {p q l : TableField n}

theorem dimension (N H : ℕ) : ∃ n, Nonempty (Five N H ≃ Fin (n+2)) := by
  let a : Five N H := ⟨none,()⟩
  let b : Five N H := ⟨some .a,0⟩
  have h : a ≠ b := by intro he; have h₀ : (none : Node) = some .a := congrArg Sigma.fst he; cases h₀
  have hc := Fintype.one_lt_card_iff_nontrivial.mpr (show Nontrivial (Five N H) from ⟨a,b,h⟩)
  exact ⟨Fintype.card (Five N H) - 2,⟨Fintype.equivFinOfCardEq (by omega)⟩⟩

theorem top_nonzero (m : ℕ) : ∃ x : Point N H, highest m x ≠ 0 := by
  let x := fun _ : Five N H => (1:ℝ)
  have h : x ≠ 0 := fun he => one_ne_zero (congrFun he ⟨none,()⟩)
  exact ⟨x,smul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (V_pos h).ne')) h⟩

theorem Rep.euclidean (h : Rep u q (highest m)) (x : Vec (Fin (n+2))) :
    original (system q) x =
      (-((1/5 : ℝ)^(m+2)) * ‖euclid x‖^(2*m+5-1)) • x := by
  apply (perm u).injective
  rw [h x,map_smul,highest,V,size_perm,show 2*m+5-1 = 2*(m+2) by omega,
    pow_mul,div_eq_inv_mul,mul_pow,one_div,neg_mul]

theorem Rep.leading (h : Rep u q (highest m))
    (hp : ∀ i, (system p i).totalDegree ≤ 2*m+3) :
    Leading (2*m+5) (rows n (index (combine p q))) := by
  rw [rows_index]
  refine ⟨(1/5)^(m+2),by positivity,system p,fun i => (hp i).trans_lt (by omega),fun x => ?_⟩
  rw [original_add,h.euclidean]
  exact add_comm _ _

theorem Rep.domain (h : Rep u q (highest m))
    (hp : ∀ i, (system p i).totalDegree ≤ 2*m+3)
    (hz : Poly.field n (index (combine p q)) 0 = 0) :
    Poly.Domain n (2*m+5) (index (combine p q)) :=
  Lists.domain (by omega) hz hp (by omega) (h.bound (highest_scale m))
    (h.exact_degree (highest_scale m) (by omega) (top_nonzero m))

theorem lower_degree {A : Rotor N H} {e b : ℝ}
    (h : Rep u p (A.low m e b)) (k : Rep u l (A.mid m e b)) (i : Fin (n+2)) :
    (system (combine p l) i).totalDegree ≤ 2*m+3 := by
  rw [system_add]
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le ((h.bound (A.low_scale m e b) i).trans (by omega)) (k.bound (A.mid_scale m e b) i))

end Lists

end Stability.Reward
