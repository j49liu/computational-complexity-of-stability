import Stability.Section07.Switch

/-! The symbolic directional derivative treats the input parameter
as a constant and differentiates only the three chart coordinates. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric

open Set Filter Topology
namespace Probe
open Transport

def diff (F : Fin 3 → Polynomial) (p : Polynomial) :=
  ∑ j, MvPolynomial.pderiv (some j) p * F j

def field (F : Fin 3 → Polynomial) (a : ℝ) (u : U) : U := fun j => readAt a u (F j)

theorem prod (F : Fin 3 → Polynomial) (p q : Polynomial) :
    diff F (p*q) = p * diff F q + q * diff F p := by
  simp only [diff,Derivation.leibniz,smul_eq_mul,add_mul,Finset.sum_add_distrib,
    Finset.mul_sum,mul_assoc]

theorem single (F : Fin 3 → Polynomial) (i : Option (Fin 3)) :
    diff F (MvPolynomial.X i) = i.elim 0 F := by
  cases i with
  | none => simp [diff,MvPolynomial.pderiv_X]
  | some i =>
    rw [diff,Finset.sum_eq_single i]
    · simp
    · exact fun j _ h => by rw [MvPolynomial.pderiv_X_of_ne (by simpa using h.symm),zero_mul]
    simp

theorem chain (F : Fin 3 → Polynomial) (a : ℝ) (p : Polynomial) (u : U) :
    HasDerivAt (fun t : ℝ => readAt a (u + t • field F a u) p) (readAt a u (diff F p)) 0 := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp [readAt,diff]
    exact hasDerivAt_const _ _
  | add p q hp hq =>
    have he : diff F (p + q) = diff F p + diff F q := by
      simp [diff,add_mul,Finset.sum_add_distrib]
    simp only [he,map_add]
    exact hp.fun_add hq
  | mul_X p i hp =>
    have hx : HasDerivAt (fun t : ℝ => readAt a (u + t • field F a u) (MvPolynomial.X i))
        (readAt a u (diff F (MvPolynomial.X i))) 0 := by
      rw [single]
      cases i with
      | none => simp [readAt]; exact hasDerivAt_const _ _
      | some i =>
        simpa [readAt,field] using! ((hasDerivAt_id' (0:ℝ)).mul_const
          (field F a u i)).const_add (u i)
    simp only [map_mul]
    convert hp.fun_mul hx using 1
    simp only [prod,map_add,map_mul,zero_smul,add_zero]
    ring

end Probe
end Stability.Radial.Lift
