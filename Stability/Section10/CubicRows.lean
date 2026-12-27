import Stability.Section10.CubicWeightBasic
import Stability.Section10.MomentTheorem

/-! # The rational cubic field and its nine-dimensional quadratic output -/
noncomputable section
namespace Stability.Cubic
open Plane Set Filter Topology Moments Moments.Polynomial

open MvPolynomial

def row : Fin 2 → MvPolynomial (Fin 2) ℚ :=
  ![C 4 * X 0^3 - X 0^2 * X 1 - C 6 * X 0 * X 1^2 - X 1^3,
    X 0^3 + C 4 * X 0^2 * X 1 + X 0 * X 1^2 - C 6 * X 1^3]

theorem row_original : original row = G := by
  ext x i
  fin_cases i <;> norm_num [original,Moments.Polynomial.read,row,G]

theorem row_degree (i : Fin 2) : (row i).totalDegree ≤ 3 := by
  have hx (j : Fin 2) : ((X j : MvPolynomial (Fin 2) ℚ)^3).totalDegree ≤ 3 :=
    (totalDegree_X_pow _ _).le
  have hC (c : ℚ) (p : MvPolynomial (Fin 2) ℚ) :
      (C c * p).totalDegree ≤ p.totalDegree :=
    (totalDegree_mul ..).trans (by rw [totalDegree_C,zero_add])
  have hm (p q : MvPolynomial (Fin 2) ℚ) (a b : ℕ)
      (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b) :
      (p*q).totalDegree ≤ a+b := (totalDegree_mul ..).trans (Nat.add_le_add hp hq)
  have h₁ (j : Fin 2) : (X j : MvPolynomial (Fin 2) ℚ).totalDegree ≤ 1 := (totalDegree_X _).le
  have h₂ (j : Fin 2) : ((X j : MvPolynomial (Fin 2) ℚ)^2).totalDegree ≤ 2 :=
    (totalDegree_X_pow _ _).le
  have hs (p q : MvPolynomial (Fin 2) ℚ) (hp : p.totalDegree ≤ 3) (hq : q.totalDegree ≤ 3) :
      (p-q).totalDegree ≤ 3 := (totalDegree_sub ..).trans (max_le hp hq)
  have ha (p q : MvPolynomial (Fin 2) ℚ) (hp : p.totalDegree ≤ 3) (hq : q.totalDegree ≤ 3) :
      (p+q).totalDegree ≤ 3 := (totalDegree_add ..).trans (max_le hp hq)
  fin_cases i
  · exact hs _ _ (hs _ _ (hs _ _ ((hC 4 _).trans (hx 0))
      (hm _ _ 2 1 (h₂ 0) (h₁ 1)))
      (hm _ _ 1 2 ((hC 6 _).trans (h₁ 0)) (h₂ 1))) (hx 1)
  exact hs _ _ (ha _ _ (ha _ _ (hx 0)
    (hm _ _ 2 1 ((hC 4 _).trans (h₂ 0)) (h₁ 1)))
    (hm _ _ 1 2 (h₁ 0) (h₂ 1))) ((hC 6 _).trans (hx 1))

theorem row_zero : original row 0 = 0 := by rw [row_original,G_zero]

theorem row_flat : HasFDerivAt (𝕜 := ℝ) (original row) 0 0 := by
  have hd := ((smooth row).differentiable one_ne_zero 0).hasFDerivAt
  suffices hz : fderiv ℝ (original row) 0 = 0 by rwa [hz] at hd
  ext v i
  have hv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
  have he : HasFDerivAt (original row) (fderiv ℝ (original row) 0) ((0:ℝ) • v) := by
    simpa using hd
  have h := he.comp_hasDerivAt 0 hv
  have h₁ : (original row ∘ fun t : ℝ => t • v) = fun t : ℝ => t^3 • G v := by
    rw [row_original]
    ext t j
    fin_cases j <;> simp [G] <;> ring
  have h₂ : HasDerivAt (fun t : ℝ => t^3 • G v) 0 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).pow 3).smul_const (G v)
  rw [h₁] at h
  exact congrFun (h.unique h₂) i

abbrev Raw := State (Fin 2) 3
abbrev Center := Space (Fin 2) 3
abbrev raw := evaluated 3 row
abbrev central := diagonal (D := 3) (value row)

theorem quadratic_code :
    ∃ (j : ℕ) (u : Pad.Power.Space 7 ≃L[ℝ] Raw),
    Stability.Poly.Domain 7 2 j ∧ ∀ x, u (Stability.Poly.field 7 j x) = raw (u x) := by
  obtain ⟨m,hm,⟨e⟩⟩ := lift_size 0 (D := 3) (by decide)
  have hm' : m = 7 := by norm_num [Nat.choose] at hm; omega
  subst m
  let l : Endpoint.Code.Field 2 := fun i => Classical.choose (Endpoint.Code.onto (row i))
  let i := Stability.Poly.encode (Endpoint.Code.toTable (n := 0) l)
  have hi : rows 0 i = row := by
    unfold rows i
    rw [Stability.Poly.decode_encode,Endpoint.Code.system_toTable]
    exact funext fun j => Classical.choose_spec (Endpoint.Code.onto (row j))
  obtain ⟨g,_,hg⟩ := primitive_lists e
  refine ⟨g i,numbering e,output_domain e (by decide) ?_ ?_ ?_ (hg i),?_⟩
  · rw [hi]; exact row_degree
  · rw [hi]; exact row_zero
  · rw [hi]; exact row_flat
  intro x
  rw [same_field e (hg i),hi]

end Stability.Cubic
