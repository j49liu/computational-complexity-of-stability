import Stability.Section10.QuadraticLift

/-! # An inward sphere for each bound on the centered moments

The coordinates use the product norm, whereas the radial hypothesis
is Euclidean. Only the perturbation estimate needs a norm comparison. -/
noncomputable section
namespace Stability.Moments.Polynomial
open Plane

variable {ι : Type} [Fintype ι] {D : ℕ}

def euclid : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm

theorem le_length (x : ι → ℝ) : ‖x‖ ≤ ‖euclid x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun i => PiLp.norm_apply_le (euclid x) i)

def factor (ι : Type) [Fintype ι] :=
  ‖(euclid (ι := ι)).toContinuousLinearMap‖

theorem factor_nonneg (ι : Type) [Fintype ι] : 0 ≤ factor ι := norm_nonneg _

theorem length_le (x : ι → ℝ) : ‖euclid x‖ ≤ factor ι * ‖x‖ :=
  (euclid.toContinuousLinearMap.le_opNorm x)

def Inward (D : ℕ) (f : ι → Poly ι) : Prop :=
  ∃ c > (0 : ℝ), ∃ r : ℝ, ∀ x, r ≤ ‖euclid x‖ →
    inner ℝ (euclid x) (euclid (original f x)) ≤ -c * ‖euclid x‖^(D+1)

variable [DecidableEq ι] {f : ι → Poly ι}

theorem euclidean_error (hf : ∀ i, (f i).totalDegree ≤ D) (M : ℝ) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Space ι D, ‖z.2‖ ≤ M →
      ‖euclid (diagonal (value f) z).1 - euclid (original f z.1)‖ ≤
        K * (1 + ‖euclid z.1‖^(D-2)) := by
  obtain ⟨K,hK,h⟩ := growth hf M hM
  have ha := factor_nonneg ι
  refine ⟨factor ι * K,mul_nonneg ha hK,fun z hz => ?_⟩
  rw [← map_sub,mul_assoc]
  apply (length_le _).trans
  refine mul_le_mul_of_nonneg_left ((h z hz).trans ?_) ha
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (pow_le_pow_left₀ (norm_nonneg _) (le_length z.1) _) _) hK

theorem inward_sphere (hd : 2 ≤ D) (hf : ∀ i, (f i).totalDegree ≤ D)
    (hi : Inward D f) (M : ℝ) (hM : 0 ≤ M) :
    ∃ R : ℝ, ∀ z : Space ι D, ‖z.2‖ ≤ M → R ≤ ‖euclid z.1‖ →
      inner ℝ (euclid z.1) (euclid (diagonal (value f) z).1) < 0 := by
  obtain ⟨c,hc,r,hr⟩ := hi
  let g := fun y : EuclideanSpace ℝ ι => euclid (original f (euclid.symm y))
  let G := fun z : EuclideanSpace ℝ ι × (Higher ι D → ℝ) =>
    (euclid (diagonal (value f) (euclid.symm z.1,z.2)).1,(0 : Higher ι D → ℝ))
  have h₁ (y : EuclideanSpace ℝ ι) (hy : r ≤ ‖y‖) :
      inner ℝ y (g y) ≤ -c * ‖y‖^(D-2+3) := by
    rw [show D-2+3 = D+1 by omega]
    simpa [g] using hr (euclid.symm y) (by simpa using hy)
  have h₂ (N : ℝ) (hN : 0 ≤ N) :
      ∃ K : ℝ, 0 ≤ K ∧ ∀ z, ‖z.2‖ ≤ N →
        ‖(G z).1 - g z.1‖ ≤ K * (1 + ‖z.1‖^(D-2)) := by
    obtain ⟨K,hk,he⟩ := euclidean_error hf N hN
    exact ⟨K,hk,fun z hz => by
      simpa [G,g] using he (euclid.symm z.1,z.2) hz⟩
  obtain ⟨R,hR⟩ := Tracking.Centered.inward (n := D-2) hc h₁ h₂ M hM
  exact ⟨R,fun z hz hy => by simpa [G] using hR (euclid z.1,z.2) hz hy⟩

end Stability.Moments.Polynomial
