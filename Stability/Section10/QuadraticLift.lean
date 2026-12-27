import Stability.Section10.FiniteTransfer

/-! # The finite rational lift of Theorem 10.1

The derivative of an input polynomial along a coordinate axis at the
origin is its linear coefficient. Thus the exact-degree test uses
the differential hypothesis directly. -/
noncomputable section
namespace Stability.Moments.Polynomial
open Plane MvPolynomial

variable {ι : Type} [DecidableEq ι]

theorem read_zero (p : Poly ι) : read 0 p = (p.coeff 0 : ℝ) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [read]
  | add p q hp hq => simp [hp,hq]
  | mul_X p j _ => simp [read,coeff_mul_X']

theorem axis (p : Poly ι) (i : ι) :
    HasDerivAt (fun t : ℝ => read (t • Pi.single i (1:ℝ)) p)
      (p.coeff (Finsupp.single i 1) : ℝ) 0 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have he : (0 : ι →₀ ℕ) ≠ Finsupp.single i 1 :=
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simpa [read,coeff_C,he,he.symm] using hasDerivAt_const (0:ℝ) (a:ℝ)
  | add p q hp hq => simpa using! hp.add hq
  | mul_X p j hp =>
    have hh : HasDerivAt (fun t : ℝ => read (t • Pi.single i (1:ℝ)) (X j))
        ((Pi.single i (1:ℝ) : ι → ℝ) j) 0 := by
      simpa [read] using (hasDerivAt_id' (0:ℝ)).mul_const ((Pi.single i (1:ℝ) : ι → ℝ) j)
    simp only [map_mul]
    convert! hp.mul hh using 1
    have hz : read 0 (X j : Poly ι) = 0 := by simp [read]
    rw [zero_smul,hz,read_zero,coeff_mul_X']
    by_cases h : j = i
    · subst j
      simp
    simp [h]

variable [Fintype ι] {D : ℕ} {f : ι → Poly ι}

theorem no_linear (h : HasFDerivAt (original f) (0 : (ι → ℝ) →L[ℝ] (ι → ℝ)) 0)
    (i j : ι) : (f i).coeff (Finsupp.single j 1) = 0 := by
  let v : ι → ℝ := Pi.single j 1
  have hv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
  have h' : HasFDerivAt (original f) (0 : (ι → ℝ) →L[ℝ] (ι → ℝ)) ((0:ℝ) • v) := by
    simpa using h
  have hd := hasDerivAt_pi.mp (h'.comp_hasDerivAt 0 hv) i
  have he : ((f i).coeff (Finsupp.single j 1) : ℝ) = 0 := (axis (f i) j).unique hd
  exact_mod_cast he

theorem degree_of_zero_derivative (hd : 2 ≤ D) (h : HasFDerivAt (original f) (0 : (ι → ℝ) →L[ℝ] (ι → ℝ)) 0)
    (i : ι) : (compile D f (twice hd i)).totalDegree = 2 :=
  exact_degree hd i f (no_linear h i i)

theorem equilibrium (hf : ∀ i, (f i).totalDegree ≤ D) (h₀ : original f 0 = 0) :
    evaluated D f 0 = 0 := by
  have he : value f (0 : State ι D) = 0 := by
    funext i
    have hi := graph_value (0 : ι → ℝ) (hf i)
    rw [graph_zero] at hi
    exact hi.trans (congrFun h₀ i)
  have hb : base (0 : State ι D) = 0 := by
    funext i
    simp [base,extend]
  rw [evaluated_eq]
  funext m
  simp [field,momentRhs,terms,he,hb,extend_coord]

theorem returns (hd : 2 ≤ D) {Y₀ : State ι D} {Y : ℝ → State ι D}
    (h : ODE.Solves (evaluated D f) Y₀ Y) {T : ℝ} (ht : 0 < T) (he : Y T = Y₀) :
    Y₀ = graph D (base Y₀) := by
  rw [evaluated_eq] at h
  exact return_graph (by omega) h ht he

theorem gas_iff (hd : 2 ≤ D) (hf : ∀ i, (f i).totalDegree ≤ D)
    (A : Tracking.Cutoff (original f) (diagonal (D := D) (value f)))
    (hb : ∀ x, ∃ γ R, ODE.Solves (diagonal (D := D) (value f)) x γ ∧
      ∀ t, 0 ≤ t → ‖γ t‖ ≤ R) :
    ODE.GAS (evaluated D f) ↔ ODE.GAS (original f) := by
  rw [evaluated_eq,(raw_iff (D := D) (by omega) (value f)).2.2]
  exact (centered hf).gas_iff A (smooth f).locallyLipschitz hb

end Stability.Moments.Polynomial
