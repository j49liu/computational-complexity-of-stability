import Stability.AppendixD.Clock.Weight
import Stability.AppendixD.Offsets.RationalGrid
import Mathlib.Algebra.MvPolynomial.Eval

/-! # Explicit rational polynomials for the weight

Variables zero and one represent cos t and sin t respectively.
Pairing factors eliminates the half angles from every product. -/

noncomputable section
namespace Stability.Isolation.Clock.Grid
open Real Finset MvPolynomial
variable {m : ℕ}

abbrev TrigPoly := MvPolynomial (Fin 2) ℚ

def read (t : ℝ) : TrigPoly →+* ℝ :=
  eval₂Hom (Rat.castHom ℝ) ![cos t,sin t]

@[simp] theorem read_C (t : ℝ) (q : ℚ) : read t (C q) = q := by simp [read]
@[simp] theorem read_cos (t : ℝ) : read t (X 0) = cos t := by simp [read]
@[simp] theorem read_sin (t : ℝ) : read t (X 1) = sin t := by simp [read]

def pairPoly (a b : ℚ) : TrigPoly :=
  C (1/2) * ((1-X 0) + C (a*b)*(1+X 0) - C (a+b)*X 1)

theorem read_pair (t : ℝ) (a b : ℚ) :
    read t (pairPoly a b) = factor a t * factor b t := by
  have hs := sin_two_mul (t/2)
  have hc := cos_two_mul (t/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hs hc
  simp [pairPoly,factor,hs,hc]
  linear_combination -(sin_sq_add_cos_sq (t/2))

def bundlePoly (a b : Fin m → ℚ) (s : Finset (Fin m)) : TrigPoly :=
  ∏ i ∈ s, pairPoly (a i) (b i)

theorem read_bundle (t : ℝ) (a b : Fin m → ℚ) (s : Finset (Fin m)) :
    read t (bundlePoly a b s) =
      bundle (fun i => (a i:ℝ)) s t * bundle (fun i => (b i:ℝ)) s t := by
  simp only [bundlePoly,map_prod,read_pair,prod_mul_distrib]
  rfl

def numeratorPoly (m : ℕ) : TrigPoly :=
  ∑ i : Fin m, C (-residueQ αQ βQ i/2) * bundlePoly αQ αQ (univ.erase i)

def denominatorPoly (m : ℕ) (N : ℚ) : TrigPoly :=
  let U := βQ (m := m)
  let V := αQ (m := m)
  bundlePoly V V univ + C (N^2) *
    (bundlePoly U U univ + bundlePoly V V univ - 2 * bundlePoly U V univ)

theorem read_numerator (m : ℕ) (t : ℝ) : read t (numeratorPoly m) = numerator m t := by
  simp [numeratorPoly,numerator,read_bundle,residueQ,residue,sq]

theorem read_denominator (m : ℕ) (N : ℚ) (t : ℝ) :
    read t (denominatorPoly m N) = denominator m N t := by
  simp [denominatorPoly,denominator,read_bundle,map_ofNat]
  ring

theorem polynomial_weight (m : ℕ) {N : ℚ} (hN : 0 < N) (t : ℝ) :
    0 < read t (denominatorPoly m N) ∧
    weight m N t = read t (numeratorPoly m) / read t (denominatorPoly m N) := by
  rw [read_numerator,read_denominator]
  exact ⟨denom_pos _ (by exact_mod_cast hN) _,rfl⟩

end Stability.Isolation.Clock.Grid
