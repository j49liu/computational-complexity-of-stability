import Stability.Section02.LineFlow
import Stability.Section02.LocalReduction

/-! # Scalar Taylor coefficients in the diagonal product

Each component is supported on one coordinate axis of multi-indices,
including its constant term. The original scalar cutoff remains valid
for both output coordinates and every positive rational radius. -/
noncomputable section
namespace Stability.Line
open Plane Pad Power LocalTaylor

def axis (i : Fin 2) (j : ℕ) : Multi 0 := ((if i = 0 then (j,0) else (0,j)),0)

@[simp] theorem degree_axis (i : Fin 2) (j : ℕ) : degree (axis i j) = j := by
  fin_cases i <;> simp [axis,degree]

@[simp] theorem mono_axis (x : Space 0) (i : Fin 2) (j : ℕ) :
    monomial x (axis i j) = x.1 i ^ j := by
  fin_cases i <;> simp [axis,monomial]

theorem axis_inj (i : Fin 2) : Function.Injective (axis i) :=
  Function.LeftInverse.injective (g := degree) (degree_axis i)

def coeff (A : ℕ → ℝ) (k : Multi 0) : Space 0 :=
  pair (fun i => if k = axis i (degree k) then A (degree k) else 0)

@[simp] theorem coeff_axis (A : ℕ → ℝ) (i : Fin 2) (j : ℕ) :
    (coeff A (axis i j)).1 i = A j := by simp [coeff,pair]

theorem off_axis (A : ℕ → ℝ) (i : Fin 2) (k : Multi 0)
    (hk : k ∉ Set.range (axis i)) : (coeff A k).1 i = 0 := by
  have he : k ≠ axis i (degree k) := fun h => hk ⟨_,h.symm⟩
  simp [coeff,pair,he]

theorem series {A : ℕ → ℝ} {F : ℝ → ℝ} (x : Space 0)
    (hx : ∀ i, HasSum (fun j => x.1 i ^ j * A j) (F (x.1 i))) :
    HasSum (fun k => monomial x k • coeff A k) (field F x) := by
  let f := fun k => monomial x k • coeff A k
  have h₁ : HasSum (fun k => (f k).1) (field F x).1 := by
    apply Pi.hasSum.mpr
    intro i
    apply ((axis_inj i).hasSum_iff _).mp
    · simpa only [f,Function.comp_def,Prod.smul_fst,Pi.smul_apply,smul_eq_mul,
        mono_axis,coeff_axis] using! hx i
    intro k hk
    simp only [f,Prod.smul_fst,Pi.smul_apply,off_axis A i k hk,smul_zero]
  have h₂ : HasSum (fun k => (f k).2) (field F x).2 :=
    Pi.hasSum.mpr fun i => Fin.elim0 i
  exact h₁.prodMk h₂

def term (A : ℕ → ℝ) (r : ℝ) (m k : ℕ) :=
  if m < k then |A k| * r^k else 0

def Tail (A : ℕ → ℝ) (r : ℝ) (j m : ℕ) :=
  Summable (term A r m) ∧ (∑' k, term A r m k) < 1 / (2:ℝ)^j

theorem Tail.pair {A : ℕ → ℝ} {r : ℝ} {j m : ℕ} (h : Tail A r j m) :
    StrictTail (coeff A) r j m := by
  intro i
  cases i with
  | inl i =>
    have hs : HasSum (Taylor.tailTerm (coeff A) (.inl i) r m) (∑' k, term A r m k) := by
      apply ((axis_inj i).hasSum_iff _).mp
      · simpa only [Function.comp_def,Taylor.tailTerm,component,Sum.elim_inl,degree_axis,
          coeff_axis,term] using! h.1.hasSum
      intro k hk
      simp [Taylor.tailTerm,component,off_axis A i k hk]
    exact ⟨hs.summable,hs.tsum_eq.trans_lt h.2⟩
  | inr i => exact Fin.elim0 i

end Stability.Line
