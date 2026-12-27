import Stability.Section09.DiagonalIndex

/-! # Coefficient matrices independent of the program and the integer -/
noncomputable section
namespace Stability.Reward.Arithmetic
open MvPolynomial
variable {ι J K : Type}

def evaluate [Fintype ι] (A B x : Assignment ι) := ∑ i, (A i * x i ^ 2 + B i * x i)

theorem Diagonal.expand [Fintype ι] {f : Assignment ι → ℤ} (h : Diagonal f) :
    ∃ (A B : Assignment ι) (c : ℤ), ∀ x, f x = evaluate A B x - c := by
  classical
  induction h with
  | constant a => exact ⟨0,0,-a,fun x => by simp [evaluate]⟩
  | input i =>
    exact ⟨0,Pi.single i 1,0,fun x => by simp [evaluate,Pi.single_apply,ite_mul]⟩
  | square i =>
    exact ⟨Pi.single i 1,0,0,fun x => by simp [evaluate,Pi.single_apply,ite_mul]⟩
  | add _ _ hf hg =>
    obtain ⟨A,B,c,h⟩ := hf
    obtain ⟨C,D,d,g⟩ := hg
    refine ⟨A+C,B+D,c+d,fun x => ?_⟩
    simp only [h,g,evaluate,Pi.add_apply,add_mul,Finset.sum_add_distrib]
    ring
  | sub _ _ hf hg =>
    obtain ⟨A,B,c,h⟩ := hf
    obtain ⟨C,D,d,g⟩ := hg
    refine ⟨A-C,B-D,c-d,fun x => ?_⟩
    simp only [h,g,evaluate,Pi.sub_apply,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    ring

structure Template (J K : Type) where
  A : K → Assignment J
  B : K → Assignment J
  c : Assignment K
  a : Assignment K
  b : Assignment K

namespace Template

def rhs (T : Template J K) (e n : ℤ) (i : K) := T.c i + e * T.a i + n * T.b i

def Solves [Fintype J] (T : Template J K) (e n : ℤ) (x : Assignment J) :=
  ∀ i, evaluate (T.A i) (T.B i) x = T.rhs e n i

def reindex (T : Template J K) {U V : Type} (p : U ≃ J) (q : V ≃ K) : Template U V :=
  ⟨fun i => T.A (q i) ∘ p,fun i => T.B (q i) ∘ p,T.c ∘ q,T.a ∘ q,T.b ∘ q⟩

theorem reindex_iff [Fintype J] {U V : Type} [Fintype U] (p : U ≃ J) (q : V ≃ K)
    (T : Template J K) (e n : ℤ) (x : Assignment J) :
    (T.reindex p q).Solves e n (x ∘ p) ↔ T.Solves e n x := by
  rw [Solves,Solves,← q.forall_congr_right]
  apply forall_congr'
  intro i
  have h := Equiv.sum_comp p (fun j => T.A (q i) j * x j ^ 2 + T.B (q i) j * x j)
  exact iff_of_eq (congrArg (· = T.rhs e n (q i)) h)

theorem reindex_exists [Fintype J] {U V : Type} [Fintype U] (p : U ≃ J) (q : V ≃ K)
    (T : Template J K) (e n : ℤ) :
    (∃ y, (T.reindex p q).Solves e n y) ↔ ∃ x, T.Solves e n x := by
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨y ∘ p.symm,(T.reindex_iff p q _ _ _).mp ?_⟩
    simpa [Function.comp_def] using hy
  · exact fun ⟨x,hx⟩ => ⟨x ∘ p,(T.reindex_iff p q _ _ _).mpr hx⟩

end Template

end Stability.Reward.Arithmetic

