import Stability.Section08.TensorBasic
import Stability.Section08.Extend

/-! # Rational polynomial families on finite coordinate sets -/
noncomputable section
namespace Stability.Uniform.Tensor
open Set Filter Topology Real
open scoped BigOperators ContDiff
variable {ι J : Type} {n k : ℕ}

open MvPolynomial

def run (e : ℕ) (x : V ι) : MvPolynomial (Option ι) ℚ →ₐ[ℚ] ℝ :=
  aeval (fun a => Option.elim a (e : ℝ) x)

def RatForm (f : ℕ → V ι → ℝ) :=
  ∃ p : MvPolynomial (Option ι) ℚ, ∀ e x, run e x p = f e x

namespace RatForm
variable {f g : ℕ → V ι → ℝ}

theorem param : RatForm (ι := ι) (fun e _ => (e : ℝ)) :=
  ⟨X none,fun _ _ => by simp [run]⟩

theorem coord (i : ι) : RatForm (fun _ x => x i) :=
  ⟨X (some i),fun _ _ => by simp [run]⟩

theorem rat (q : ℚ) : RatForm (ι := ι) (fun _ _ => (q : ℝ)) :=
  ⟨C q,fun _ _ => by simp [run]⟩

theorem nat (a : ℕ) : RatForm (ι := ι) (fun _ _ => (a : ℝ)) := by
  simpa using rat (ι := ι) a

theorem zero : RatForm (ι := ι) (fun _ _ => 0) := by simpa using rat (ι := ι) 0
theorem one : RatForm (ι := ι) (fun _ _ => 1) := by simpa using rat (ι := ι) 1
theorem two : RatForm (ι := ι) (fun _ _ => 2) := by simpa using rat (ι := ι) 2
theorem four : RatForm (ι := ι) (fun _ _ => 4) := by simpa using rat (ι := ι) 4

theorem add (hf : RatForm f) (hg : RatForm g) : RatForm (fun e x => f e x + g e x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p+q,fun e x => by rw [map_add,hp,hq]⟩

theorem sub (hf : RatForm f) (hg : RatForm g) : RatForm (fun e x => f e x - g e x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p-q,fun e x => by rw [map_sub,hp,hq]⟩

theorem mul (hf : RatForm f) (hg : RatForm g) : RatForm (fun e x => f e x * g e x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q,fun e x => by rw [map_mul,hp,hq]⟩

theorem pow (hf : RatForm f) (j : ℕ) : RatForm (fun e x => f e x ^ j) := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨p^j,fun e x => by rw [map_pow,hp]⟩

theorem sum {s : Finset J} {F : J → ℕ → V ι → ℝ}
    (h : ∀ j, RatForm (F j)) : RatForm (fun e x => ∑ j ∈ s, F j e x) := by
  choose p hp using h
  exact ⟨∑ j ∈ s, p j,fun e x => by simp only [map_sum,hp]⟩

theorem comp (hf : RatForm f) {z : ℕ → V J → V ι} (hz : ∀ i, RatForm (fun e x => z e x i)) :
    RatForm (fun e x => f e (z e x)) := by
  obtain ⟨p,hp⟩ := hf
  choose q hq using hz
  let r : Option ι → MvPolynomial (Option J) ℚ := fun i => Option.elim i (X none) q
  refine ⟨bind₁ r p,fun e x => ?_⟩
  have he : (fun i => run e x (r i)) = fun i => Option.elim i (e : ℝ) (z e x) := by
    funext i
    cases i with
    | none => simp [r,run]
    | some i => exact hq i e x
  change run e x (bind₁ r p) = f e (z e x)
  rw [← hp,run,aeval_bind₁]
  exact congrArg (fun v => aeval v p) he

theorem smooth [Fintype ι] (hf : RatForm f) (e : ℕ) : ContDiff ℝ ∞ (f e) := by
  obtain ⟨p,hp⟩ := hf
  rw [← show (fun x => run e x p) = f e from funext (hp e)]
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a => simp only [run,aeval_C]; exact contDiff_const
  | add p q h g => simp only [map_add]; exact h.add g
  | mul_X p i h =>
    simp only [map_mul]
    apply h.mul
    cases i <;> simp only [run,aeval_X,Option.elim] <;> fun_prop

end RatForm

end Stability.Uniform.Tensor
