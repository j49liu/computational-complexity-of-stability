import Stability.Section08.TensorForms

/-! # Linear evaluation on a tensor of a common order -/
noncomputable section
namespace Stability.Uniform.Tensor
open Set Filter Topology Real
open scoped BigOperators ContDiff
variable {ι J : Type} [Fintype ι] [Fintype J] {n k : ℕ}

def Represents (k : ℕ) (f : ℕ → V (Fin n) → ℝ) : Prop :=
  ∃ L : ℕ → V (Word n k) → ℝ, RatForm L ∧
    (∀ e (c : ℝ) y, L e (c • y) = c * L e y) ∧
    ∀ e x, sq x = 1 → L e (mono x) = f e x

namespace Represents
variable {f g : ℕ → V (Fin n) → ℝ}

theorem congr (hf : Represents k f) (he : ∀ e x, sq x = 1 → f e x = g e x) :
    Represents k g := by
  obtain ⟨L,hL,hs,h⟩ := hf
  exact ⟨L,hL,hs,fun e x hx => (h e x hx).trans (he e x hx)⟩

theorem zero : Represents (n := n) k (fun _ _ => 0) :=
  ⟨fun _ _ => 0,RatForm.zero,fun _ _ _ => by simp,fun _ _ _ => rfl⟩

theorem add (hf : Represents k f) (hg : Represents k g) :
    Represents k (fun e x => f e x + g e x) := by
  obtain ⟨L,hL,hs,h⟩ := hf
  obtain ⟨M,hM,ht,r⟩ := hg
  exact ⟨fun e y => L e y + M e y,hL.add hM,fun e c y => by simp only [hs,ht,mul_add],
    fun e x hx => by simp only [h e x hx,r e x hx]⟩

theorem sum {F : ι → ℕ → V (Fin n) → ℝ} (h : ∀ i, Represents k (F i)) :
    Represents k (fun e x => ∑ i, F i e x) := by
  choose L hL hs he using h
  exact ⟨fun e y => ∑ i, L i e y,RatForm.sum hL,
    fun e c y => by simp only [hs,Finset.mul_sum],
    fun e x hx => by simp only [fun i => he i e x hx]⟩

theorem parameter (hf : Represents k f) :
    Represents k (fun e x => f e x * (e:ℝ)) := by
  obtain ⟨L,hL,hs,h⟩ := hf
  exact ⟨fun e y => L e y * e,hL.mul RatForm.param,fun e c y => by simp only [hs,mul_assoc],
    fun e x hx => by simp only [h e x hx]⟩

def prepend (i : Fin n) (w : Word n k) : Word n (k+1) := Fin.cons i w

theorem letter (hf : Represents k f) (i : Fin n) :
    Represents (k+1) (fun e x => f e x * x i) := by
  obtain ⟨L,hL,hs,h⟩ := hf
  let z (_ : ℕ) (y : V (Word n (k+1))) (w : Word n k) := y (prepend i w)
  have hz (w : Word n k) : RatForm (fun e y => z e y w) := RatForm.coord (prepend i w)
  refine ⟨fun e y => L e (z e y),hL.comp hz,fun e c y => hs e c (z e y),fun e x hx => ?_⟩
  have he : z e (mono x) = x i • mono x := by
    funext w
    simp only [z,mono,prepend,Pi.smul_apply,smul_eq_mul]
    rw [Fin.prod_univ_succ]
    simp
  simp only [he,hs,h e x hx,mul_comm]

theorem raise (hf : Represents k f) : Represents (k+2) f := by
  apply (sum (F := fun i e x => f e x * x i * x i)
    (fun i => (hf.letter i).letter i)).congr
  intro e x hx
  simp only [mul_assoc,← pow_two,← Finset.mul_sum]
  rw [← sq,hx,mul_one]

theorem constant (c : ℚ) (k : ℕ) :
    Represents (n := n) k (fun _ _ => ((c:ℝ) + (-1:ℝ)^k * c)/2) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    let w : Word n 0 := Fin.elim0
    exact ⟨fun _ y => (c:ℝ) * y w,(RatForm.rat c).mul (RatForm.coord w),
      fun e a y => by simp [mul_left_comm],fun e x _ => by simp [mono]⟩
  | one =>
    apply zero.congr
    intros
    ring
  | more k h _ =>
    apply h.raise.congr
    intros
    rw [pow_add]
    ring

end Represents

end Stability.Uniform.Tensor
